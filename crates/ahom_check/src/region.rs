//! Regions: how long the references inside a value have to stay valid.
//!
//! A type has a slot for each reference in it, and for each part that may hide some, such as a
//! type parameter. A value has a region in every slot. `link(a, b)` says that whatever is
//! borrowed for `a` stays borrowed for as long as `b` is needed.

use crate::defs::{Checker, SelfKind};
use crate::flow::Flow;
use crate::tir::{Bind, FnId, FnKind};
use crate::traits::{Answer, Source as From};
use crate::ty::{AdtId, FN, FN_ONCE, ITERATOR, TraitRef, Ty};
use ahom_syntax::{Diagnostic, Span, ast};
use std::cell::RefCell;
use std::collections::HashMap;

pub type Region = usize;
pub type Regs = Vec<Region>;

/// Where a region of a closure comes from: a slot of its parameters, of what it captured, or of
/// its result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Slot {
    Param(usize),
    Capture(usize),
    Result(usize),
}

/// What the check of one body tells the others.
#[derive(Default)]
pub struct Shared {
    /// For each closure, the slots that its code links.
    pub closures: RefCell<HashMap<usize, Vec<(Slot, Slot)>>>,
    shapes: RefCell<HashMap<AdtId, Shape>>,
    /// The trait function behind each function of a trait's `impl`.
    pub wanted: HashMap<FnId, FnId>,
}

/// What a type of the program has besides its type arguments.
#[derive(Clone, Copy, Default)]
struct Shape {
    /// References of its own. They share a region.
    refs: bool,
    /// Whether that region has to match exactly, because something can be put in.
    firm: bool,
    /// A `&mut` of its own that is not behind another one. These share another region, because
    /// they may well end before what is behind them does.
    holder: bool,
    /// Whether something can be put in through it, so that the regions in its type arguments have
    /// to match exactly.
    exact: bool,
}

impl Shape {
    /// How many slots its own references have.
    fn own(self) -> usize {
        usize::from(self.refs) + usize::from(self.holder)
    }
}

/// How a type's own reference stands in it.
#[derive(Clone, Copy, PartialEq)]
pub enum Own {
    Plain,
    /// A `&mut` that is not behind another one.
    Holder,
    /// Behind a `&mut`.
    Exact,
    /// Stands for the references of a struct that also has a `&mut`, and maybe some behind it.
    Firm,
    /// The hidden type of an `impl Trait`.
    Hidden,
}

/// The type arguments of something generic, with their regions.
pub struct Inst {
    tys: Vec<Ty>,
    regs: Vec<Regs>,
    mix: Option<Region>,
}

/// What a result with references is borrowed from.
pub enum Source {
    Params(Vec<usize>),
    Unclear,
}

/// Whether a value of a type can hold references. Where it cannot, nothing with a region can be
/// put in either.
fn can_hold(ck: &Checker, ty: &Ty, seen: &mut Vec<AdtId>) -> bool {
    match ty {
        Ty::Tuple(ts) => ts.iter().any(|t| can_hold(ck, t, seen)),
        Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) | Ty::Box(t) | Ty::Range(t) | Ty::Ptr(_, t) => {
            can_hold(ck, t, seen)
        }
        Ty::Adt(id, args) => {
            if args.iter().any(|t| can_hold(ck, t, seen)) {
                return true;
            }
            if seen.contains(id) {
                return false;
            }
            seen.push(*id);
            // The type parameters in the fields stand for the arguments.
            ck.adts[*id].variants.iter().flat_map(|v| &v.fields).any(|f| {
                let ty = f.ty.map(&mut |t| matches!(t, Ty::Param(..)).then(Ty::unit));
                can_hold(ck, &ty, seen)
            })
        }
        Ty::Dyn(tr, _) => !ck.owned_trait(tr.id),
        Ty::Ref(..)
        | Ty::Iter(_)
        | Ty::Param(..)
        | Ty::Fn(..)
        | Ty::Closure(..)
        | Ty::Opaque(..)
        | Ty::Assoc(..) => true,
        _ => false,
    }
}

/// Whether something can be put into a type through what it holds, and whether that is so even
/// without a `&mut` in it.
fn puts_in(ck: &Checker, id: AdtId) -> (bool, bool) {
    let mut firm = false;
    let mut out = false;
    let mut seen = vec![id];
    let mut i = 0;
    while i < seen.len() {
        // Calls change the state of a layer, even through a shared reference.
        firm |= ck.layers.iter().any(|l| l.adt == seen[i]);
        for f in ck.adts[seen[i]].variants.iter().flat_map(|v| &v.fields) {
            f.ty.map(&mut |t| {
                if !can_hold(ck, t, &mut Vec::new()) {
                    return Some(t.clone());
                }
                out |=
                    matches!(t, Ty::Ref(true, _) | Ty::Ptr(true, _) | Ty::Assoc(..) | Ty::Fn(..));
                out |= matches!(t, Ty::Ref(true, _));
                // What a boxed function gets in a call, it cannot keep.
                let dynamic = matches!(t, Ty::Dyn(tr, _) if !ck.owned_trait(tr.id));
                out |= dynamic;
                firm |= matches!(t, Ty::Ptr(true, _) | Ty::Assoc(..) | Ty::Fn(..))
                    || dynamic && !matches!(t, Ty::Dyn(tr, _) if (FN..=FN_ONCE).contains(&tr.id));
                if let Ty::Adt(inner, _) = t
                    && !seen.contains(inner)
                {
                    seen.push(*inner);
                }
                None
            });
        }
        i += 1;
    }
    (out || firm, firm)
}

/// Notes the references in the type of a field.
fn find_refs(ck: &Checker, ty: &Ty, deep: bool, s: &mut Shape, seen: &mut Vec<(AdtId, bool)>) {
    let mut mark = || {
        s.refs = true;
        s.firm |= deep;
    };
    match ty {
        Ty::Ref(true, t) if !deep => {
            s.holder = true;
            find_refs(ck, t, true, s, seen);
        }
        Ty::Ref(_, t) => {
            mark();
            find_refs(ck, t, deep, s, seen);
        }
        Ty::Iter(t) => {
            mark();
            find_refs(ck, t, deep, s, seen);
        }
        Ty::Tuple(ts) => ts.iter().for_each(|t| find_refs(ck, t, deep, s, seen)),
        Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) | Ty::Box(t) | Ty::Range(t) => {
            find_refs(ck, t, deep, s, seen)
        }
        Ty::Ptr(_, t) => find_refs(ck, t, true, s, seen),
        Ty::Adt(id, args) => {
            if !seen.contains(&(*id, deep)) {
                seen.push((*id, deep));
            }
            if !args.is_empty() {
                let deep = deep || puts_in(ck, *id).0;
                args.iter().for_each(|t| find_refs(ck, t, deep, s, seen));
            }
        }
        Ty::Dyn(tr, _) if ck.owned_trait(tr.id) => {}
        Ty::Dyn(tr, assoc) => {
            mark();
            if !(FN..=FN_ONCE).contains(&tr.id) {
                let parts = tr.args.iter().chain(assoc.iter().map(|a| &a.1));
                parts.for_each(|t| find_refs(ck, t, true, s, seen));
            }
        }
        _ => {}
    }
}

impl Shared {
    pub fn new(ck: &Checker) -> Shared {
        let mut out = Shared::default();
        for i in &ck.trait_impls {
            let Some(tr) = &i.of_trait else { continue };
            for (name, id) in &i.fns {
                if let Some(&wanted) = ck.traits[tr.id].fns.get(name) {
                    out.wanted.insert(*id, wanted);
                }
            }
        }
        out
    }

    fn shape(&self, ck: &Checker, id: AdtId) -> Shape {
        if let Some(s) = self.shapes.borrow().get(&id) {
            return *s;
        }
        let (exact, firm) = puts_in(ck, id);
        let mut s = Shape { exact, firm, ..Shape::default() };
        // Types can hold each other, so this visits each one at most twice.
        let mut seen = vec![(id, false)];
        let mut i = 0;
        while i < seen.len() {
            let (id, deep) = seen[i];
            for f in ck.adts[id].variants.iter().flat_map(|v| &v.fields) {
                find_refs(ck, &f.ty, deep, &mut s, &mut seen);
            }
            i += 1;
        }
        self.shapes.borrow_mut().insert(id, s);
        s
    }

    /// The slots of a type, and whether each one has to match exactly.
    pub fn slots(&self, ck: &Checker, ty: &Ty) -> Vec<bool> {
        let mut out = Vec::new();
        self.add_slots(ck, ty, false, &mut out);
        out
    }

    fn add_slots(&self, ck: &Checker, ty: &Ty, exact: bool, out: &mut Vec<bool>) {
        match ty {
            Ty::Ref(m, t) => {
                out.push(exact);
                self.add_slots(ck, t, exact || *m, out);
            }
            Ty::Iter(t) => {
                out.push(exact);
                self.add_slots(ck, t, exact, out);
            }
            Ty::Tuple(ts) => ts.iter().for_each(|t| self.add_slots(ck, t, exact, out)),
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) | Ty::Box(t) | Ty::Range(t) => {
                self.add_slots(ck, t, exact, out)
            }
            Ty::Adt(id, args) => {
                let shape = self.shape(ck, *id);
                if shape.refs {
                    out.push(exact || shape.firm);
                }
                if shape.holder {
                    out.push(exact);
                }
                let exact = exact || shape.exact;
                args.iter().for_each(|t| self.add_slots(ck, t, exact, out));
            }
            Ty::Closure(id, args) => {
                for (how, t) in &ck.closures[*id].captures {
                    let t = t.subst(args);
                    match how {
                        Bind::Ref(m) => {
                            out.push(exact);
                            self.add_slots(ck, &t, exact || *m, out);
                        }
                        _ => self.add_slots(ck, &t, exact, out),
                    }
                }
            }
            Ty::Dyn(tr, _) if ck.owned_trait(tr.id) => {}
            Ty::Dyn(tr, assoc) => {
                out.push(exact);
                if !(FN..=FN_ONCE).contains(&tr.id) {
                    let parts = tr.args.iter().chain(assoc.iter().map(|a| &a.1));
                    parts.for_each(|t| self.add_slots(ck, t, true, out));
                }
            }
            Ty::Opaque(..) => out.push(true),
            Ty::Param(..) | Ty::Assoc(..) => out.push(exact),
            _ => {}
        }
    }

    /// Whether a type from a header has references that it does not get from a type parameter.
    pub fn has_own(&self, ck: &Checker, ty: &Ty) -> bool {
        ty.any(|t| match t {
            Ty::Dyn(tr, _) => !ck.owned_trait(tr.id),
            Ty::Ref(..) | Ty::Opaque(..) | Ty::Iter(_) => true,
            Ty::Adt(id, _) => self.shape(ck, *id).own() > 0,
            _ => false,
        })
    }

    /// The parameters that the references in a function's result come from.
    pub fn source(&self, ck: &Checker, id: FnId) -> Source {
        let f = &ck.fns[id];
        if !self.has_own(ck, &f.ret) {
            return Source::Params(Vec::new());
        }
        if !f.ast.origin.is_empty() {
            let at = |name: &str| {
                f.ast.params.iter().position(|p| match &p.kind {
                    ast::ParamKind::Typed(pat, _) => ck.source(pat.span) == name,
                    _ => name == "self",
                })
            };
            return Source::Params(f.ast.origin.iter().filter_map(|o| at(&o.name)).collect());
        }
        // Nobody sees the layer that a service's function belongs to.
        let hidden = ck.of_service(id);
        if matches!(f.self_kind, Some(SelfKind::Ref(_))) && !hidden {
            return Source::Params(vec![0]);
        }
        let all = usize::from(hidden)..f.ast.params.len();
        let own: Vec<usize> = all.clone().filter(|&i| self.has_own(ck, &f.params[i])).collect();
        match own.len() {
            0 => {
                Source::Params(all.filter(|&i| !self.slots(ck, &f.params[i]).is_empty()).collect())
            }
            1 => Source::Params(own),
            _ if own[0] == 0 && f.self_kind.is_some() && !hidden => Source::Params(vec![0]),
            _ => Source::Unclear,
        }
    }
}

impl<'c, 'a> Flow<'c, 'a> {
    pub fn slots(&self, ty: &Ty) -> Vec<bool> {
        self.shared.slots(self.ck, ty)
    }

    pub fn region(&mut self) -> Region {
        self.regions += 1;
        self.regions - 1
    }

    pub fn fresh(&mut self, ty: &Ty) -> Regs {
        (0..self.slots(ty).len()).map(|_| self.region()).collect()
    }

    pub fn link(&mut self, from: Region, to: Region) {
        if from != to {
            self.links.push((from, to, self.span));
        }
    }

    fn same(&mut self, a: Region, b: Region) {
        self.link(a, b);
        self.link(b, a);
    }

    /// A value goes to a place of type `ty`.
    pub fn pass(&mut self, from: &[Region], to: &[Region], ty: &Ty) {
        let exact = self.slots(ty);
        if from.len() == to.len() && to.len() == exact.len() {
            for i in 0..to.len() {
                self.link(from[i], to[i]);
                if exact[i] {
                    self.link(to[i], from[i]);
                }
            }
            return;
        }
        for (i, &to) in to.iter().enumerate() {
            for &from in from {
                self.link(from, to);
                if exact.get(i) == Some(&true) {
                    self.link(to, from);
                }
            }
        }
    }

    pub fn inst(&self, tys: &[Ty], regs: Vec<Regs>) -> Inst {
        Inst { tys: tys.to_vec(), regs, mix: None }
    }

    /// Splits the regions of a list of types.
    pub fn split(&self, tys: &[Ty], regs: &[Region]) -> Vec<Regs> {
        let mut at = 0;
        let mut out = Vec::new();
        for t in tys {
            let n = self.slots(t).len();
            out.push(regs.iter().skip(at).take(n).copied().collect());
            at += n;
        }
        out
    }

    /// One region for everything in the type arguments.
    fn mix(&mut self, inst: &mut Inst) -> Region {
        if let Some(m) = inst.mix {
            return m;
        }
        let m = self.region();
        for r in inst.regs.iter().flatten() {
            self.same(m, *r);
        }
        inst.mix = Some(m);
        m
    }

    /// The regions of a type from a header. `own` gives those of its own references.
    pub fn walk(
        &mut self,
        ty: &Ty,
        inst: &mut Inst,
        own: &mut dyn FnMut(&mut Self, Own) -> Region,
    ) -> Regs {
        let mut out = Vec::new();
        self.walk_in(ty, inst, false, own, &mut out);
        out
    }

    fn walk_in(
        &mut self,
        ty: &Ty,
        inst: &mut Inst,
        exact: bool,
        own: &mut dyn FnMut(&mut Self, Own) -> Region,
        out: &mut Regs,
    ) {
        let kind = if exact { Own::Exact } else { Own::Plain };
        let holder = if exact { Own::Exact } else { Own::Holder };
        match ty {
            Ty::Ref(m, t) => {
                out.push(own(self, if *m { holder } else { kind }));
                self.walk_in(t, inst, exact || *m, own, out);
            }
            Ty::Iter(t) => {
                out.push(own(self, kind));
                self.walk_in(t, inst, exact, own, out);
            }
            Ty::Tuple(ts) => ts.iter().for_each(|t| self.walk_in(t, inst, exact, own, out)),
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) | Ty::Box(t) | Ty::Range(t) => {
                self.walk_in(t, inst, exact, own, out)
            }
            Ty::Adt(id, args) => {
                let shape = self.shared.shape(self.ck, *id);
                if shape.refs {
                    out.push(own(
                        self,
                        if shape.firm && shape.holder && !exact { Own::Firm } else { kind },
                    ));
                }
                if shape.holder {
                    out.push(own(self, holder));
                }
                let exact = exact || shape.exact;
                args.iter().for_each(|t| self.walk_in(t, inst, exact, own, out));
            }
            Ty::Dyn(tr, _) if self.ck.owned_trait(tr.id) => {}
            Ty::Dyn(tr, assoc) => {
                out.push(own(self, kind));
                if !(FN..=FN_ONCE).contains(&tr.id) {
                    let parts = tr.args.iter().chain(assoc.iter().map(|a| &a.1));
                    parts.for_each(|t| self.walk_in(t, inst, true, own, out));
                }
            }
            Ty::Opaque(..) => out.push(own(self, Own::Hidden)),
            Ty::Param(i, _) => out.extend(inst.regs.get(*i).into_iter().flatten()),
            Ty::Assoc(on, tr, name) => {
                let regs = self.projected(on, tr, name, inst, exact);
                out.extend(regs);
            }
            Ty::Closure(..) => {
                let known = self.ck.normalize(&ty.subst(&inst.tys));
                let n = self.slots(&known).len();
                if n > 0 {
                    let m = self.mix(inst);
                    out.extend(std::iter::repeat_n(m, n));
                }
            }
            _ => {}
        }
    }

    /// The regions of an associated type, found through the `impl` that sets it.
    fn projected(
        &mut self,
        on: &Ty,
        tr: &TraitRef,
        name: &str,
        inst: &mut Inst,
        exact: bool,
    ) -> Regs {
        // A result only takes from what the type holds. A parameter could put something in.
        let gives = self.gives && !exact;
        let known = self.ck.normalize(&on.subst(&inst.tys));
        let tr_known = TraitRef {
            id: tr.id,
            args: tr.args.iter().map(|t| self.ck.normalize(&t.subst(&inst.tys))).collect(),
        };
        let whole = Ty::Assoc(Box::new(known.clone()), tr_known.clone(), name.into());
        let n = self.slots(&self.ck.normalize(&whole)).len();
        if n == 0 {
            return Vec::new();
        }
        let mut regs = self.walk(on, inst, &mut |s, _| s.region());
        if let (Ty::Iter(_), ITERATOR) = (&known, tr.id) {
            return regs.split_off(1);
        }
        for t in &tr.args {
            regs.extend(self.walk(t, inst, &mut |s, _| s.region()));
        }
        if let Answer::Yes(From::Impl(i, args)) = self.ck.solve(&known, &tr_known)
            && let Some(decl) = self.ck.trait_impls[i].assoc.get(name)
        {
            let ck = self.ck;
            let def = &ck.trait_impls[i];
            let mut found = vec![Vec::new(); args.len()];
            let of = def.of_trait.as_ref().unwrap();
            let mut at = 0;
            for (d, t) in [(&def.ty, &known)].into_iter().chain(of.args.iter().zip(&tr_known.args))
            {
                let n = self.slots(t).len();
                self.matching(d, t, &regs[at..at + n], &mut found);
                at += n;
            }
            // For what the `impl` does not spell out, everything counts.
            let mut own = None;
            let mut rest = |s: &mut Self| {
                *own.get_or_insert_with(|| {
                    let m = s.region();
                    regs.iter().for_each(|r| s.same(m, *r));
                    m
                })
            };
            let mut parts = Vec::new();
            for (f, t) in found.into_iter().zip(&args) {
                parts.push(match self.merged(f) {
                    Some(regs) => regs,
                    None => self.slots(t).iter().map(|_| rest(self)).collect(),
                });
            }
            let mut inner = self.inst(&args, parts);
            let mut taken = None;
            let out = self.walk(decl, &mut inner, &mut |s, kind| {
                if !gives || !matches!(kind, Own::Plain | Own::Holder) {
                    return rest(s);
                }
                *taken.get_or_insert_with(|| {
                    let m = s.region();
                    regs.iter().for_each(|r| s.link(*r, m));
                    m
                })
            });
            if out.len() == n {
                return out;
            }
        }
        let m = self.region();
        regs.iter().for_each(|r| self.same(m, *r));
        vec![m; n]
    }

    /// For each slot of a type, whether it belongs to a type parameter of this function.
    pub fn from_params(&mut self, ty: &Ty) -> Vec<bool> {
        let mut count = 0;
        ty.map(&mut |t| {
            if let Ty::Param(i, _) = t {
                count = count.max(i + 1);
            }
            None
        });
        let mark = self.region();
        let mut inst = self.inst(&[], vec![vec![mark]; count]);
        if ty.any(|t| matches!(t, Ty::Assoc(..) | Ty::Closure(..))) {
            return vec![false; self.slots(ty).len()];
        }
        self.walk(ty, &mut inst, &mut |s, _| s.region()).iter().map(|r| *r == mark).collect()
    }

    /// Finds the regions of the type parameters in `decl`, which stands for `ty`.
    fn matching(&self, decl: &Ty, ty: &Ty, regs: &[Region], found: &mut [Vec<Regs>]) {
        let list = |ds: &[Ty], ts: &[Ty], regs: &[Region], found: &mut [Vec<Regs>]| {
            for ((d, t), regs) in ds.iter().zip(ts).zip(self.split(ts, regs)) {
                self.matching(d, t, &regs, found);
            }
        };
        match (decl, ty) {
            (Ty::Param(i, _), _) => found[*i].push(regs.to_vec()),
            (Ty::Ref(_, d), Ty::Ref(_, t)) | (Ty::Iter(d), Ty::Iter(t)) => {
                self.matching(d, t, &regs[1..], found)
            }
            (Ty::Array(d, _), Ty::Array(t, _))
            | (Ty::Slice(d), Ty::Slice(t))
            | (Ty::Vec(d), Ty::Vec(t))
            | (Ty::Range(d), Ty::Range(t))
            | (Ty::Box(d), Ty::Box(t)) => self.matching(d, t, regs, found),
            (Ty::Tuple(ds), Ty::Tuple(ts)) => list(ds, ts, regs, found),
            (Ty::Adt(id, ds), Ty::Adt(_, ts)) => {
                let skip = self.shared.shape(self.ck, *id).own();
                list(ds, ts, &regs[skip..], found)
            }
            _ => {}
        }
    }

    /// Makes sure that there is a region for each slot of `ty`.
    fn fitted(&mut self, regs: Regs, ty: &Ty, inst: &mut Inst) -> Regs {
        let n = self.slots(ty).len();
        if regs.len() == n {
            return regs;
        }
        let m = self.mix(inst);
        regs.iter().for_each(|r| self.same(m, *r));
        vec![m; n]
    }

    /// The regions of a field of type `ty` in a value of type `of`.
    pub fn field_regs(
        &mut self,
        of: &Ty,
        regs: &[Region],
        variant: usize,
        i: usize,
        ty: &Ty,
    ) -> Regs {
        match of {
            Ty::Tuple(ts) => self.split(ts, regs).get(i).cloned().unwrap_or_default(),
            Ty::Adt(id, args) => {
                let shape = self.shared.shape(self.ck, *id);
                let skip = shape.own().min(regs.len());
                let refs = if shape.refs { regs.first().copied() } else { None };
                let holder = if shape.holder { regs.get(skip - 1).copied() } else { None };
                let parts = self.split(args, &regs[skip..]);
                let mut inst = self.inst(args, parts);
                let fields = &self.ck.adts[*id].variants[variant].fields;
                let Some(decl) = fields.get(i).map(|f| f.ty.clone()) else { return Vec::new() };
                let out = self.walk(&decl, &mut inst, &mut |s, kind| {
                    let own = if kind == Own::Holder { holder.or(refs) } else { refs.or(holder) };
                    own.unwrap_or_else(|| s.region())
                });
                self.fitted(out, ty, &mut inst)
            }
            _ => regs.to_vec(),
        }
    }

    /// Calls a function with `args`, whose types are `tys`. Gives the regions of the result.
    pub fn call(&mut self, id: FnId, targs: &[Ty], args: &[Regs], tys: &[Ty], ret: &Ty) -> Regs {
        let fresh = targs.iter().map(|t| self.fresh(t)).collect();
        let mut inst = self.inst(targs, fresh);
        let ck = self.ck;
        let f = &ck.fns[id];
        let mut params = Vec::new();
        for ((decl, arg), ty) in f.params.iter().zip(args).zip(tys) {
            let regs = self.walk(decl, &mut inst, &mut |s, _| s.region());
            self.pass(arg, &regs, ty);
            params.push(regs);
        }
        if ck.joins_scope(id) {
            let held = params[0][1];
            // The tasks need what they borrow until the end of the scope, but nothing they borrow
            // needs the scope.
            params.last().unwrap().clone().into_iter().for_each(|r| self.link(r, held));
        }
        let sources = match self.shared.source(ck, id) {
            Source::Params(ps) => ps,
            Source::Unclear => (0..params.len()).collect(),
        };
        let mut all: Regs = Vec::new();
        let mut inner: Regs = Vec::new();
        let mut firm: Regs = Vec::new();
        for &i in &sources {
            let Some(regs) = params.get(i) else { continue };
            all.extend(regs);
            let skip = usize::from(matches!(f.params[i], Ty::Ref(..)));
            inner.extend(&regs[skip.min(regs.len())..]);
            // A `&mut` goes into the `&mut` of the result.
            let skip = usize::from(matches!(f.params[i], Ty::Ref(true, _)));
            firm.extend(&regs[skip.min(regs.len())..]);
        }
        let every: Regs = params.iter().chain(&inst.regs).flatten().copied().collect();
        self.gives = true;
        let out = self.walk(&f.ret, &mut inst, &mut |s, kind| {
            let r = s.region();
            match kind {
                Own::Plain | Own::Holder => all.iter().for_each(|a| s.link(*a, r)),
                Own::Exact => inner.iter().for_each(|a| s.same(*a, r)),
                Own::Firm => {
                    firm.iter().for_each(|a| s.link(*a, r));
                    inner.iter().for_each(|a| s.same(*a, r));
                }
                Own::Hidden => every.iter().for_each(|a| s.link(*a, r)),
            }
            r
        });
        self.gives = false;
        let out = self.fitted(out, ret, &mut inst);
        for p in f.outer_preds.iter().chain(&f.preds) {
            self.bound(p, &mut inst);
        }
        out
    }

    /// What a bound of a function that is called says about the regions of its arguments.
    fn bound(&mut self, p: &crate::ty::Pred, inst: &mut Inst) {
        let on = self.walk(&p.ty, inst, &mut |s, _| s.region());
        if !(FN..=FN_ONCE).contains(&p.tr.id) {
            self.tied(p, &on, inst);
            for (name, ty) in &p.assoc {
                let regs = self.walk(ty, inst, &mut |s, _| s.region());
                let given = self.projected(&p.ty, &p.tr, name, inst, true);
                if given.len() == regs.len() {
                    given.iter().zip(&regs).for_each(|(g, r)| self.same(*g, *r));
                    continue;
                }
                for r in &regs {
                    on.iter().for_each(|o| self.same(*o, *r));
                }
            }
            return;
        }
        let ty = self.ck.normalize(&p.ty.subst(&inst.tys));
        let ret = p.assoc.first().map_or(Ty::unit(), |a| a.1.clone());
        self.used_as(&ty, &on, &p.tr.args[0], &ret, inst);
    }

    /// What is given to a trait's functions may stay in the value, if the `impl` uses the same type
    /// parameter for both, as in `impl<T> Keep<T> for Bag<T>`.
    fn tied(&mut self, p: &crate::ty::Pred, on: &[Region], inst: &mut Inst) {
        let mut late = Vec::new();
        let args: Vec<Regs> =
            p.tr.args
                .iter()
                .map(|t| {
                    self.walk(t, inst, &mut |s, _| {
                        late.push(s.region());
                        *late.last().unwrap()
                    })
                })
                .collect();
        if args.iter().all(|a| a.is_empty()) || self.depth > 8 {
            return;
        }
        let ty = self.ck.normalize(&p.ty.subst(&inst.tys));
        let known: Vec<Ty> =
            p.tr.args.iter().map(|t| self.ck.normalize(&t.subst(&inst.tys))).collect();
        let first = self.links.len();
        if let Ty::Dyn(..) = ty {
            for a in args.iter().flatten() {
                on.iter().skip(1).for_each(|o| self.same(*a, *o));
            }
        } else {
            let tr = TraitRef { id: p.tr.id, args: known };
            let Answer::Yes(From::Impl(i, tys)) = self.ck.solve(&ty, &tr) else { return };
            let ck = self.ck;
            let def = &ck.trait_impls[i];
            let mut found = vec![Vec::new(); tys.len()];
            self.matching(&def.ty, &ty, on, &mut found);
            let of = def.of_trait.as_ref().unwrap();
            for ((d, t), regs) in of.args.iter().zip(&tr.args).zip(&args) {
                self.matching(d, t, regs, &mut found);
            }
            let regs = found
                .into_iter()
                .zip(&tys)
                .map(|(f, t)| self.merged(f).unwrap_or_else(|| self.fresh(t)))
                .collect();
            let mut inner = self.inst(&tys, regs);
            self.depth += 1;
            def.preds.iter().for_each(|p| self.bound(p, &mut inner));
            self.depth -= 1;
        }
        // References in the bound itself only last for one call.
        if self.links[first..].iter().any(|l| late.contains(&l.0) && on.contains(&l.1)) {
            self.short.push(self.span);
        }
    }

    /// The regions of one type parameter, from all places that have it.
    fn merged(&mut self, found: Vec<Regs>) -> Option<Regs> {
        let mut all = found.into_iter();
        let first = all.next()?;
        for other in all {
            for (a, b) in first.iter().zip(&other) {
                self.same(*a, *b);
            }
        }
        Some(first)
    }

    /// A function value of type `ty` is used as `Fn(params) -> ret`. References in `params` only
    /// last for one call.
    pub fn used_as(&mut self, ty: &Ty, on: &[Region], params: &Ty, ret: &Ty, inst: &mut Inst) {
        let mut late = Vec::new();
        let mut open = Vec::new();
        let params = self.walk(params, inst, &mut |s, _| {
            late.push(s.region());
            *late.last().unwrap()
        });
        let ret = self.walk(ret, inst, &mut |s, _| {
            open.push(s.region());
            *open.last().unwrap()
        });
        let edges = self.through(ty, on, &params, &ret);
        for (from, to) in edges {
            if late.contains(&from) && !open.contains(&to) {
                self.short.push(self.span);
            } else {
                self.link(from, to);
            }
        }
    }

    /// How a function value links its arguments, what it holds, and its result.
    pub fn through(
        &self,
        ty: &Ty,
        on: &[Region],
        params: &[Region],
        ret: &[Region],
    ) -> Vec<(Region, Region)> {
        let (mut ty, mut on) = (ty, on);
        while let Ty::Ref(..) | Ty::Box(_) = ty {
            match ty {
                Ty::Ref(_, t) => (ty, on) = (t, on.get(1..).unwrap_or(&[])),
                Ty::Box(t) => ty = t,
                _ => unreachable!(),
            }
        }
        let mut out = Vec::new();
        if let Ty::Closure(id, _) = ty
            && let Some(links) = self.shared.closures.borrow().get(id)
        {
            let get = |s: &Slot| match s {
                Slot::Param(i) => params.get(*i).copied(),
                Slot::Capture(i) => on.get(*i).copied(),
                Slot::Result(i) => ret.get(*i).copied(),
            };
            for (a, b) in links {
                if let (Some(a), Some(b)) = (get(a), get(b)) {
                    out.push((a, b));
                }
            }
            return out;
        }
        for &r in ret {
            out.extend(params.iter().chain(on).map(|p| (*p, r)));
        }
        out
    }

    /// Sets up what a function may assume about the references that it gets, and has to keep
    /// about its result. Gives the regions of the parameters and of the result.
    pub fn header(&mut self, id: FnId, params: &[Ty], ret: &Ty) -> (Vec<Regs>, Regs) {
        let ck = self.ck;
        // Everything that comes from type parameters.
        let general = self.universal();
        let count = ck.fns[id].generics.len();
        let tys: Vec<Ty> = (0..count).map(|i| ck.fns[id].generics[i].param(i)).collect();
        let mut inst = self.inst(&tys, vec![vec![general]; count]);
        inst.mix = Some(general);
        let mut out = Vec::new();
        for ty in params {
            let regs = self.walk(ty, &mut inst, &mut |s, _| s.universal());
            self.nested(ty, &regs);
            out.push(regs);
        }
        let wanted = self.shared.wanted.get(&id).copied();
        let decl = wanted.unwrap_or(id);
        // Where a trait only says `Self::Item`, callers know of nothing but the type itself.
        let fixed = wanted.is_some_and(|w| !self.shared.has_own(ck, &ck.fns[w].ret));
        let mut all: Regs = Vec::new();
        let mut inner: Regs = Vec::new();
        let mut firm: Regs = Vec::new();
        let sources = match self.shared.source(ck, decl) {
            _ if fixed => vec![0],
            Source::Params(ps) => ps,
            Source::Unclear => {
                if !ck.fns[id].ast.origin.is_empty() || wanted.is_none() {
                    self.unclear(id);
                }
                (0..out.len()).collect()
            }
        };
        for i in sources {
            let Some(regs) = out.get(i) else { continue };
            // With `self` by value, the reference is a part of the type and not a borrow of it.
            let whole = fixed && ck.fns[id].self_kind == Some(SelfKind::Value);
            let borrow = matches!(params[i], Ty::Ref(..)) && !whole;
            let skip = usize::from(borrow).min(regs.len());
            all.extend(&regs[if fixed { skip } else { 0 }..]);
            inner.extend(&regs[skip..]);
            let outer = !fixed && !matches!(params[i], Ty::Ref(true, _));
            firm.extend(&regs[if outer { 0 } else { skip }..]);
        }
        let every: Regs = out.iter().flatten().copied().chain([general]).collect();
        let result = self.walk(ret, &mut inst, &mut |s, kind| {
            let r = s.universal();
            s.results.push(r);
            let from = match kind {
                Own::Plain | Own::Holder => &all,
                Own::Firm => &firm,
                Own::Exact => &inner,
                Own::Hidden => &every,
            };
            s.allowed.extend(from.iter().map(|a| (*a, r)));
            if matches!(kind, Own::Exact | Own::Firm) {
                s.allowed.extend(inner.iter().map(|a| (r, *a)));
            }
            r
        });
        self.general = Some(general);
        (out, result)
    }

    fn unclear(&mut self, id: FnId) {
        let f = &self.ck.fns[id];
        let span = f.ast.ret.as_ref().map_or(f.span, |t| t.span);
        let d =
            Diagnostic::error("E0409", span, "it is not clear what this result is borrowed from")
                .help("name the parameter, as in `-> &str from a`, or several: `from {a, b}`");
        self.diags.push(d);
    }

    pub fn universal(&mut self) -> Region {
        let r = self.region();
        self.universals.push(r);
        r
    }

    /// What is behind a reference lives at least as long as the reference.
    fn nested(&mut self, ty: &Ty, regs: &[Region]) {
        match ty {
            Ty::Ref(_, t) | Ty::Iter(t) if !regs.is_empty() => {
                self.allowed.extend(regs[1..].iter().map(|r| (*r, regs[0])));
                self.nested(t, &regs[1..]);
            }
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) | Ty::Box(t) => self.nested(t, regs),
            Ty::Tuple(ts) => {
                for (t, regs) in ts.iter().zip(self.split(ts, regs)) {
                    self.nested(t, &regs);
                }
            }
            Ty::Adt(id, args) => {
                let shape = self.shared.shape(self.ck, *id);
                if shape.own() == 2 && shape.firm && regs.len() > 1 {
                    self.allowed.push((regs[0], regs[1]));
                }
                let parts = self.split(args, regs.get(shape.own()..).unwrap_or(&[]));
                for (t, regs) in args.iter().zip(parts) {
                    self.nested(t, &regs);
                }
            }
            _ => {}
        }
    }

    /// The regions of what a built-in function gives back.
    pub fn builtin(&mut self, b: crate::tir::Builtin, args: &[Regs], tys: &[Ty], ret: &Ty) -> Regs {
        use crate::tir::Builtin as B;
        let out = self.fresh(ret);
        let Some(first) = args.first() else { return out };
        let inner = match tys[0] {
            Ty::Ref(..) => first.get(1..).unwrap_or(&[]),
            _ => &first[..],
        };
        if matches!(b, B::VecPush | B::Insert | B::Replace) {
            let last = args.last().unwrap();
            for (from, to) in last.iter().zip(inner) {
                self.same(*from, *to);
            }
        }
        if b == B::Min || b == B::Max {
            args.iter().for_each(|a| self.pass(a, &out, ret));
            return out;
        }
        // The regions of the items come last. What stands before them is the borrow itself.
        let inner = if b == B::Next && !inner.is_empty() { &inner[1..] } else { inner };
        let extra = out.len().saturating_sub(inner.len());
        for (from, to) in inner.iter().zip(&out[extra..]) {
            self.same(*from, *to);
        }
        let takes = matches!(
            b,
            B::Pop | B::Remove | B::Replace | B::Next | B::Clone | B::ToVec | B::IntoItems
        );
        if !takes && matches!(tys[0], Ty::Ref(..)) {
            for to in &out[..extra] {
                self.link(first[0], *to);
            }
        }
        out
    }

    /// What a closure of kind `kind` holds, as seen from inside: for each captured variable, the
    /// references that it is reached through, and its regions.
    pub fn captured(
        &mut self,
        how: Bind,
        ty: &Ty,
        kind: FnKind,
        this: Region,
    ) -> (Vec<(bool, Region)>, Regs) {
        let mut through = Vec::new();
        let mut held = Vec::new();
        match how {
            Bind::Ref(m) => {
                let r = self.universal();
                if m {
                    through.push((true, this));
                }
                through.push((m, r));
                held.push(r);
            }
            _ if kind != FnKind::Once => through.push((kind == FnKind::Mut, this)),
            _ => {}
        }
        for _ in self.slots(ty) {
            let r = self.universal();
            held.push(r);
        }
        (through, held)
    }

    pub fn at(&mut self, span: Span) -> Span {
        std::mem::replace(&mut self.span, span)
    }
}
