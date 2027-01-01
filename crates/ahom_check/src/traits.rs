//! Finds out which types implement which traits.

use crate::defs::{Checker, Def, FnDef, Generic, ImplDef, ModId, Ns, PathError, TyScope};
use crate::tir::{Bind, ConstId, FnId};
use crate::ty::{
    AdtId, Cap, DROP, FN, FN_MUT, FN_ONCE, ITERATOR, OPS, Pred, TraitId, TraitRef, Ty, trait_op,
};
use ahom_syntax::ast::*;
use ahom_syntax::{Diagnostic, Span};
use std::collections::HashMap;

pub struct TraitDef<'a> {
    pub name: String,
    pub module: ModId,
    pub ast: &'a TraitItem,
    /// `Self` comes first.
    pub generics: Vec<Generic>,
    /// The bounds on `Self` that come from other traits.
    pub supers: Vec<Pred>,
    /// Associated types, with the bounds on each.
    pub assoc: Vec<(String, Vec<Pred>)>,
    pub fns: HashMap<String, FnId>,
    pub consts: HashMap<String, ConstId>,
}

/// Why a type implements a trait.
#[derive(Clone, PartialEq, Debug)]
pub enum Source {
    /// A bound that is in force, or part of the type itself.
    Given(Pred),
    /// An `impl`, with its type arguments.
    Impl(usize, Vec<Ty>),
    Builtin,
}

#[derive(Clone, PartialEq, Debug)]
pub enum Answer {
    Yes(Source),
    /// It depends on types that are not known yet. These could apply.
    Maybe(Vec<Source>),
    No,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Fit {
    No,
    Maybe,
    Yes,
}

/// Compares types, where the first `binds.len()` parameters of `pat` stand for any type.
fn fit(pat: &Ty, ty: &Ty, binds: &mut [Option<Ty>]) -> Fit {
    match (pat, ty) {
        (Ty::Param(i, _), _) if *i < binds.len() => match binds[*i].clone() {
            None => {
                binds[*i] = Some(ty.clone());
                Fit::Yes
            }
            Some(t) => fit(&t, ty, &mut []),
        },
        (Ty::Infer(a), Ty::Infer(b)) if a == b => Fit::Yes,
        (Ty::Infer(_), _) | (_, Ty::Infer(_)) => Fit::Maybe,
        (Ty::Error, _) | (_, Ty::Error) => Fit::Yes,
        (Ty::Adt(x, xs), Ty::Adt(y, ys)) if x == y => {
            all(binds, &xs.iter().collect::<Vec<_>>(), &ys.iter().collect::<Vec<_>>())
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
            all(binds, &xs.iter().collect::<Vec<_>>(), &ys.iter().collect::<Vec<_>>())
        }
        (Ty::Array(a, n), Ty::Array(b, m)) => all(binds, &[a, n], &[b, m]),
        (Ty::Ref(m, a), Ty::Ref(n, b)) | (Ty::Ptr(m, a), Ty::Ptr(n, b)) if m == n => {
            all(binds, &[a], &[b])
        }
        (Ty::Vec(a), Ty::Vec(b))
        | (Ty::Box(a), Ty::Box(b))
        | (Ty::Slice(a), Ty::Slice(b))
        | (Ty::Range(a), Ty::Range(b))
        | (Ty::Iter(a), Ty::Iter(b)) => all(binds, &[a], &[b]),
        (Ty::Closure(x, xs), Ty::Closure(y, ys)) | (Ty::Opaque(x, xs), Ty::Opaque(y, ys))
            if x == y =>
        {
            all(binds, &xs.iter().collect::<Vec<_>>(), &ys.iter().collect::<Vec<_>>())
        }
        (Ty::Fn(xs, a), Ty::Fn(ys, b)) if xs.len() == ys.len() => {
            let xs: Vec<&Ty> = xs.iter().chain([&**a]).collect();
            let ys: Vec<&Ty> = ys.iter().chain([&**b]).collect();
            all(binds, &xs, &ys)
        }
        (Ty::Dyn(x, a), Ty::Dyn(y, b)) if x.id == y.id && a.len() == b.len() => {
            let xs: Vec<&Ty> = x.args.iter().chain(a.iter().map(|a| &a.1)).collect();
            let ys: Vec<&Ty> = y.args.iter().chain(b.iter().map(|b| &b.1)).collect();
            all(binds, &xs, &ys)
        }
        (Ty::Assoc(a, x, n), Ty::Assoc(b, y, m)) if n == m && x.id == y.id => {
            let xs: Vec<&Ty> = x.args.iter().chain([&**a]).collect();
            let ys: Vec<&Ty> = y.args.iter().chain([&**b]).collect();
            all(binds, &xs, &ys)
        }
        _ if pat == ty => Fit::Yes,
        _ => Fit::No,
    }
}

/// Compares lists. Every part is visited, so that every parameter is bound.
fn all(binds: &mut [Option<Ty>], xs: &[&Ty], ys: &[&Ty]) -> Fit {
    xs.iter().zip(ys).map(|(x, y)| fit(x, y, binds)).fold(Fit::Yes, Fit::min)
}

impl<'a> Checker<'a> {
    /// Adds what the given bounds imply: the traits behind each trait, and the bounds on their
    /// associated types.
    pub fn elaborate(&self, preds: Vec<Pred>) -> Vec<Pred> {
        let mut out: Vec<Pred> = Vec::new();
        let mut todo: Vec<(Pred, usize)> = preds.into_iter().rev().map(|p| (p, 0)).collect();
        while let Some((p, depth)) = todo.pop() {
            if out.contains(&p) {
                continue;
            }
            if p.tr.id == FN || p.tr.id == FN_MUT {
                // What can be called often can be called once.
                let mut next = p.clone();
                next.tr.id += 1;
                todo.push((next, depth));
            }
            let t = &self.traits[p.tr.id];
            let args: Vec<Ty> = std::iter::once(p.ty.clone()).chain(p.tr.args.clone()).collect();
            if depth < 4 {
                // `T: Iterator<Item = u8>` makes a bound on `T::Item` one on `u8`.
                let mut known = |t: &Ty| match t {
                    Ty::Assoc(on, tr, name) if **on == p.ty && *tr == p.tr => {
                        p.assoc.iter().find(|(n, _)| n == name).map(|(_, t)| t.clone())
                    }
                    _ => None,
                };
                for s in t.supers.iter().chain(t.assoc.iter().flat_map(|(_, bounds)| bounds)) {
                    let mut s = s.subst(&args);
                    s.ty = s.ty.map(&mut known);
                    for t in s.tr.args.iter_mut().chain(s.assoc.iter_mut().map(|a| &mut a.1)) {
                        *t = t.map(&mut known);
                    }
                    todo.push((s, depth + 1));
                }
            }
            out.push(p);
        }
        out
    }

    /// What an `impl Trait` or `dyn Trait` says about itself.
    pub fn own_bounds(&self, ty: &Ty) -> Vec<Pred> {
        match ty {
            Ty::Opaque(f, args) => {
                let bounds = self.fns[*f].opaque.iter().map(|p| p.subst(args)).collect();
                self.elaborate(bounds)
            }
            Ty::Dyn(tr, assoc) => {
                let p = Pred { ty: ty.clone(), tr: tr.clone(), assoc: assoc.clone() };
                self.elaborate(vec![p])
            }
            _ => Vec::new(),
        }
    }

    /// The parameters and result of a function pointer or closure.
    pub fn callable(&self, ty: &Ty) -> Option<(Vec<Ty>, Ty)> {
        match ty {
            Ty::Fn(params, ret) => Some((params.clone(), (**ret).clone())),
            Ty::Closure(id, args) => {
                let c = &self.closures[*id];
                Some((c.params.iter().map(|t| t.subst(args)).collect(), c.ret.subst(args)))
            }
            Ty::Ref(_, t) | Ty::Box(t) => {
                if let Ty::Dyn(tr, assoc) = &**t
                    && (FN..=FN_ONCE).contains(&tr.id)
                    && let Ty::Tuple(params) = &tr.args[0]
                {
                    return Some((params.clone(), assoc[0].1.clone()));
                }
                self.callable(t)
            }
            _ => None,
        }
    }

    /// Makes other bounds apply, and returns the ones that did.
    pub fn enter(&mut self, preds: &[Pred]) -> Vec<Pred> {
        let env = self.elaborate(preds.to_vec());
        std::mem::replace(&mut self.env, env)
    }

    pub fn solve(&self, ty: &Ty, tr: &TraitRef) -> Answer {
        self.solve_at(ty, tr, 0)
    }

    fn solve_at(&self, ty: &Ty, tr: &TraitRef, depth: usize) -> Answer {
        if matches!(ty, Ty::Error | Ty::Never) {
            return Answer::Yes(Source::Builtin);
        }
        if depth > 32 {
            return Answer::No;
        }
        let mut maybe = Vec::new();
        let own = self.own_bounds(ty);
        for p in self.env.iter().chain(&own).filter(|p| p.tr.id == tr.id) {
            let args = p.tr.args.iter().zip(&tr.args).map(|(a, b)| fit(a, b, &mut []));
            match args.fold(fit(&p.ty, ty, &mut []), Fit::min) {
                Fit::Yes => return Answer::Yes(Source::Given(p.clone())),
                Fit::Maybe => maybe.push(Source::Given(p.clone())),
                Fit::No => {}
            }
        }
        if let Ty::Infer(_) = ty {
            // Almost anything could still fit.
            return Answer::Maybe(Vec::new());
        }
        match self.built_in(ty, tr) {
            Fit::Yes => return Answer::Yes(Source::Builtin),
            Fit::Maybe => maybe.push(Source::Builtin),
            Fit::No => {}
        }
        match self.impls_at(ty, tr, depth) {
            Answer::Yes(s) => return Answer::Yes(s),
            Answer::Maybe(more) => maybe.extend(more),
            Answer::No => {}
        }
        if maybe.is_empty() { Answer::No } else { Answer::Maybe(maybe) }
    }

    /// Like `solve`, but only looks at `impl`s.
    pub fn solve_impls(&self, ty: &Ty, tr: &TraitRef) -> Answer {
        self.impls_at(ty, tr, 0)
    }

    fn impls_at(&self, ty: &Ty, tr: &TraitRef, depth: usize) -> Answer {
        let mut maybe = Vec::new();
        for (i, def) in self.trait_impls.iter().enumerate() {
            if def.of_trait.as_ref().is_none_or(|t| t.id != tr.id) {
                continue;
            }
            match self.try_impl(def, ty, tr, depth) {
                (Fit::Yes, args) => return Answer::Yes(Source::Impl(i, args)),
                (Fit::Maybe, args) => maybe.push(Source::Impl(i, args)),
                (Fit::No, _) => {}
            }
        }
        if maybe.is_empty() { Answer::No } else { Answer::Maybe(maybe) }
    }

    fn try_impl(&self, def: &ImplDef, ty: &Ty, tr: &TraitRef, depth: usize) -> (Fit, Vec<Ty>) {
        let mut binds = vec![None; def.generics];
        let of = def.of_trait.as_ref().unwrap();
        let mut best = fit(&def.ty, ty, &mut binds);
        for (a, b) in of.args.iter().zip(&tr.args) {
            best = best.min(fit(a, b, &mut binds));
        }
        let open = binds.iter().any(Option::is_none);
        let args: Vec<Ty> = binds.into_iter().map(|b| b.unwrap_or(Ty::Error)).collect();
        if best == Fit::No || open {
            return (best, args);
        }
        for p in &def.preds {
            let p = self.normalize_pred(&p.subst(&args));
            match self.solve_at(&p.ty, &p.tr, depth + 1) {
                Answer::Yes(_) => {}
                Answer::Maybe(_) => best = Fit::Maybe,
                Answer::No => return (Fit::No, args),
            }
        }
        (best, args)
    }

    /// Whether only types without references have this trait.
    pub fn owned_trait(&self, id: TraitId) -> bool {
        let mut seen = vec![id];
        let mut i = 0;
        while i < seen.len() {
            if self.traits[seen[i]].name == "Owned" && self.is_std(self.traits[seen[i]].module) {
                return true;
            }
            for p in &self.traits[seen[i]].supers {
                if matches!(&p.ty, Ty::Param(0, _)) && !seen.contains(&p.tr.id) {
                    seen.push(p.tr.id);
                }
            }
            i += 1;
        }
        false
    }

    /// Whether a type holds no references. `seen` has the types that are being looked at.
    fn is_owned(&self, ty: &Ty, seen: &mut Vec<Ty>) -> bool {
        match ty {
            Ty::Ref(..) | Ty::Iter(_) | Ty::Opaque(..) => false,
            Ty::Param(..) | Ty::Assoc(..) => {
                let own = self.own_bounds(ty);
                self.env.iter().chain(&own).any(|p| p.ty == *ty && self.owned_trait(p.tr.id))
            }
            Ty::Dyn(tr, _) => self.owned_trait(tr.id),
            Ty::Tuple(ts) => ts.iter().all(|t| self.is_owned(t, seen)),
            Ty::Array(t, _)
            | Ty::Slice(t)
            | Ty::Vec(t)
            | Ty::Box(t)
            | Ty::Range(t)
            | Ty::Ptr(_, t) => self.is_owned(t, seen),
            Ty::Closure(id, args) => self.closures[*id].captures.iter().all(|(how, t)| {
                !matches!(how, Bind::Ref(_)) && self.is_owned(&t.subst(args), seen)
            }),
            Ty::Adt(id, args) => {
                if seen.contains(ty) {
                    return true;
                }
                // A type that holds ever larger ones of itself would never end.
                if seen.len() > 64 {
                    return false;
                }
                seen.push(ty.clone());
                let mut fields = self.adts[*id].variants.iter().flat_map(|v| &v.fields);
                fields.all(|f| self.is_owned(&self.normalize(&f.ty.subst(args)), seen))
            }
            _ => true,
        }
    }

    fn built_in(&self, ty: &Ty, tr: &TraitRef) -> Fit {
        // The compiler in Ahom looks at what is in the type.
        if self.traits[tr.id].name == "Steady" && self.is_std(self.traits[tr.id].module) {
            return Fit::Yes;
        }
        if self.traits[tr.id].fns.is_empty() && self.owned_trait(tr.id) && {
            let t = &self.traits[tr.id];
            t.name == "Owned" && self.is_std(t.module)
        } {
            return match (self.is_owned(ty, &mut Vec::new()), ty.is_open()) {
                (true, false) => Fit::Yes,
                (true, true) => Fit::Maybe,
                (false, _) => Fit::No,
            };
        }
        if let Some(cap) = Cap::of(tr.id) {
            return match (self.has(ty, cap, false), ty.is_open()) {
                (true, false) => Fit::Yes,
                (true, true) => Fit::Maybe,
                (false, _) => Fit::No,
            };
        }
        if (FN..=FN_ONCE).contains(&tr.id) {
            let Some((params, _)) = self.callable(ty) else { return Fit::No };
            // Whether a closure can be called this way is known once its body is checked.
            return fit(&Ty::Tuple(params), &tr.args[0], &mut []);
        }
        if tr.id == ITERATOR {
            return if matches!(ty, Ty::Iter(_) | Ty::Range(_)) { Fit::Yes } else { Fit::No };
        }
        let shift = trait_op(tr.id).is_some_and(|o| matches!(o, BinOp::Shl | BinOp::Shr));
        if tr.id < Cap::ALL.len() + OPS.len() + 2 && builtin_op(ty, tr.id) {
            return match tr.args.first() {
                Some(Ty::Int(_)) if shift => Fit::Yes,
                Some(rhs) => fit(ty, rhs, &mut []),
                None => Fit::Yes,
            };
        }
        Fit::No
    }

    /// An associated type of `ty`. It stays open if only a bound is known.
    pub fn project(&self, ty: &Ty, tr: &TraitRef, name: &str) -> Ty {
        let own = self.own_bounds(ty);
        let given = self.env.iter().chain(&own).filter(|p| p.ty == *ty && p.tr == *tr);
        if let Some((_, t)) = given.flat_map(|p| &p.assoc).find(|(n, _)| n == name) {
            return t.clone();
        }
        match self.solve(ty, tr) {
            Answer::Yes(Source::Impl(i, args)) => match self.trait_impls[i].assoc.get(name) {
                Some(t) => self.normalize(&t.subst(&args)),
                None => Ty::Error,
            },
            // The only one is the `Output` of an operator or a function.
            Answer::Yes(Source::Builtin) if tr.id >= FN && tr.id <= FN_ONCE => {
                self.callable(ty).map_or(Ty::Error, |(_, ret)| self.normalize(&ret))
            }
            Answer::Yes(Source::Builtin) => match ty {
                Ty::Iter(t) | Ty::Range(t) if tr.id == ITERATOR => (**t).clone(),
                _ => ty.clone(),
            },
            _ => Ty::Assoc(Box::new(ty.clone()), tr.clone(), name.into()),
        }
    }

    /// Replaces associated types by what they stand for.
    pub fn normalize(&self, ty: &Ty) -> Ty {
        ty.map(&mut |t| match t {
            Ty::Assoc(on, tr, name) => {
                let args = tr.args.iter().map(|t| self.normalize(t)).collect();
                Some(self.project(&self.normalize(on), &TraitRef { id: tr.id, args }, name))
            }
            _ => None,
        })
    }

    pub fn normalize_pred(&self, p: &Pred) -> Pred {
        Pred {
            ty: self.normalize(&p.ty),
            tr: TraitRef {
                id: p.tr.id,
                args: p.tr.args.iter().map(|t| self.normalize(t)).collect(),
            },
            assoc: p.assoc.iter().map(|(n, t)| (n.clone(), self.normalize(t))).collect(),
        }
    }

    pub fn show_trait(&self, tr: &TraitRef) -> String {
        let name = &self.traits[tr.id].name;
        if let (true, [Ty::Tuple(ps)]) = ((FN..=FN_ONCE).contains(&tr.id), &tr.args[..]) {
            let ps: Vec<String> = ps.iter().map(|t| self.show(t)).collect();
            return format!("{name}({})", ps.join(", "));
        }
        match &tr.args[..] {
            [] => name.clone(),
            args => {
                let args: Vec<String> = args.iter().map(|t| self.show(t)).collect();
                format!("{name}<{}>", args.join(", "))
            }
        }
    }

    pub fn show_bound(&self, p: &Pred) -> String {
        let mut out = self.show_trait(&p.tr);
        if (FN..=FN_ONCE).contains(&p.tr.id) {
            match p.assoc.first() {
                Some((_, t)) if !t.is_unit() => out += &format!(" -> {}", self.show(t)),
                _ => {}
            }
            return out;
        }
        for (n, t) in &p.assoc {
            let more = format!("{n} = {}", self.show(t));
            match out.strip_suffix('>') {
                Some(rest) => out = format!("{rest}, {more}>"),
                None => out += &format!("<{more}>"),
            }
        }
        out
    }

    // Declarations

    /// Reads a list of bounds on `on`, as in `T: Eq + Iterator<Item = u8>`.
    pub fn bounds(&mut self, on: &Ty, bounds: &[Type], scope: &mut TyScope, out: &mut Vec<Pred>) {
        for b in bounds {
            if let Some(p) = self.bound(on, b, scope) {
                out.push(p);
            }
        }
    }

    pub fn bound(&mut self, on: &Ty, b: &Type, scope: &mut TyScope) -> Option<Pred> {
        let TypeKind::Path(p) = &b.kind else {
            match b.kind {
                TypeKind::Known(id) => {
                    let tr = TraitRef { id, args: Vec::new() };
                    return Some(Pred { ty: on.clone(), tr, assoc: Vec::new() });
                }
                TypeKind::FnTrait(ref name, ref params, ref ret) => {
                    let id = match name.name.as_str() {
                        "Fn" => FN,
                        "FnMut" => FN_MUT,
                        _ => FN_ONCE,
                    };
                    let params = params.iter().map(|t| self.ty(t, scope)).collect();
                    let ret = ret.as_ref().map_or(Ty::unit(), |t| self.ty(t, scope));
                    let tr = TraitRef { id, args: vec![Ty::Tuple(params)] };
                    let assoc = vec![("Output".to_string(), ret)];
                    return Some(Pred { ty: on.clone(), tr, assoc });
                }
                _ => self.error("E0101", b.span, "this is not a trait"),
            }
            return None;
        };
        let names: Vec<&Ident> = p.segments.iter().map(|s| &s.ident).collect();
        let id = match self.resolve(scope.module, p, Ns::Type) {
            Ok((Def::Trait(id), n)) if n == names.len() => id,
            Ok((Def::Error, _)) => return None,
            Ok((_, n)) if n < names.len() => {
                self.path_error(&PathError::Missing(n), &names);
                return None;
            }
            Ok(_) => {
                let message = format!("`{}` is not a trait", names[names.len() - 1].name);
                self.error("E0101", b.span, message);
                return None;
            }
            Err(e) => {
                self.path_error(&e, &names);
                return None;
            }
        };
        let mut args = Vec::new();
        let mut assoc = Vec::new();
        for a in &p.segments[names.len() - 1].args {
            match a {
                GenericArg::Type(_) | GenericArg::Value(_) => {
                    // The first one is `Self`.
                    let of = self.traits[id].generics.get(args.len() + 1).and_then(|g| g.of);
                    args.push(self.generic_arg(a, of, scope));
                }
                GenericArg::Assoc(name, t) => {
                    let known = self.assoc_names(id).any(|n| n == name.name);
                    if !known {
                        let message =
                            format!("`{}` has no type `{}`", self.traits[id].name, name.name);
                        self.error("E0207", name.span, message);
                        continue;
                    }
                    assoc.push((name.name.clone(), self.ty(t, scope)));
                }
            }
        }
        // Arguments that are left out take their defaults, as in `Add` for `Add<Self>`.
        let ast = self.traits[id].ast;
        let module = self.traits[id].module;
        let params = &ast.generics.params;
        let given = args.len();
        while args.len() < params.len() {
            let Some(GenericArg::Type(d)) = &params[args.len()].default else { break };
            let generics = self.traits[id].generics.clone();
            let this = Ty::Param(0, "Self".into());
            let mut inner = TyScope::new(module, &generics);
            inner.self_ty = Some(&this);
            let all: Vec<Ty> = std::iter::once(on.clone()).chain(args.iter().cloned()).collect();
            args.push(self.ty(d, &mut inner).subst(&all));
        }
        if args.len() != params.len() {
            let s = if params.len() == 1 { "" } else { "s" };
            let message = format!("expected {} type argument{s}, found {given}", params.len());
            self.error("E0204", b.span, message);
            return None;
        }
        Some(Pred { ty: on.clone(), tr: TraitRef { id, args }, assoc })
    }

    fn assoc_names(&self, id: TraitId) -> impl Iterator<Item = &'a str> + use<'a> {
        let ast = self.traits[id].ast;
        ast.members.iter().filter_map(|m| match &m.kind {
            ItemKind::TypeAlias(t) => Some(t.name.name.as_str()),
            _ => None,
        })
    }

    /// The bounds that generics state, after the ones that are in force around them.
    pub fn preds(&mut self, g: &Generics, first: usize, scope: &mut TyScope) {
        for (i, p) in g.params.iter().enumerate() {
            let on = Ty::Param(first + i, p.name.name.clone());
            for b in &p.bounds {
                if let Some(p) = self.bound(&on, b, scope) {
                    scope.preds.push(p);
                }
            }
        }
        for (t, bounds) in &g.wheres {
            let on = self.ty(t, scope);
            for b in bounds {
                if let Some(p) = self.bound(&on, b, scope) {
                    scope.preds.push(p);
                }
            }
        }
    }

    /// `base::name` as a type, such as `T::Item`.
    pub fn assoc_ty(&mut self, base: Ty, name: &Ident, scope: &TyScope) -> Ty {
        if scope.self_ty == Some(&base)
            && let Some(t) = scope.assoc.and_then(|a| a.get(&name.name))
        {
            return t.clone();
        }
        let env = self.elaborate(scope.preds.clone());
        for p in env.iter().filter(|p| p.ty == base) {
            if self.assoc_names(p.tr.id).any(|n| n == name.name) {
                return Ty::Assoc(Box::new(base), p.tr.clone(), name.name.clone());
            }
        }
        if base != Ty::Error {
            let message = format!("`{}` has no type `{}`", self.show(&base), name.name);
            let mut d = Diagnostic::error("E0207", name.span, message);
            if let Ty::Param(_, n) = &base {
                d = d.help(format!("a trait that has it must be a bound on `{n}`"));
            }
            self.diags.push(d);
        }
        Ty::Error
    }

    pub fn trait_supers(&mut self, id: TraitId) {
        let (ast, module) = (self.traits[id].ast, self.traits[id].module);
        let generics = self.traits[id].generics.clone();
        let this = Ty::Param(0, "Self".into());
        let mut scope = TyScope::new(module, &generics);
        scope.self_ty = Some(&this);
        let mut supers = Vec::new();
        self.bounds(&this, &ast.supers, &mut scope, &mut supers);
        // Each `impl` makes sure of these too, so whoever has the trait can rely on them.
        self.preds(&ast.generics, 1, &mut scope);
        supers.append(&mut scope.preds);
        self.traits[id].supers = supers;
    }

    pub fn trait_header(&mut self, id: TraitId) {
        let (ast, module) = (self.traits[id].ast, self.traits[id].module);
        let generics = self.traits[id].generics.clone();
        let this = Ty::Param(0, "Self".into());
        let args = generics[1..].iter().enumerate();
        let tr = TraitRef { id, args: args.map(|(i, g)| g.param(i + 1)).collect() };
        let own = Pred { ty: this.clone(), tr: tr.clone(), assoc: Vec::new() };
        let mut scope = TyScope::new(module, &generics);
        scope.self_ty = Some(&this);
        scope.preds.push(own.clone());
        for m in &ast.members {
            self.attrs(m);
            let name = match &m.kind {
                ItemKind::Fn(f) => &f.name,
                ItemKind::Const(c) => &c.name,
                ItemKind::TypeAlias(t) => {
                    if self.traits[id].assoc.iter().any(|(n, _)| *n == t.name.name) {
                        self.twice(&t.name);
                    }
                    if let Some(default) = &t.ty {
                        let ty = self.ty(default, &mut scope);
                        self.sized(&ty, default.span);
                    }
                    let on = Ty::Assoc(Box::new(this.clone()), tr.clone(), t.name.name.clone());
                    let mut bounds = Vec::new();
                    self.bounds(&on, &t.bounds, &mut scope, &mut bounds);
                    self.traits[id].assoc.push((t.name.name.clone(), bounds));
                    continue;
                }
                _ => {
                    self.error("E0002", m.span, "a trait holds functions, constants and types");
                    continue;
                }
            };
            if self.traits[id].fns.contains_key(&name.name)
                || self.traits[id].consts.contains_key(&name.name)
            {
                self.twice(name);
            }
            // Whoever can name the trait can use what is in it.
            match &m.kind {
                ItemKind::Fn(f) => {
                    let preds = vec![own.clone()];
                    let f_id = self.add_fn(module, f, Vis::Public, &generics, Some(this.clone()));
                    self.fns[f_id].outer_preds = preds;
                    self.fns[f_id].in_trait = Some(id);
                    self.traits[id].fns.insert(name.name.clone(), f_id);
                }
                ItemKind::Const(c) => {
                    let c_id = self.add_const(module, c, Vis::Public, Some(this.clone()));
                    let def = &mut self.consts[c_id];
                    def.generics = generics.clone();
                    def.preds = vec![own.clone()];
                    def.in_trait = Some(id);
                    self.traits[id].consts.insert(name.name.clone(), c_id);
                }
                _ => {}
            }
        }
    }

    fn twice(&mut self, name: &Ident) {
        self.error("E0102", name.span, format!("`{}` is defined twice", name.name));
    }

    /// Whether one of the bounds of an `impl` leaves out the types that it would share with another
    /// one. `known` says what the parameters stand for there, as `meeting` found it.
    fn left_out(&self, def: &ImplDef, side: usize, known: &HashMap<usize, Ty>) -> bool {
        def.preds.iter().any(|p| {
            let ty = crate::defs::met(&p.ty, side, known);
            let args = p.tr.args.iter().map(|t| crate::defs::met(t, side, known)).collect();
            !matches!(ty, Ty::Infer(_))
                && !ty.any(|t| matches!(t, Ty::Assoc(..)))
                && self.solve(&ty, &TraitRef { id: p.tr.id, args }) == Answer::No
        })
    }

    /// Checks an `impl` of a trait once every header is known.
    pub fn check_impl(&mut self, at: usize) {
        let def = &self.trait_impls[at];
        let (tr, ty, span) = (def.of_trait.clone().unwrap(), def.ty.clone(), def.span);
        let (preds, generics) = (def.preds.clone(), def.generics);
        let name = self.show_trait(&tr);
        for other in &self.trait_impls[..at] {
            let o = other.of_trait.as_ref().unwrap();
            if o.id != tr.id {
                continue;
            }
            let all = [(&other.ty, &ty)].into_iter().chain(o.args.iter().zip(&tr.args));
            if let Some(known) = crate::defs::meeting(&all.collect::<Vec<_>>())
                && !self.left_out(other, 0, &known)
                && !self.left_out(def, 1, &known)
            {
                let message = format!("`{name}` is implemented twice for `{}`", self.show(&ty));
                let d = Diagnostic::error("E0102", span, message).see(other.span, "also here");
                self.diags.push(d);
                break;
            }
        }
        if let Some(cap) = Cap::of(tr.id) {
            let known = match &ty {
                Ty::Adt(id, _) => self.adts[*id].caps.contains(&cap),
                Ty::Param(..) => false,
                _ => self.has(&ty, cap, true),
            };
            if known {
                let message = format!("`{}` already has `{name}`", self.show(&ty));
                self.error("E0102", span, message);
            }
        }
        let outer = self.enter(&preds);
        let full: Vec<Ty> = std::iter::once(ty.clone()).chain(tr.args.clone()).collect();
        let supers = self.traits[tr.id].supers.clone();
        let bounds = self.traits[tr.id].assoc.iter().flat_map(|a| a.1.clone()).collect::<Vec<_>>();
        for p in supers.iter().chain(&bounds) {
            let p = self.normalize_pred(&p.subst(&full));
            if self.solve(&p.ty, &p.tr) == Answer::No {
                let message =
                    format!("`{name}` needs `{}: {}`", self.show(&p.ty), self.show_trait(&p.tr));
                self.error("E0205", span, message);
            }
        }
        // Everything without a default must be there.
        let ast = self.traits[tr.id].ast;
        let mut missing = Vec::new();
        for m in &ast.members {
            let def = &self.trait_impls[at];
            match &m.kind {
                ItemKind::Fn(f) if f.body.is_none() && !def.fns.contains_key(&f.name.name) => {
                    missing.push(format!("`fn {}`", f.name.name));
                }
                ItemKind::Const(c)
                    if c.value.is_none() && !def.consts.contains_key(&c.name.name) =>
                {
                    missing.push(format!("`const {}`", c.name.name));
                }
                ItemKind::TypeAlias(t) if !def.assoc.contains_key(&t.name.name) => {
                    missing.push(format!("`type {}`", t.name.name));
                }
                _ => {}
            }
        }
        if tr.id == DROP {
            self.check_drop(at, span);
        }
        if !missing.is_empty() {
            let message = format!("this `impl` of `{name}` is missing {}", missing.join(", "));
            self.error("E0208", span, message);
        }
        let mut fns: Vec<(String, FnId)> =
            self.trait_impls[at].fns.iter().map(|(n, f)| (n.clone(), *f)).collect();
        fns.sort_by_key(|f| f.1);
        for (fn_name, id) in fns {
            let ast = self.fns[id].ast;
            for c in &ast.clauses {
                if let ClauseKind::Requires(_) = c.kind {
                    let message = "an `impl` cannot require more than its trait does";
                    let d = Diagnostic::error("E0208", c.span, message)
                        .help(format!("put this `requires` on `{fn_name}` in the trait"));
                    self.diags.push(d);
                }
            }
            if let Some(&wanted) = self.traits[tr.id].fns.get(&fn_name) {
                let (own, asked) = (&self.fns[id].refined, &self.fns[wanted].refined);
                if own.iter().any(|r| r.0.is_some() && !asked.contains(r)) {
                    let message = "an `impl` cannot take a refined type where its trait does not";
                    self.error("E0208", self.fns[id].span, message);
                }
                self.same_signature(id, wanted, generics, &full);
            } else {
                let span = self.fns[id].span;
                self.error("E0208", span, format!("`{name}` has no function `{fn_name}`"));
            }
        }
        let consts: Vec<(String, ConstId)> =
            self.trait_impls[at].consts.iter().map(|(n, c)| (n.clone(), *c)).collect();
        for (const_name, id) in consts {
            let span = self.consts[id].ast.name.span;
            let Some(&wanted) = self.traits[tr.id].consts.get(&const_name) else {
                self.error("E0208", span, format!("`{name}` has no constant `{const_name}`"));
                continue;
            };
            let wanted = self.normalize(&self.consts[wanted].ty.subst(&full));
            let found = self.normalize(&self.consts[id].ty);
            if fit(&wanted, &found, &mut []) == Fit::No {
                let message = format!("the trait has `{}` here", self.show(&wanted));
                self.error("E0208", span, message);
            }
        }
        self.env = outer;
    }

    /// A destructor belongs to every value of a struct or enum.
    fn check_drop(&mut self, at: usize, span: Span) {
        let def = &self.trait_impls[at];
        let message = match &def.ty {
            Ty::Adt(id, _) if self.adts[*id].module == crate::defs::PRELUDE => {
                "only the types of this program can get a destructor"
            }
            Ty::Adt(id, _) if self.adts[*id].linear => {
                "a linear value has to be used up, so it never ends by itself"
            }
            Ty::Adt(_, args) => {
                let apart = args.iter().enumerate();
                let general = apart
                    .clone()
                    .all(|(i, t)| matches!(t, Ty::Param(..)) && !args[..i].contains(t));
                if !general || !def.preds.is_empty() {
                    "a destructor must fit every type that the parameters can stand for"
                } else if self.has(&def.ty, Cap::Copy, true) {
                    "a type that is `Copy` cannot have a destructor"
                } else {
                    return;
                }
            }
            Ty::Error => return,
            _ => "only structs and enums can have destructors",
        };
        self.error("E0208", span, message);
    }

    /// Whether an `impl` says what happens when such a struct or enum ends.
    pub fn has_destructor(&self, id: AdtId) -> bool {
        self.trait_impls.iter().any(|i| {
            i.of_trait.as_ref().is_some_and(|t| t.id == DROP)
                && matches!(&i.ty, Ty::Adt(a, _) if *a == id)
        })
    }

    /// Whether code of the program may run when a value ends, which can still use what the value
    /// refers to.
    pub fn ends_with_code(&self, ty: &Ty, seen: &mut Vec<AdtId>) -> bool {
        match ty {
            Ty::Dyn(..) | Ty::Opaque(..) => true,
            Ty::Tuple(ts) => ts.iter().any(|t| self.ends_with_code(t, seen)),
            Ty::Array(t, _) | Ty::Vec(t) | Ty::Box(t) | Ty::Iter(t) => self.ends_with_code(t, seen),
            Ty::Closure(id, args) => self.closures[*id]
                .captures
                .iter()
                .any(|(how, t)| *how == Bind::Move && self.ends_with_code(&t.subst(args), seen)),
            Ty::Adt(id, args) => {
                if self.has_destructor(*id) || args.iter().any(|t| self.ends_with_code(t, seen)) {
                    return true;
                }
                if seen.contains(id) {
                    return false;
                }
                seen.push(*id);
                let fields = self.adts[*id].variants.iter().flat_map(|v| &v.fields);
                fields.into_iter().any(|f| self.ends_with_code(&f.ty, seen))
            }
            _ => false,
        }
    }

    fn same_signature(&mut self, id: FnId, wanted: FnId, outer: usize, full: &[Ty]) {
        let (f, w): (&FnDef, &FnDef) = (&self.fns[id], &self.fns[wanted]);
        let span = f.span;
        let own = f.generics.len() - outer;
        if own != w.generics.len() - full.len() {
            self.error("E0208", span, "the trait has a different number of type parameters here");
            return;
        }
        if f.self_kind != w.self_kind || f.ast.params.len() != w.ast.params.len() {
            let message = "the trait has other parameters here";
            let d = Diagnostic::error("E0208", span, message).see(w.span, "declared here");
            self.diags.push(d);
            return;
        }
        if f.ast.is_unsafe && !w.ast.is_unsafe {
            let message = "the trait promises that this function is safe to call";
            let d = Diagnostic::error("E0208", span, message).see(w.span, "declared here");
            self.diags.push(d);
            return;
        }
        let mut args = full.to_vec();
        args.extend((0..own).map(|i| f.generics[outer + i].param(outer + i)));
        // Whoever calls it has to be ready for everything that the trait lists.
        let row: Vec<Ty> = w.fails.iter().map(|t| self.normalize(&t.subst(&args))).collect();
        let found: Vec<Ty> = f.fails.iter().map(|t| self.normalize(t)).collect();
        if let Some(t) = found.iter().find(|t| !row.contains(t)) {
            let message =
                format!("the trait does not say that this can fail with `{}`", self.show(t));
            let d = Diagnostic::error("E0502", span, message).see(w.span, "declared here");
            self.diags.push(d);
            return;
        }
        if !row.is_empty() {
            let good = crate::fail::parts(&f.ret).map_or(f.ret.clone(), |p| p.0);
            (self.fns[id].ret, self.fns[id].fails) = (crate::fail::tried(good, &row), row);
        }
        let (f, w) = (&self.fns[id], &self.fns[wanted]);
        if let Some(n) = f.needs.iter().find(|n| !w.needs.contains(n)) {
            let service = &self.services[*n].name;
            let message = format!("the trait's function does not need `{service}`");
            self.diags.push(Diagnostic::error("E0501", span, message));
            return;
        }
        // Callers through the trait give every service that it lists.
        let (needs, own) = (w.needs.clone(), f.ast.params.len());
        let given: Vec<Ty> = w.params[w.ast.params.len()..].to_vec();
        self.fns[id].needs = needs;
        self.fns[id].params.truncate(own);
        self.fns[id].params.extend(given);
        let (f, w): (&FnDef, &FnDef) = (&self.fns[id], &self.fns[wanted]);
        let tys = f.params.iter().chain([&f.ret]).zip(w.params.iter().chain([&w.ret]));
        let mut diags = Vec::new();
        for (i, (found, wanted)) in tys.enumerate() {
            let found = self.normalize(found);
            let wanted = self.normalize(&wanted.subst(&args));
            if fit(&wanted, &found, &mut []) == Fit::No {
                let at = match f.ast.params.get(i) {
                    Some(p) => p.span,
                    None => f.ast.ret.as_ref().map_or(span, |t| t.span),
                };
                let message = format!(
                    "the trait has `{}` here, not `{}`",
                    self.show(&wanted),
                    self.show(&found)
                );
                diags.push(Diagnostic::error("E0208", at, message));
            }
        }
        // Whoever calls through the trait only knows the bounds that it states.
        let given: Vec<Pred> = w.preds.iter().map(|p| p.subst(&args)).collect();
        let asked = f.preds.clone();
        let mut all = self.env.clone();
        all.extend(given);
        let before = self.enter(&all);
        for p in asked {
            let p = self.normalize_pred(&p);
            if self.solve(&p.ty, &p.tr) == Answer::No {
                let bound = format!("{}: {}", self.show(&p.ty), self.show_trait(&p.tr));
                let message = format!("the trait does not ask for `{bound}` here");
                diags.push(Diagnostic::error("E0208", span, message));
            }
        }
        self.env = before;
        self.diags.extend(diags);
    }
}

/// Why a trait cannot be used as `dyn`, if that is so. Functions that have code do not count: those
/// that cannot be in the table work for types with a size.
fn not_dyn(ck: &Checker, id: TraitId) -> Option<String> {
    let mut names: Vec<(&String, &FnId)> = ck.traits[id].fns.iter().collect();
    names.sort_by_key(|f| f.1);
    let mut needed = names.into_iter().filter(|f| ck.fns[*f.1].ast.body.is_none());
    needed.find_map(|(name, f)| not_in_table(ck, name, *f))
}

/// Why a function cannot be called through a table, if that is so.
fn not_in_table(ck: &Checker, name: &str, f: FnId) -> Option<String> {
    // The header may not be read yet, so this goes by what is written.
    let ast = ck.fns[f].ast;
    let by_ref =
        matches!(ast.params.first(), Some(p) if matches!(p.kind, ParamKind::SelfRef { .. }));
    if !by_ref {
        return Some(format!("`{name}` does not take `&self` or `&mut self`"));
    }
    if !ast.generics.params.is_empty() {
        return Some(format!("`{name}` has type parameters"));
    }
    let this = |t: &Type| matches!(&t.kind, TypeKind::Path(p) if p.segments.len() == 1 && p.segments[0].ident.name == "Self");
    let typed = ast.params.iter().filter_map(|p| match &p.kind {
        ParamKind::Typed(_, t) => Some(t),
        _ => None,
    });
    for t in typed.chain(&ast.ret) {
        let inner = if let TypeKind::Ref(_, t) = &t.kind { t } else { t };
        if this(inner) {
            return Some(format!("`{name}` mentions `Self`"));
        }
    }
    None
}

impl<'a> Checker<'a> {
    pub fn dyn_ty(&mut self, bounds: &[Type], span: Span, scope: &mut TyScope) -> Ty {
        let [one] = bounds else {
            self.error("E0002", span, "`dyn` takes one trait; combine several in a new trait");
            return Ty::Error;
        };
        // The type itself is not known, so no bound can depend on it.
        let Some(p) = self.bound(&Ty::Error, one, scope) else { return Ty::Error };
        self.dyn_checks.push((p.tr.id, p.assoc.iter().map(|a| a.0.clone()).collect(), span));
        Ty::Dyn(p.tr, p.assoc)
    }

    /// Checks the uses of `dyn` once every trait is known.
    pub fn check_dyns(&mut self) {
        for (id, given, span) in std::mem::take(&mut self.dyn_checks) {
            let name = self.traits[id].name.clone();
            let all = self.elaborate(vec![Pred {
                ty: Ty::Error,
                tr: TraitRef { id, args: vec![Ty::Error; self.traits[id].generics.len() - 1] },
                assoc: Vec::new(),
            }]);
            if let Some(why) = all.iter().find_map(|p| not_dyn(self, p.tr.id)) {
                let message = format!("`{name}` cannot be used as `dyn {name}`, because {why}");
                self.error("E0205", span, message);
            } else if let Some((n, _)) =
                self.traits[id].assoc.iter().find(|(n, _)| !given.contains(n))
            {
                let message = format!("`dyn {name}` has to say what `{n}` is");
                let help = format!("write `dyn {name}<{n} = ..>`");
                self.diags.push(Diagnostic::error("E0205", span, message).help(help));
            }
        }
    }

    /// The functions in the table of a `dyn Trait`, in order.
    pub fn table(&self, tr: &TraitRef) -> Vec<(TraitRef, FnId)> {
        let this = Ty::Dyn(tr.clone(), Vec::new());
        let mut out = Vec::new();
        for p in self.own_bounds(&this) {
            let all = self.traits[p.tr.id].fns.iter();
            let in_table = all.filter(|f| not_in_table(self, f.0, *f.1).is_none());
            let mut fns: Vec<FnId> = in_table.map(|f| *f.1).collect();
            fns.sort();
            out.extend(fns.into_iter().map(|f| (p.tr.clone(), f)));
        }
        out
    }
}

/// Whether an operator works on `ty` without an `impl`.
fn builtin_op(ty: &Ty, id: TraitId) -> bool {
    use crate::ty::{NEG, NOT};
    match (ty, trait_op(id)) {
        (Ty::Int(_), Some(_)) => true,
        (Ty::Int(t), None) => id == NOT || id == NEG && t.signed(),
        (Ty::Float(_), Some(op)) => {
            matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem)
        }
        (Ty::Float(_), None) => id == NEG,
        (Ty::Bool, Some(op)) => matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor),
        (Ty::Bool, None) => id == NOT,
        _ => false,
    }
}

/// Where a trait or an `impl` starts, for messages.
pub fn header_span(i: &ImplItem) -> Span {
    match &i.of_trait {
        Some(t) => t.span.to(i.ty.span),
        None => i.ty.span,
    }
}
