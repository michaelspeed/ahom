//! Makes one copy of every generic function, constant and type for each set of types it is used
//! with. What comes out has no type parameters, no associated types and no trait calls.

use crate::defs::Checker;
use crate::tir::*;
use crate::traits::{Answer, Source};
use crate::ty::{AdtId, Cap, DROP, ITERATOR, IntTy, TraitRef, Ty, trait_op};
use ahom_syntax::{Diagnostic, Span};
use std::collections::{HashMap, HashSet};

/// How deep types may nest. A function that calls itself with ever larger types passes any limit.
const DEEPEST: usize = 100;

/// Starts with `main` and whatever else a program needs. `go_on` does the work.
pub fn start(ck: &Checker, main: FnId) -> Work {
    debug_assert!(ck.env.is_empty());
    let w = Work {
        fn_ids: HashMap::new(),
        const_ids: HashMap::new(),
        adt_ids: HashMap::new(),
        todo: Vec::new(),
        fns: Vec::new(),
        consts: Vec::new(),
        adts: Vec::new(),
        closure_ids: HashMap::new(),
        closures: Vec::new(),
        table_ids: HashMap::new(),
        tables: Vec::new(),
        error: None,
        implements: HashMap::new(),
        native: false,
        beside: false,
        only_beside: HashSet::new(),
        waiting: Vec::new(),
        missing: Vec::new(),
        examples: Vec::new(),
        subjects: Vec::new(),
        proofs: Vec::new(),
        main: 0,
    };
    let mut m = Mono { ck, w };
    for (i, imp) in ck.trait_impls.iter().enumerate() {
        m.w.implements.extend(imp.fns.values().map(|f| (*f, i)));
    }
    m.w.main = m.function(main, Vec::new());
    for id in ck.exported() {
        m.function(id, Vec::new());
        m.w.native = true;
    }
    let mut examples = ck.examples.clone();
    m.w.native |= examples.iter().any(|x| x.orders);
    for x in &mut examples {
        x.clause.iter_mut().flat_map(|c| c.exprs()).chain(&mut x.body).for_each(|e| m.expr(e, &[]));
        x.params.iter_mut().for_each(|p| m.pat(p, &[]));
    }
    m.w.examples = examples;
    m.w.subjects = m.subjects();
    m.w.proofs = m.proofs();
    m.w
}

/// Goes on until everything is there, or only functions are left whose bodies were not checked
/// yet. Those are in `missing` then, and once they are checked, this can go on.
pub fn go_on(ck: &Checker, w: Work) -> Result<Work, Diagnostic> {
    debug_assert!(ck.env.is_empty());
    let mut m = Mono { ck, w };
    m.w.missing.clear();
    let mut waiting = std::mem::take(&mut m.w.waiting);
    m.w.todo.append(&mut waiting);
    while let Some(t) = m.w.todo.pop() {
        match t {
            Todo::Fn(at, id, args) => {
                m.w.beside = m.w.only_beside.contains(&at);
                let Some(mut f) = ck.fns[id].out.clone() else {
                    if !m.w.missing.contains(&id) {
                        m.w.missing.push(id);
                    }
                    m.w.waiting.push(Todo::Fn(at, id, args));
                    continue;
                };
                f.params.iter_mut().for_each(|p| m.pat(p, &args));
                m.body(&mut f.body, &args);
                f.olds.iter_mut().for_each(|o| m.expr(&mut o.1, &args));
                m.contracts(&mut f, id, &args);
                m.w.native |= f.foreign.is_some() && !m.w.beside;
                m.w.beside = false;
                f.std = ck.is_std(ck.fns[id].module);
                f.prelude = ck.fns[id].module == crate::defs::PRELUDE;
                f.marks = ck.marks(id);
                f.export = ck.export(id).cloned();
                m.w.fns[at] = Some(f);
            }
            Todo::Const(at, id, args) => {
                let mut c = ck.consts[id].out.clone().expect("checked");
                m.body(&mut c, &args);
                m.w.consts[at] = Some(c);
            }
            Todo::Invariant(at, id, args) => {
                let c = m.contract(ck.adts[id].invariant.as_ref().expect("checked"), &args);
                m.w.adts[at].as_mut().unwrap().invariant = Some(c);
            }
        }
        if let Some(e) = m.w.error {
            return Err(e);
        }
    }
    Ok(m.w)
}

/// The program, when nothing is missing any more.
pub fn finish(ck: &Checker, w: Work) -> Program {
    let mut m = Mono { ck, w };
    let mut proofs = std::mem::take(&mut m.w.proofs);
    m.used_proofs(&mut proofs);
    let w = m.w;
    Program {
        fns: w.fns.into_iter().map(Option::unwrap).collect(),
        consts: w.consts.into_iter().map(Option::unwrap).collect(),
        adts: w.adts.into_iter().map(Option::unwrap).collect(),
        // A type can mention a closure whose code nothing reaches.
        closures: w.closures.into_iter().map(|c| c.unwrap_or_else(no_code)).collect(),
        tables: w.tables,
        examples: w.examples,
        subjects: w.subjects,
        proofs,
        libraries: ck.libraries.clone(),
        native: w.native,
        main: w.main,
    }
}

enum Todo {
    Fn(usize, FnId, Vec<Ty>),
    Const(usize, ConstId, Vec<Ty>),
    Invariant(usize, AdtId, Vec<Ty>),
}

struct Mono<'c, 'a> {
    ck: &'c Checker<'a>,
    w: Work,
}

/// What there is of a program so far.
pub struct Work {
    fn_ids: HashMap<(FnId, Vec<Ty>), usize>,
    const_ids: HashMap<(ConstId, Vec<Ty>), usize>,
    adt_ids: HashMap<(AdtId, Vec<Ty>), usize>,
    todo: Vec<Todo>,
    fns: Vec<Option<Fn>>,
    consts: Vec<Option<Body>>,
    adts: Vec<Option<Adt>>,
    closure_ids: HashMap<(usize, Vec<Ty>), usize>,
    closures: Vec<Option<ClosureCode>>,
    table_ids: HashMap<(TraitRef, Ty), usize>,
    tables: Vec<Vec<FnId>>,
    error: Option<Diagnostic>,
    /// The `impl` of a trait that a function belongs to.
    implements: HashMap<FnId, usize>,
    native: bool,
    /// Inside of `if host_native() { .. }`, which the interpreter never runs.
    beside: bool,
    /// The functions that so far are only called from there.
    only_beside: HashSet<usize>,
    /// What needs a function that was not checked yet.
    waiting: Vec<Todo>,
    /// Those functions.
    pub missing: Vec<FnId>,
    examples: Vec<Example>,
    subjects: Vec<Subject>,
    proofs: Vec<Proof>,
    main: usize,
}

/// Whether this is `if host_native() { .. }`, or has more conditions behind that one.
fn for_native(e: &ExprKind) -> bool {
    let ExprKind::If(c, ..) = e else { return false };
    let first = match &c.kind {
        ExprKind::Binary(BinOp::And, a, _) => a,
        _ => c,
    };
    matches!(first.kind, ExprKind::Builtin(Builtin::HostNative, _))
}

/// Where a call of a trait's function ends up.
enum Callee {
    Fn(FnId, Vec<Ty>),
    /// An entry of the table of a `dyn Trait`.
    Dyn(usize),
    /// The compiler does it.
    Builtin,
}

impl Mono<'_, '_> {
    fn function(&mut self, id: FnId, args: Vec<Ty>) -> usize {
        let key = (id, args);
        if let Some(at) = self.w.fn_ids.get(&key) {
            let at = *at;
            if !self.w.beside && self.w.only_beside.remove(&at) {
                // It is called from other places too, so what it needs counts after all.
                self.w.todo.push(Todo::Fn(at, id, key.1));
            }
            return at;
        }
        if key.1.iter().any(|t| depth(t) > DEEPEST) {
            let message = "this function calls itself with ever larger types";
            self.w.error = Some(Diagnostic::error("E0206", self.ck.fns[id].span, message));
            return 0;
        }
        let at = self.w.fns.len();
        self.w.fns.push(None);
        if self.w.beside {
            self.w.only_beside.insert(at);
        }
        self.w.todo.push(Todo::Fn(at, id, key.1.clone()));
        self.w.fn_ids.insert(key, at);
        at
    }

    fn constant(&mut self, id: ConstId, args: Vec<Ty>) -> usize {
        let key = (id, args);
        if let Some(at) = self.w.const_ids.get(&key) {
            return *at;
        }
        let at = self.w.consts.len();
        self.w.consts.push(None);
        self.w.todo.push(Todo::Const(at, id, key.1.clone()));
        self.w.const_ids.insert(key, at);
        at
    }

    fn adt(&mut self, id: AdtId, args: Vec<Ty>) -> usize {
        let key = (id, args);
        if let Some(at) = self.w.adt_ids.get(&key) {
            return *at;
        }
        if key.1.iter().any(|t| depth(t) > DEEPEST) {
            let message = "this type contains ever larger types";
            self.w.error = Some(Diagnostic::error("E0206", Span::default(), message));
            return 0;
        }
        let at = self.w.adts.len();
        self.w.adts.push(None);
        self.w.adt_ids.insert(key.clone(), at);
        let (_, args) = key;
        let def = &self.ck.adts[id];
        let ty = Ty::Adt(id, args.clone());
        let variants = def
            .variants
            .iter()
            .map(|v| Variant {
                name: v.name.clone(),
                shape: v.shape,
                fields: v.fields.iter().map(|f| (f.name.clone(), self.ty(&f.ty, &args))).collect(),
            })
            .collect();
        let mut glue = [None; 6];
        for (_, cap) in Cap::ALL {
            let tr = cap.tr();
            if let Answer::Yes(Source::Impl(i, impl_args)) = self.ck.solve_impls(&ty, &tr)
                && let Some(&f) = self.ck.trait_impls[i].fns.values().next()
            {
                glue[cap as usize] = Some(self.function(f, impl_args));
            }
        }
        let mut destructor = None;
        if self.ck.has_destructor(id)
            && let Answer::Yes(Source::Impl(i, impl_args)) =
                self.ck.solve_impls(&ty, &TraitRef { id: DROP, args: Vec::new() })
            && let Some(&f) = self.ck.trait_impls[i].fns.values().next()
        {
            destructor = Some(self.function(f, impl_args));
            self.w.native = true;
        }
        let caps = Cap::ALL.iter().map(|c| c.1).filter(|c| self.ck.has(&ty, *c, false)).collect();
        if def.has_invariant() {
            self.w.todo.push(Todo::Invariant(at, id, args.clone()));
        }
        self.w.adts[at] = Some(Adt {
            name: def.name.clone(),
            is_enum: def.is_enum,
            generics: 0,
            caps,
            glue,
            destructor,
            variants,
            invariant: None,
            closed: self.ck.is_closed(id),
        });
        at
    }

    /// Whether a function of the program has a contract, or belongs to a trait where it has one.
    fn has_contract(&self, id: FnId) -> bool {
        let ck = self.ck;
        let f = &ck.fns[id];
        ck.is_own(f.module)
            && (f.contract.is_some()
                || self.w.implements.get(&id).is_some_and(|&i| {
                    let tr = ck.trait_impls[i].of_trait.as_ref().unwrap();
                    let wanted = ck.traits[tr.id].fns.get(&f.name);
                    wanted.is_some_and(|w| ck.fns[*w].contract.is_some())
                }))
    }

    /// Numbers, which stand in for type parameters, or `None` if these need something else.
    fn stand_in(&self, id: FnId) -> Option<Vec<Ty>> {
        let f = &self.ck.fns[id];
        let args = f.generics.iter().map(|g| match g.of {
            Some(_) => Ty::Num(3),
            None => Ty::Int(IntTy::I32),
        });
        let args: Vec<Ty> = args.collect();
        let fits = f.outer_preds.iter().chain(&f.preds).all(|p| {
            let p = p.subst(&args);
            p.assoc.is_empty() && matches!(self.ck.solve(&p.ty, &p.tr), Answer::Yes(_))
        });
        fits.then_some(args)
    }

    /// Whether `ahom_verify` has to look at a function.
    fn to_prove(&self, id: FnId) -> bool {
        let f = &self.ck.fns[id];
        self.ck.marks(id).verified && self.ck.is_own(f.module)
            || f.foreign.is_none()
                && match self.ck.prove {
                    crate::Prove::Marked => false,
                    crate::Prove::Contracts => self.has_contract(id),
                    crate::Prove::All => self.ck.is_own(f.module),
                }
    }

    /// The functions to prove, whether or not the program uses them.
    fn proofs(&mut self) -> Vec<Proof> {
        let mut out = Vec::new();
        for id in 0..self.ck.fns.len() {
            let f = &self.ck.fns[id];
            if !self.to_prove(id) || f.in_trait.is_some() && f.ast.body.is_none() {
                continue;
            }
            let args = self.stand_in(id);
            let marks = self.ck.marks(id);
            let mut proof = Proof {
                id: None,
                name: f.name.clone(),
                span: f.span,
                marks,
                names: self.param_names(id),
                args: String::new(),
            };
            if let Some(args) = args {
                proof.args = self.written(&args);
                proof.id = Some(self.function(id, args));
            }
            out.push(proof);
        }
        out
    }

    /// Adds what the program uses with other types.
    fn used_proofs(&mut self, out: &mut Vec<Proof>) {
        let mut used: Vec<(FnId, Vec<Ty>, usize)> =
            self.w.fn_ids.iter().map(|((f, args), at)| (*f, args.clone(), *at)).collect();
        used.sort_by_key(|u| u.2);
        for (id, args, at) in used {
            if args.is_empty() || !self.to_prove(id) || out.iter().any(|p| p.id == Some(at)) {
                continue;
            }
            let f = &self.ck.fns[id];
            out.retain(|p| p.id.is_some() || p.span != f.span);
            out.push(Proof {
                id: Some(at),
                name: f.name.clone(),
                span: f.span,
                marks: self.ck.marks(id),
                names: self.param_names(id),
                args: self.written(&args),
            });
        }
    }

    fn written(&self, args: &[Ty]) -> String {
        args.iter().map(|t| self.ck.show(t)).collect::<Vec<_>>().join(", ")
    }

    fn param_names(&self, id: FnId) -> Vec<String> {
        let ck = self.ck;
        let names = ck.fns[id].ast.params.iter().map(|p| match &p.kind {
            ahom_syntax::ast::ParamKind::Typed(p, _) => {
                let span = p.span;
                ck.map.file(span.file).text[span.lo as usize..span.hi as usize].to_string()
            }
            _ => "self".to_string(),
        });
        names.collect()
    }

    /// The functions that promise something and need nothing from outside.
    /// Whether a function belongs to a layer. Nobody can make up what a layer holds.
    fn of_layer(&self, id: FnId) -> bool {
        matches!(&self.ck.fns[id].self_ty, Some(Ty::Adt(own, _)) if self.ck.layers.iter().any(|l| l.adt == *own))
    }

    fn subjects(&mut self) -> Vec<Subject> {
        let ck = self.ck;
        let mut out = Vec::new();
        for (id, f) in ck.fns.iter().enumerate() {
            if !self.has_contract(id)
                || f.in_trait.is_some()
                || !f.needs.is_empty()
                || f.params.is_empty()
                || self.of_layer(id)
            {
                continue;
            }
            let Some(args) = self.stand_in(id) else { continue };
            let names = self.param_names(id);
            out.push(Subject { id: self.function(id, args), names });
        }
        out
    }

    fn contract(&mut self, c: &Contract, args: &[Ty]) -> Contract {
        let mut c = c.clone();
        c.params.iter_mut().for_each(|p| self.pat(p, args));
        c.exprs().into_iter().for_each(|e| self.expr(e, args));
        c
    }

    /// Finds everything that a call of the function has to check.
    fn contracts(&mut self, f: &mut Fn, id: FnId, args: &[Ty]) {
        let ck = self.ck;
        if let Some(&i) = self.w.implements.get(&id) {
            let imp = &ck.trait_impls[i];
            let tr = imp.of_trait.as_ref().unwrap();
            if let Some(&wanted) = ck.traits[tr.id].fns.get(&f.name)
                && let Some(c) = &ck.fns[wanted].contract
            {
                let tys = std::iter::once(&imp.ty).chain(&tr.args);
                let mut full: Vec<Ty> = tys.map(|t| self.concrete(t, args)).collect();
                full.extend_from_slice(&args[imp.generics..]);
                f.contracts.push(self.contract(c, &full));
            }
        }
        if let Some(c) = &ck.fns[id].contract {
            f.contracts.push(self.contract(c, args));
        }
        let Some(own) = &ck.fns[id].self_ty else { return };
        let own = self.concrete(own, args);
        if let Ty::Adt(adt, adt_args) = &own
            && ck.adts[*adt].has_invariant()
        {
            f.own = Some(self.adt(*adt, adt_args.clone()));
            for (i, t) in ck.fns[id].params.iter().enumerate() {
                if matches!(self.concrete(t, args), Ty::Ref(true, t) if *t == own) {
                    f.keeps.push(i);
                }
            }
        }
    }

    /// Still in terms of the checker's types, so that traits can be looked up.
    fn concrete(&self, ty: &Ty, args: &[Ty]) -> Ty {
        self.reveal(&self.ck.normalize(&self.reveal(&ty.subst(args))))
    }

    /// Replaces `impl Trait` by the type behind it.
    fn reveal(&self, ty: &Ty) -> Ty {
        ty.map(&mut |t| match t {
            Ty::Opaque(f, args) => {
                let hidden = self.ck.fns[*f].hidden.as_ref().expect("checked");
                Some(self.reveal(&self.ck.normalize(&hidden.subst(args))))
            }
            _ => None,
        })
    }

    fn ty(&mut self, ty: &Ty, args: &[Ty]) -> Ty {
        let ty = self.concrete(ty, args);
        self.lower(&ty)
    }

    fn lower(&mut self, ty: &Ty) -> Ty {
        ty.map(&mut |t| match t {
            Ty::Adt(id, args) => Some(Ty::Adt(self.adt(*id, args.clone()), Vec::new())),
            Ty::Closure(id, args) => {
                let next = self.w.closures.len();
                let at = *self.w.closure_ids.entry((*id, args.clone())).or_insert(next);
                if at == next {
                    self.w.closures.push(None);
                }
                Some(Ty::Closure(at, Vec::new()))
            }
            _ => None,
        })
    }

    fn callee(&mut self, id: FnId, args: Vec<Ty>) -> Callee {
        let f = &self.ck.fns[id];
        let Some(tr) = f.in_trait else { return Callee::Fn(id, args) };
        let n = self.ck.traits[tr].generics.len();
        let of = TraitRef { id: tr, args: args[1..n].to_vec() };
        if let Answer::Yes(Source::Impl(i, mut impl_args)) = self.ck.solve_impls(&args[0], &of)
            && let Some(&f) = self.ck.trait_impls[i].fns.get(&f.name)
        {
            impl_args.extend_from_slice(&args[n..]);
            return Callee::Fn(f, impl_args);
        }
        if let Ty::Dyn(on, _) = &args[0]
            && let Some(slot) =
                self.ck.table(on).iter().position(|(t, f)| *f == id && self.same(t, &of))
        {
            return Callee::Dyn(slot);
        }
        if f.ast.body.is_some() { Callee::Fn(id, args) } else { Callee::Builtin }
    }

    fn same(&self, a: &TraitRef, b: &TraitRef) -> bool {
        a.id == b.id
            && a.args
                .iter()
                .zip(&b.args)
                .all(|(a, b)| self.concrete(a, &[]) == self.concrete(b, &[]))
    }

    /// A trait's function for certain types, as something with an address.
    fn address(&mut self, id: FnId, args: Vec<Ty>) -> usize {
        match self.callee(id, args.clone()) {
            Callee::Fn(f, args) => self.function(f, args),
            Callee::Dyn(slot) => self.wrapper(id, &args, |_, es| ExprKind::CallDyn(slot, es)),
            Callee::Builtin => self.wrapper(id, &args, |m, es| m.operation(id, es)),
        }
    }

    /// Writes a function around something that is not one.
    fn wrapper(
        &mut self,
        id: FnId,
        args: &[Ty],
        body: impl FnOnce(&Self, Vec<Expr>) -> ExprKind,
    ) -> usize {
        let def = &self.ck.fns[id];
        let span = def.span;
        let mut params = Vec::new();
        let mut values = Vec::new();
        for (i, t) in def.params.iter().enumerate() {
            let ty = self.ty(t, args);
            params.push(Pat { kind: PatKind::Bind(i, Bind::Move, None), ty: ty.clone(), span });
            values.push(Expr { kind: ExprKind::Local(i), ty, span, moves: true });
        }
        let ty = self.ty(&def.ret, args);
        let expr = Expr { kind: body(self, values), ty: ty.clone(), span, moves: false };
        let locals = params.len();
        let body = Body { locals, ty, expr };
        self.w.fns.push(Some(Fn {
            name: def.name.clone(),
            params,
            body,
            olds: Vec::new(),
            contracts: Vec::new(),
            own: None,
            keeps: Vec::new(),
            foreign: None,
            export: None,
            std: false,
            prelude: false,
            marks: Marks::default(),
        }));
        self.w.fns.len() - 1
    }

    fn table(&mut self, tr: &TraitRef, ty: &Ty) -> usize {
        let key = (tr.clone(), ty.clone());
        if let Some(at) = self.w.table_ids.get(&key) {
            return *at;
        }
        let at = self.w.tables.len();
        self.w.tables.push(Vec::new());
        self.w.table_ids.insert(key, at);
        let mut fns = Vec::new();
        for (t, f) in self.ck.table(tr) {
            let args = t.args.iter().map(|t| self.concrete(t, &[]));
            let args = std::iter::once(ty.clone()).chain(args).collect();
            fns.push(self.address(f, args));
        }
        self.w.tables[at] = fns;
        at
    }

    fn const_of(&self, id: ConstId, args: Vec<Ty>) -> (ConstId, Vec<Ty>) {
        let c = &self.ck.consts[id];
        let Some(tr) = c.in_trait else { return (id, args) };
        let of = TraitRef { id: tr, args: args[1..].to_vec() };
        if let Answer::Yes(Source::Impl(i, impl_args)) = self.ck.solve_impls(&args[0], &of)
            && let Some(&c) = self.ck.trait_impls[i].consts.get(&c.ast.name.name)
        {
            return (c, impl_args);
        }
        (id, args)
    }

    fn body(&mut self, b: &mut Body, args: &[Ty]) {
        b.ty = self.ty(&b.ty, args);
        self.expr(&mut b.expr, args);
    }

    fn expr(&mut self, e: &mut Expr, args: &[Ty]) {
        if let ExprKind::ToDyn(inner, at) = &mut e.kind
            && let Ty::Ref(_, to) | Ty::Box(to) = self.concrete(&e.ty, args)
            && let Ty::Ref(_, from) | Ty::Box(from) = self.concrete(&inner.ty, args)
            && let Ty::Dyn(tr, _) = *to
        {
            *at = self.table(&tr, &from);
        }
        e.ty = self.ty(&e.ty, args);
        let native = match &e.kind {
            ExprKind::Cast(_) => matches!(e.ty, Ty::Ptr(..)),
            ExprKind::Builtin(b, _) => b.only_native(),
            _ => false,
        };
        self.w.native |= native && !self.w.beside;
        let mut call = None;
        match &mut e.kind {
            ExprKind::Call(id, targs, _) => {
                let targs = targs.iter().map(|t| self.concrete(t, args)).collect();
                call = Some(self.callee(*id, targs));
            }
            ExprKind::FnValue(id, targs) => {
                let targs = targs.iter().map(|t| self.concrete(t, args)).collect();
                e.kind = ExprKind::FnValue(self.address(*id, targs), Vec::new());
            }
            ExprKind::Closure { id, captures, code } => {
                let Ty::Closure(at, _) = e.ty else { unreachable!() };
                if let Some(c) = code {
                    let ret = self.ck.closure_ret(*id).unwrap_or(c.body.ty.clone());
                    c.ret = self.ty(&ret, args);
                }
                *id = at;
                captures.iter_mut().for_each(|c| c.ty = self.ty(&c.ty, args));
            }
            ExprKind::Param(i) => {
                let Ty::Num(v) = args[*i] else { unreachable!() };
                e.kind = ExprKind::Int(v);
            }
            ExprKind::Static(id) => *id = self.constant(*id, Vec::new()),
            ExprKind::Const(id, targs) => {
                let targs = targs.iter().map(|t| self.concrete(t, args)).collect();
                let (c, targs) = self.const_of(*id, targs);
                e.kind = ExprKind::Const(self.constant(c, targs), Vec::new());
            }
            ExprKind::Adt { adt, base, .. } => {
                let Ty::Adt(at, _) = e.ty else { unreachable!() };
                *adt = at;
                for f in base.iter_mut().flat_map(|b| &mut b.fields) {
                    f.1 = self.ty(&f.1, args);
                }
            }
            _ => {}
        }
        for p in e.pats() {
            self.pat(p, args);
        }
        let beside = self.w.beside;
        let native = for_native(&e.kind);
        for (i, c) in e.children().into_iter().enumerate() {
            self.w.beside = beside || native && i == 1;
            self.expr(c, args);
        }
        self.w.beside = beside;
        if let ExprKind::Builtin(Builtin::HostNumber, es) = &e.kind {
            let mut ty = &es[0].ty;
            while let Ty::Ref(_, t) = ty {
                ty = t;
            }
            e.kind = ExprKind::Bool(matches!(ty, Ty::Int(_) | Ty::Float(_)));
        }
        match call {
            Some(Callee::Fn(f, targs)) => {
                let at = self.function(f, targs);
                if let ExprKind::Call(id, targs, _) = &mut e.kind {
                    *id = at;
                    targs.clear();
                }
            }
            Some(Callee::Dyn(slot)) => {
                if let ExprKind::Call(_, _, es) = &mut e.kind {
                    e.kind = ExprKind::CallDyn(slot, std::mem::take(es));
                }
            }
            Some(Callee::Builtin) => {
                let ExprKind::Call(id, _, es) = std::mem::replace(&mut e.kind, ExprKind::Error)
                else {
                    unreachable!()
                };
                e.kind = self.operation(id, es);
            }
            None => {}
        }
        if let ExprKind::Closure { id, code, .. } = &mut e.kind {
            self.w.closures[*id] = code.take().map(|c| *c);
        }
    }

    /// What a trait's function does on a type that the compiler handles itself.
    fn operation(&self, id: FnId, mut es: Vec<Expr>) -> ExprKind {
        let tr = self.ck.fns[id].in_trait.unwrap();
        match Cap::of(tr) {
            Some(Cap::Clone) => return ExprKind::Builtin(Builtin::Clone, es),
            Some(Cap::Ord) => return ExprKind::Builtin(Builtin::Cmp, es),
            Some(Cap::Display) => return ExprKind::Builtin(Builtin::ToString, es),
            Some(Cap::Debug) => {
                return ExprKind::Text(vec![TextPart::Value { expr: es.remove(0), debug: true }]);
            }
            _ => {}
        }
        if tr == ITERATOR {
            return ExprKind::Builtin(Builtin::Next, es);
        }
        let first = Box::new(es.remove(0));
        if es.is_empty() {
            let op = if tr == crate::ty::NEG { UnOp::Neg } else { UnOp::Not };
            return ExprKind::Unary(op, first);
        }
        let op = trait_op(tr).unwrap_or(BinOp::Eq);
        ExprKind::Binary(op, first, Box::new(es.remove(0)))
    }

    fn pat(&mut self, p: &mut Pat, args: &[Ty]) {
        p.ty = self.ty(&p.ty, args);
        if let (PatKind::Variant(adt, ..), Ty::Adt(at, _)) = (&mut p.kind, &p.ty) {
            *adt = *at;
        }
        for c in p.children() {
            self.pat(c, args);
        }
    }
}

fn no_code() -> ClosureCode {
    let span = Span::default();
    let body = Expr { kind: ExprKind::Error, ty: Ty::Never, span, moves: false };
    let (params, ret) = (Vec::new(), Ty::Never);
    ClosureCode { params, ret, body, locals: 0..0, takes: false, kind: FnKind::Fn }
}

fn depth(ty: &Ty) -> usize {
    let mut most = 0;
    let mut top = true;
    ty.map(&mut |t| {
        if std::mem::take(&mut top) {
            return None;
        }
        most = most.max(depth(t));
        Some(Ty::Error)
    });
    most + 1
}
