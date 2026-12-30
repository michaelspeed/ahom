//! Makes one copy of every generic function, constant and type for each set of types it is used
//! with. What comes out has no type parameters, no associated types and no trait calls.

use crate::defs::Checker;
use crate::tir::*;
use crate::traits::{Answer, Source};
use crate::ty::{AdtId, Cap, TraitRef, Ty, trait_op};
use ahom_syntax::{Diagnostic, Span};
use std::collections::HashMap;

/// How deep types may nest. A function that calls itself with ever larger types passes any limit.
const DEEPEST: usize = 100;

pub fn build(ck: &Checker, main: FnId) -> Result<Program, Diagnostic> {
    debug_assert!(ck.env.is_empty());
    let mut m = Mono {
        ck,
        fn_ids: HashMap::new(),
        const_ids: HashMap::new(),
        adt_ids: HashMap::new(),
        todo: Vec::new(),
        fns: Vec::new(),
        consts: Vec::new(),
        adts: Vec::new(),
        error: None,
    };
    let main = m.function(main, Vec::new());
    while let Some(t) = m.todo.pop() {
        match t {
            Todo::Fn(at, id, args) => {
                let mut f = ck.fns[id].out.clone().expect("checked");
                f.params.iter_mut().for_each(|p| m.pat(p, &args));
                m.expr(&mut f.body.expr, &args);
                m.fns[at] = Some(f);
            }
            Todo::Const(at, id, args) => {
                let mut c = ck.consts[id].out.clone().expect("checked");
                m.expr(&mut c.expr, &args);
                m.consts[at] = Some(c);
            }
        }
        if let Some(e) = m.error {
            return Err(e);
        }
    }
    Ok(Program {
        fns: m.fns.into_iter().map(Option::unwrap).collect(),
        consts: m.consts.into_iter().map(Option::unwrap).collect(),
        adts: m.adts.into_iter().map(Option::unwrap).collect(),
        main,
    })
}

enum Todo {
    Fn(usize, FnId, Vec<Ty>),
    Const(usize, ConstId, Vec<Ty>),
}

struct Mono<'c, 'a> {
    ck: &'c Checker<'a>,
    fn_ids: HashMap<(FnId, Vec<Ty>), usize>,
    const_ids: HashMap<(ConstId, Vec<Ty>), usize>,
    adt_ids: HashMap<(AdtId, Vec<Ty>), usize>,
    todo: Vec<Todo>,
    fns: Vec<Option<Fn>>,
    consts: Vec<Option<Body>>,
    adts: Vec<Option<Adt>>,
    error: Option<Diagnostic>,
}

/// Where a call of a trait's function ends up.
enum Callee {
    Fn(FnId, Vec<Ty>),
    /// The compiler does it.
    Builtin,
}

impl Mono<'_, '_> {
    fn function(&mut self, id: FnId, args: Vec<Ty>) -> usize {
        let key = (id, args);
        if let Some(at) = self.fn_ids.get(&key) {
            return *at;
        }
        if key.1.iter().any(|t| depth(t) > DEEPEST) {
            let message = "this function calls itself with ever larger types";
            self.error = Some(Diagnostic::error("E0206", self.ck.fns[id].span, message));
            return 0;
        }
        let at = self.fns.len();
        self.fns.push(None);
        self.todo.push(Todo::Fn(at, id, key.1.clone()));
        self.fn_ids.insert(key, at);
        at
    }

    fn constant(&mut self, id: ConstId, args: Vec<Ty>) -> usize {
        let key = (id, args);
        if let Some(at) = self.const_ids.get(&key) {
            return *at;
        }
        let at = self.consts.len();
        self.consts.push(None);
        self.todo.push(Todo::Const(at, id, key.1.clone()));
        self.const_ids.insert(key, at);
        at
    }

    fn adt(&mut self, id: AdtId, args: Vec<Ty>) -> usize {
        let key = (id, args);
        if let Some(at) = self.adt_ids.get(&key) {
            return *at;
        }
        if key.1.iter().any(|t| depth(t) > DEEPEST) {
            let message = "this type contains ever larger types";
            self.error = Some(Diagnostic::error("E0206", Span::default(), message));
            return 0;
        }
        let at = self.adts.len();
        self.adts.push(None);
        self.adt_ids.insert(key.clone(), at);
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
        let caps = Cap::ALL.iter().map(|c| c.1).filter(|c| self.ck.has(&ty, *c, false)).collect();
        self.adts[at] = Some(Adt {
            name: def.name.clone(),
            is_enum: def.is_enum,
            generics: 0,
            caps,
            glue,
            variants,
        });
        at
    }

    /// Still in terms of the checker's types, so that traits can be looked up.
    fn concrete(&self, ty: &Ty, args: &[Ty]) -> Ty {
        self.ck.normalize(&ty.subst(args))
    }

    fn ty(&mut self, ty: &Ty, args: &[Ty]) -> Ty {
        let ty = self.concrete(ty, args);
        self.lower(&ty)
    }

    fn lower(&mut self, ty: &Ty) -> Ty {
        ty.map(&mut |t| match t {
            Ty::Adt(id, args) => Some(Ty::Adt(self.adt(*id, args.clone()), Vec::new())),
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
        if f.ast.body.is_some() { Callee::Fn(id, args) } else { Callee::Builtin }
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

    fn expr(&mut self, e: &mut Expr, args: &[Ty]) {
        e.ty = self.ty(&e.ty, args);
        let mut call = None;
        match &mut e.kind {
            ExprKind::Call(id, targs, _) => {
                let targs = targs.iter().map(|t| self.concrete(t, args)).collect();
                call = Some(self.callee(*id, targs));
            }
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
        for c in e.children() {
            self.expr(c, args);
        }
        match call {
            Some(Callee::Fn(f, targs)) => {
                let at = self.function(f, targs);
                if let ExprKind::Call(id, targs, _) = &mut e.kind {
                    *id = at;
                    targs.clear();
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
