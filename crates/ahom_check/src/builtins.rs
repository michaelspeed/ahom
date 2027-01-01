//! Types of the operations that are built into the compiler. Most of these move into `std`, written
//! in Ahom, once traits exist.

use crate::body::{Body, KindOf, Later, mk};
use crate::defs::Def;
use crate::tir::{Builtin, Expr, ExprKind, FnKind};
use crate::ty::{Cap, ITERATOR, IntTy, Ty};
use ahom_syntax::Span;
use ahom_syntax::ast::{self, BinOp, Ident};

pub fn associated(ty: &Ty, name: &str) -> Option<Builtin> {
    Some(match (ty, name) {
        (Ty::Int(t), "MAX") => Builtin::IntMax(*t),
        (Ty::Int(t), "MIN") => Builtin::IntMin(*t),
        (Ty::String, "new") => Builtin::StringNew,
        (Ty::Vec(_), "new") => Builtin::VecNew,
        (Ty::Vec(_), "from") => Builtin::VecFrom,
        (Ty::Box(_), "new") => Builtin::BoxNew,
        _ => return None,
    })
}

pub const OPTION: usize = 0;
pub const RESULT: usize = 1;
pub const TRIED: usize = 2;

fn option(t: Ty) -> Ty {
    Ty::Adt(OPTION, vec![t])
}

impl<'a> Body<'_, 'a> {
    pub fn builtin_call(
        &mut self,
        b: Builtin,
        ty: &Ty,
        args: &'a [ast::Expr],
        wanted: Option<&Ty>,
        span: Span,
    ) -> Expr {
        if b == Builtin::Assert && args.len() == 1 {
            let c = self.condition(&args[0], Some(&Ty::Bool));
            return mk(ExprKind::Assert(Box::new(c)), Ty::unit(), span);
        }
        if let (Builtin::ForAll | Builtin::Exists, [items, holds]) = (b, args) {
            let mut items = self.expr(items, None);
            items = self.walked(items);
            let item = self.iterated(&items);
            if self.by_next(&items.ty) && item != Ty::Error {
                let collect = self.ck.traits[ITERATOR].fns["collect"];
                let (ty, at) = (items.ty.clone(), items.span);
                let call = ExprKind::Call(collect, vec![ty], vec![items]);
                items = mk(call, Ty::Vec(Box::new(item.clone())), at);
            }
            let wanted = Ty::Fn(vec![item], Box::new(Ty::Bool));
            let f = self.expr(holds, Some(&wanted));
            if let Ty::Closure(id, _) = self.at(&f.ty) {
                self.kinds.push((id, KindOf::Trait(FnKind::Fn), holds.span));
                self.sync_closures();
                let (ps, r) = self.ck.callable(&f.ty).unwrap();
                let found = Ty::Fn(ps, Box::new(r));
                if !self.unify(&wanted, &found) {
                    self.mismatch(holds.span, &wanted, &found);
                }
                return mk(ExprKind::Builtin(b, vec![items, f]), Ty::Bool, span);
            }
            let f = self.coerce(f, &wanted);
            return mk(ExprKind::Builtin(b, vec![items, f]), Ty::Bool, span);
        }
        let (params, ret) = match (b, ty) {
            // Only reached with the wrong number of arguments.
            (Builtin::ForAll | Builtin::Exists, _) => (vec![Ty::Error, Ty::Error], Ty::Bool),
            (Builtin::Print | Builtin::Eprint, _) => (vec![Ty::str_ref()], Ty::unit()),
            (Builtin::HostFloat, _) => (vec![Ty::str_ref()], option(Ty::Float(64))),
            (Builtin::HostText, _) => {
                (vec![Ty::Slice(Box::new(Ty::Int(IntTy::U8))).shared()], option(Ty::String))
            }
            (Builtin::HostHash, _) => {
                let word = Ty::Int(IntTy::U64);
                (vec![word.clone(), Ty::str_ref()], word)
            }
            (Builtin::HostBack, _) => {
                let t = self.any(span);
                let range = Ty::Range(Box::new(t.clone()));
                (vec![Ty::Ref(true, Box::new(range))], option(t))
            }
            (Builtin::HostSeed, _) => (vec![], Ty::Int(IntTy::U64)),
            (Builtin::HostEnds, _) => {
                let t = self.any(span);
                let has = vec![t.clone(), t.clone(), Ty::Bool, Ty::Bool, Ty::Bool];
                (vec![Ty::Range(Box::new(t))], Ty::Tuple(has))
            }
            (Builtin::HostNumber, _) => (vec![self.any(span)], Ty::Bool),
            (Builtin::HostEnd, _) => (vec![self.any(span)], Ty::unit()),
            (Builtin::HostSize, _) => (vec![self.any(span)], Ty::Int(IntTy::Usize)),
            (Builtin::HostNative, _) => (vec![], Ty::Bool),
            (Builtin::HostBits, _) => (vec![self.any(span)], self.any(span)),
            (Builtin::Panic, _) => (vec![Ty::str_ref()], Ty::Never),
            (Builtin::Assert, _) => (vec![Ty::Bool], Ty::unit()),
            (Builtin::Replace, _) => {
                let t = wanted.cloned().unwrap_or_else(|| self.any(span));
                (vec![Ty::Ref(true, Box::new(t.clone())), t.clone()], t)
            }
            (Builtin::StringNew | Builtin::VecNew, _) => (vec![], ty.clone()),
            (Builtin::SizeOf, _) => {
                self.arguments(args, &[], span);
                let of = mk(ExprKind::Error, ty.clone(), span);
                return mk(ExprKind::Builtin(b, vec![of]), Ty::Int(IntTy::Usize), span);
            }
            (Builtin::VecFrom, Ty::Vec(t)) => {
                // The length is whatever the array has.
                let n = match args {
                    [ast::Expr { kind: ast::ExprKind::Array(es), .. }] => es.len() as u64,
                    [one] => {
                        let e = self.expr(one, None);
                        let Ty::Array(u, _) = self.at(&e.ty) else {
                            let message = format!("expected an array, found {}", self.quote(&e.ty));
                            if self.at(&e.ty) != Ty::Error {
                                self.error("E0201", one.span, message);
                            }
                            return self.err(span);
                        };
                        if !self.unify(t, &u) {
                            self.mismatch(one.span, t, &u);
                        }
                        return mk(ExprKind::Builtin(b, vec![e]), ty.clone(), span);
                    }
                    _ => 0,
                };
                (vec![Ty::array((**t).clone(), n)], ty.clone())
            }
            (Builtin::BoxNew, Ty::Box(t)) => {
                // `Box<dyn Fn(i32)>` tells a closure what its parameters are.
                if let (
                    Some(Ty::Box(d)),
                    [one @ ast::Expr { kind: ast::ExprKind::Closure { .. }, .. }],
                ) = (wanted.map(|w| self.full(w)), args)
                    && let Ty::Dyn(..) = *d
                {
                    let e = self.expr(one, Some(&d));
                    let e = self.coerce(e, t);
                    return mk(ExprKind::Builtin(b, vec![e]), ty.clone(), span);
                }
                (vec![(**t).clone()], ty.clone())
            }
            (Builtin::IntMax(_) | Builtin::IntMin(_), _) => {
                self.error("E0201", span, "this is a constant, not a function");
                return self.err(span);
            }
            _ => unreachable!("not called by path"),
        };
        let out = self.arguments(args, &params, span);
        mk(ExprKind::Builtin(b, out), ret, span)
    }

    /// `None` if the type of `place` has no such method.
    pub fn builtin_method(
        &mut self,
        place: &Expr,
        name: &Ident,
        args: &'a [ast::Expr],
        span: Span,
    ) -> Option<Expr> {
        use Builtin as B;
        let ty = place.ty.clone();
        let n = name.name.as_str();
        let usize = Ty::Int(IntTy::Usize);
        // How the method takes `self`.
        enum By {
            Value,
            Ref,
            Mut,
        }
        use By::*;
        let text = matches!(ty, Ty::Str | Ty::String);
        let items = match &ty {
            Ty::Vec(t) | Ty::Array(t, _) | Ty::Slice(t) => Some((**t).clone()),
            _ => None,
        };
        let one = |t: &Ty| vec![t.clone().shared()];
        let (b, by, params, ret, cap) = match (&ty, n) {
            (Ty::Ref(..) | Ty::Infer(_) | Ty::Error | Ty::Never, _) => return None,
            (Ty::Box(_), n) if n != "clone" => return None,
            (Ty::Str | Ty::Slice(_), "clone") => return None,
            (_, "clone") => (B::Clone, Ref, vec![], ty.clone(), Some((ty.clone(), Cap::Clone))),
            (Ty::Str, "to_string") => (B::ToString, Ref, vec![], Ty::String, None),
            (Ty::Int(_), "wrapping_add" | "wrapping_sub" | "wrapping_mul") => {
                (B::Wrapping(op(n)), Value, vec![ty.clone()], ty.clone(), None)
            }
            (
                Ty::Int(_),
                "checked_add" | "checked_sub" | "checked_mul" | "checked_div" | "checked_rem",
            ) => (B::Checked(op(n)), Value, vec![ty.clone()], option(ty.clone()), None),
            (Ty::Int(_), "pow") => (B::Pow, Value, vec![Ty::Int(IntTy::U32)], ty.clone(), None),
            (Ty::Int(t), "abs") if t.signed() => (B::Abs, Value, vec![], ty.clone(), None),
            (Ty::Float(_), "abs") => (B::Abs, Value, vec![], ty.clone(), None),
            (Ty::Int(_) | Ty::Float(_), "min") => {
                (B::Min, Value, vec![ty.clone()], ty.clone(), None)
            }
            (Ty::Int(_) | Ty::Float(_), "max") => {
                (B::Max, Value, vec![ty.clone()], ty.clone(), None)
            }
            (Ty::Float(_), "sqrt") => (B::Sqrt, Value, vec![], ty.clone(), None),
            (Ty::Float(_), "floor") => (B::Floor, Value, vec![], ty.clone(), None),
            (Ty::Float(_), "ceil") => (B::Ceil, Value, vec![], ty.clone(), None),
            (Ty::Float(_), "round") => (B::Round, Value, vec![], ty.clone(), None),
            (Ty::Float(_), "is_nan") => (B::IsNan, Value, vec![], Ty::Bool, None),
            (Ty::Char, "is_alphabetic") => (B::IsAlphabetic, Value, vec![], Ty::Bool, None),
            (Ty::Char, "is_numeric") => (B::IsNumeric, Value, vec![], Ty::Bool, None),
            (Ty::Char, "is_whitespace") => (B::IsWhitespace, Value, vec![], Ty::Bool, None),
            (Ty::String, "push") => (B::Push, Mut, vec![Ty::Char], Ty::unit(), None),
            (Ty::String, "push_str") => (B::PushStr, Mut, vec![Ty::str_ref()], Ty::unit(), None),
            (Ty::String | Ty::Vec(_), "clear") => (B::Clear, Mut, vec![], Ty::unit(), None),
            (Ty::String, "as_str") => (B::AsStr, Ref, vec![], Ty::str_ref(), None),
            (_, "len") if text || items.is_some() => (B::Len, Ref, vec![], usize, None),
            (_, "is_empty") if text || items.is_some() => (B::IsEmpty, Ref, vec![], Ty::Bool, None),
            (_, "chars") if text => (B::Chars, Ref, vec![], Ty::Iter(Box::new(Ty::Char)), None),
            (_, "bytes") if text => {
                (B::Bytes, Ref, vec![], Ty::Iter(Box::new(Ty::Int(IntTy::U8))), None)
            }
            (_, "lines") if text => {
                (B::Lines, Ref, vec![], Ty::Iter(Box::new(Ty::str_ref())), None)
            }
            (_, "split_whitespace") if text => {
                (B::Words, Ref, vec![], Ty::Iter(Box::new(Ty::str_ref())), None)
            }
            (_, "contains") if text => (B::Contains, Ref, vec![Ty::str_ref()], Ty::Bool, None),
            (_, "starts_with") if text => (B::StartsWith, Ref, vec![Ty::str_ref()], Ty::Bool, None),
            (_, "ends_with") if text => (B::EndsWith, Ref, vec![Ty::str_ref()], Ty::Bool, None),
            (_, "trim") if text => (B::Trim, Ref, vec![], Ty::str_ref(), None),
            (_, "find") if text => (B::Find, Ref, vec![Ty::str_ref()], option(usize), None),
            (Ty::Vec(t), "push") => (B::VecPush, Mut, vec![(**t).clone()], Ty::unit(), None),
            (Ty::Vec(t), "pop") => (B::Pop, Mut, vec![], option((**t).clone()), None),
            (Ty::Vec(t), "insert") => {
                (B::Insert, Mut, vec![usize, (**t).clone()], Ty::unit(), None)
            }
            (Ty::Vec(t), "remove") => (B::Remove, Mut, vec![usize], (**t).clone(), None),
            (Ty::Ptr(..), "is_null") => (B::IsNull, Value, vec![], Ty::Bool, None),
            (Ty::Ptr(..), "add") => (B::PtrAdd, Value, vec![usize], ty.clone(), None),
            (Ty::Ptr(..), "offset") => {
                (B::PtrAdd, Value, vec![Ty::Int(IntTy::Isize)], ty.clone(), None)
            }
            (Ty::Ptr(_, t), "read") => (B::PtrRead, Value, vec![], (**t).clone(), None),
            (Ty::Ptr(true, t), "write") => {
                (B::PtrWrite, Value, vec![(**t).clone()], Ty::unit(), None)
            }
            (_, "as_ptr") if text => {
                let to = Ty::Ptr(false, Box::new(Ty::Int(IntTy::U8)));
                (B::AsPtr, Ref, vec![], to, None)
            }
            (Ty::Vec(_), "truncate") => (B::Truncate, Mut, vec![usize], Ty::unit(), None),
            (Ty::Vec(_), "reserve") => (B::Reserve, Mut, vec![usize], Ty::unit(), None),
            (Ty::Vec(t), "into_iter") => (B::IntoItems, Value, vec![], Ty::Iter(t.clone()), None),
            (Ty::Range(t), "rev") if args.is_empty() => {
                let Some(Def::Adt(down)) = self.ck.std_def("list", "Down") else { unreachable!() };
                let fields = vec![(0, place.clone())];
                let made = ExprKind::Adt { adt: down, variant: 0, fields, base: None };
                return Some(mk(made, Ty::Adt(down, vec![(**t).clone()]), span));
            }
            (Ty::Iter(_), "len") => (B::Len, Ref, vec![], usize, None),
            (Ty::Iter(_), "rev") => (B::Rev, Value, vec![], ty.clone(), None),
            _ => {
                let t = items?;
                match n {
                    "as_ptr" => (B::AsPtr, Ref, vec![], Ty::Ptr(false, Box::new(t)), None),
                    "as_mut_ptr" => (B::AsPtr, Mut, vec![], Ty::Ptr(true, Box::new(t)), None),
                    "iter" => (B::Items, Ref, vec![], Ty::Iter(Box::new(t.shared())), None),
                    "iter_mut" => {
                        let item = Ty::Ref(true, Box::new(t));
                        (B::ItemsMut, Mut, vec![], Ty::Iter(Box::new(item)), None)
                    }
                    "contains" => (B::Has, Ref, one(&t), Ty::Bool, Some((t, Cap::Eq))),
                    "first" => (B::First, Ref, vec![], option(t.shared()), None),
                    "last" => (B::Last, Ref, vec![], option(t.shared()), None),
                    "get" => (B::Get, Ref, vec![usize], option(t.shared()), None),
                    "swap" => (B::Swap, Mut, vec![usize.clone(), usize], Ty::unit(), None),
                    "sort" => (B::Sort, Mut, vec![], Ty::unit(), Some((t, Cap::Ord))),
                    "reverse" => (B::Reverse, Mut, vec![], Ty::unit(), None),
                    "to_vec" => {
                        let ret = Ty::Vec(Box::new(t.clone()));
                        (B::ToVec, Ref, vec![], ret, Some((t, Cap::Clone)))
                    }
                    _ => return None,
                }
            }
        };
        if let Some((t, cap)) = cap {
            self.later.push(Later::Has(t, cap, span, "method"));
        }
        if matches!(b, B::PtrAdd | B::PtrRead | B::PtrWrite) {
            self.dangerous(name.span, &format!("`{n}` on a raw pointer"));
        }
        let recv = match by {
            Value => place.clone(),
            Ref => self.borrow(place.clone(), false),
            Mut => self.borrow(place.clone(), true),
        };
        let mut out = vec![recv];
        out.extend(self.arguments(args, &params, span));
        Some(mk(ExprKind::Builtin(b, out), ret, span))
    }
}

fn op(name: &str) -> BinOp {
    match name.rsplit('_').next().unwrap() {
        "add" => BinOp::Add,
        "sub" => BinOp::Sub,
        "mul" => BinOp::Mul,
        "div" => BinOp::Div,
        _ => BinOp::Rem,
    }
}
