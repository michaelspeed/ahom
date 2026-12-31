use crate::body::{Body, VarKind};
use crate::defs::{Def, Ns};
use crate::tir::{Bind, Lit, LocalId, Pat, PatKind, Shape};
use crate::ty::{IntTy, Ty};
use ahom_syntax::ast::{self, LitKind};
use ahom_syntax::{Diagnostic, Span};

type Names = Vec<(String, LocalId)>;

impl<'a> Body<'_, 'a> {
    pub fn pattern(&mut self, p: &'a ast::Pat, ty: &Ty, names: &mut Names) -> Pat {
        self.pat(p, ty, Bind::Move, names)
    }

    fn pat(&mut self, p: &'a ast::Pat, ty: &Ty, mode: Bind, names: &mut Names) -> Pat {
        let span = p.span;
        let ty = self.at(ty);
        let plain = match &p.kind {
            ast::PatKind::Paren(p) => return self.pat(p, &ty, mode, names),
            ast::PatKind::Wild | ast::PatKind::Ref(..) | ast::PatKind::Or(_) => true,
            ast::PatKind::Bind { name, .. } => !self.is_constructor(&name.name),
            ast::PatKind::Lit(l) => matches!(l.lit.kind, LitKind::Str(_)) && is_str_ref(self, &ty),
            _ => false,
        };
        let plain = plain || is_str_ref(self, &ty) && self.names_constant(p);
        // Other patterns look through references, and then bind references to the parts.
        if let (false, Ty::Ref(m, inner)) = (plain, &ty) {
            let mode =
                if *m && mode != Bind::Ref(false) { Bind::Ref(true) } else { Bind::Ref(false) };
            let inner = self.pat(p, inner, mode, names);
            return Pat { kind: PatKind::Deref(Box::new(inner)), ty, span };
        }
        let wild = Pat { kind: PatKind::Wild, ty: ty.clone(), span };
        let kind = match &p.kind {
            ast::PatKind::Wild => PatKind::Wild,
            ast::PatKind::Paren(_) => unreachable!(),
            ast::PatKind::Rest => {
                self.error("E0002", span, "`..` stands for skipped items inside `[..]` or `(..)`");
                PatKind::Wild
            }
            ast::PatKind::Bind { mutable, name, sub } => {
                if self.is_constructor(&name.name) {
                    if *mutable || sub.is_some() {
                        let message = format!("`{}` is not a new name", name.name);
                        self.error("E0102", name.span, message);
                        return wild;
                    }
                    let segment = ast::Segment { ident: name.clone(), args: Vec::new() };
                    let path = ast::Path { global: false, segments: vec![segment], span };
                    return self.path_pat(&path, &ty, span);
                }
                if names.iter().any(|(n, _)| *n == name.name) {
                    let message = format!("`{}` is bound twice in one pattern", name.name);
                    self.error("E0102", name.span, message);
                }
                let local_ty = match mode {
                    Bind::Ref(m) => Ty::Ref(m, Box::new(ty.clone())),
                    _ => ty.clone(),
                };
                let id = self.local(&name.name, local_ty, *mutable, name.span);
                names.push((name.name.clone(), id));
                let sub = sub.as_ref().map(|s| Box::new(self.pat(s, &ty, mode, names)));
                PatKind::Bind(id, mode, sub)
            }
            ast::PatKind::Lit(l) => match self.pat_lit(l, &ty) {
                Some(l) => PatKind::Lit(l),
                None => PatKind::Wild,
            },
            ast::PatKind::Range { lo, hi, inclusive } => {
                match (self.pat_lit(lo, &ty), self.pat_lit(hi, &ty)) {
                    (Some(a), Some(b)) => {
                        let empty = match (&a, &b) {
                            (Lit::Int(a), Lit::Int(b)) => a > b || a == b && !inclusive,
                            (Lit::Char(a), Lit::Char(b)) => a > b || a == b && !inclusive,
                            (Lit::Float(_), _) => false,
                            _ => {
                                self.error("E0201", span, "ranges work on numbers and characters");
                                return wild;
                            }
                        };
                        if empty {
                            self.error("E0203", span, "this range is empty");
                        }
                        PatKind::Range(a, b, *inclusive)
                    }
                    _ => PatKind::Wild,
                }
            }
            ast::PatKind::Ref(m, inner) => {
                let t = match &ty {
                    Ty::Ref(n, t) if m == n => (**t).clone(),
                    Ty::Infer(_) => {
                        let t = self.any(span);
                        self.unify(&ty, &Ty::Ref(*m, Box::new(t.clone())));
                        t
                    }
                    Ty::Error => Ty::Error,
                    _ => {
                        let message = format!(
                            "this pattern is a reference, but the value is {}",
                            self.quote(&ty)
                        );
                        self.error("E0201", span, message);
                        Ty::Error
                    }
                };
                PatKind::Deref(Box::new(self.pat(inner, &t, Bind::Move, names)))
            }
            ast::PatKind::Tuple(ps) => {
                let tys = match &ty {
                    Ty::Tuple(ts) => ts.clone(),
                    Ty::Infer(_) if !ps.iter().any(is_rest) => {
                        let ts: Vec<Ty> = ps.iter().map(|p| self.any(p.span)).collect();
                        self.unify(&ty, &Ty::Tuple(ts.clone()));
                        ts
                    }
                    _ => {
                        if ty != Ty::Error {
                            let message = format!("expected {}, found a tuple", self.quote(&ty));
                            self.error("E0201", span, message);
                        }
                        ps.iter().map(|_| Ty::Error).collect()
                    }
                };
                PatKind::Tuple(self.parts(ps, &tys, mode, names, span))
            }
            ast::PatKind::Slice(ps) => {
                let (item, len) = match &ty {
                    Ty::Array(t, n) => ((**t).clone(), n.len().map(|n| n as usize)),
                    Ty::Slice(t) => ((**t).clone(), None),
                    _ => {
                        if ty != Ty::Error {
                            let message = format!("expected {}, found a list", self.quote(&ty));
                            let mut d = Diagnostic::error("E0201", span, message);
                            if let Ty::Vec(_) = ty {
                                d = d.help("match on a slice of it, as in `match &v[..] { .. }`");
                            }
                            self.ck.diags.push(d);
                        }
                        (Ty::Error, None)
                    }
                };
                let rests: Vec<usize> =
                    (0..ps.len()).filter(|&i| rest_of(&ps[i]).is_some()).collect();
                if rests.len() > 1 {
                    self.error("E0204", ps[rests[1]].span, "only one `..` can stand in a list");
                    return wild;
                }
                let fixed = ps.len() - rests.len();
                if let Some(n) = len
                    && (fixed > n || rests.is_empty() && fixed != n)
                {
                    let message = format!("this list has {fixed} items, but the array has {n}");
                    self.error("E0204", span, message);
                    return wild;
                }
                let split = rests.first().copied().unwrap_or(ps.len());
                let front = ps[..split].iter().map(|p| self.pat(p, &item, mode, names)).collect();
                let back = rests.first().map(|&r| {
                    let middle = match rest_of(&ps[r]) {
                        Some(Some(name)) => {
                            let part = Ty::Slice(Box::new(item.clone()));
                            let Bind::Ref(m) = mode else {
                                self.error(
                                    "E0201",
                                    ps[r].span,
                                    "the rest can only be borrowed; match on a reference",
                                );
                                return (None, Vec::new());
                            };
                            let local_ty = Ty::Ref(m, Box::new(part.clone()));
                            let id = self.local(&name.name, local_ty, false, name.span);
                            names.push((name.name.clone(), id));
                            let kind = PatKind::Bind(id, mode, None);
                            Some(Box::new(Pat { kind, ty: part, span: ps[r].span }))
                        }
                        _ => None,
                    };
                    let back =
                        ps[r + 1..].iter().map(|p| self.pat(p, &item, mode, names)).collect();
                    (middle, back)
                });
                PatKind::Slice(front, back)
            }
            ast::PatKind::Path(path) => return self.path_pat(path, &ty, span),
            ast::PatKind::TupleStruct(path, ps) => {
                let Some((adt, v, args)) = self.constructor(path) else {
                    ps.iter().for_each(|p| {
                        self.pat(p, &Ty::Error, mode, names);
                    });
                    return wild;
                };
                let whole = Ty::Adt(adt, args.clone());
                if !self.unify(&ty, &whole) {
                    self.mismatch(span, &ty, &whole);
                }
                let variant = &self.ck.adts[adt].variants[v];
                if variant.shape != Shape::Tuple {
                    let message = format!("`{}` has no values in parentheses", variant.name);
                    self.error("E0204", span, message);
                    return wild;
                }
                let tys: Vec<Ty> = variant.fields.iter().map(|f| f.ty.clone()).collect();
                let hidden: Vec<_> = variant.fields.iter().map(|f| f.visible).collect();
                for (p, visible) in ps.iter().zip(hidden) {
                    if !self.derived && !self.ck.can_see(visible, self.module) && !is_rest(p) {
                        self.error("E0103", p.span, "this field is private");
                    }
                }
                let tys: Vec<Ty> = tys.iter().map(|t| self.inst(t, &args, span)).collect();
                PatKind::Variant(adt, v, self.parts(ps, &tys, mode, names, span))
            }
            ast::PatKind::Struct { path, fields, rest } => {
                let Some((adt, v, args)) = self.constructor(path) else {
                    for (name, p) in fields {
                        match p {
                            Some(p) => {
                                self.pat(p, &Ty::Error, mode, names);
                            }
                            None => {
                                let id = self.local(&name.name, Ty::Error, false, name.span);
                                names.push((name.name.clone(), id));
                            }
                        }
                    }
                    return wild;
                };
                let whole = Ty::Adt(adt, args.clone());
                if !self.unify(&ty, &whole) {
                    self.mismatch(span, &ty, &whole);
                }
                let defs = &self.ck.adts[adt].variants[v].fields;
                let tys: Vec<Ty> = defs.iter().map(|f| f.ty.clone()).collect();
                let mut out: Vec<Pat> = tys
                    .iter()
                    .map(|t| Pat { kind: PatKind::Wild, ty: self.inst(t, &args, span), span })
                    .collect();
                let mut given = vec![false; out.len()];
                for (name, p) in fields {
                    let Some((i, fty)) = self.field_of(adt, v, &args, name) else { continue };
                    if std::mem::replace(&mut given[i], true) {
                        self.error("E0204", name.span, format!("`{}` is given twice", name.name));
                    }
                    out[i] = match p {
                        Some(p) => self.pat(p, &fty, mode, names),
                        None => {
                            let local_ty = match mode {
                                Bind::Ref(m) => Ty::Ref(m, Box::new(fty.clone())),
                                _ => fty.clone(),
                            };
                            if names.iter().any(|(n, _)| *n == name.name) {
                                let message =
                                    format!("`{}` is bound twice in one pattern", name.name);
                                self.error("E0102", name.span, message);
                            }
                            let id = self.local(&name.name, local_ty, false, name.span);
                            names.push((name.name.clone(), id));
                            Pat { kind: PatKind::Bind(id, mode, None), ty: fty, span: name.span }
                        }
                    };
                }
                if !rest && let Some(i) = given.iter().position(|g| !g) {
                    let field = &self.ck.adts[adt].variants[v].fields[i].name;
                    let message = format!("this pattern leaves out `{field}`");
                    let d = Diagnostic::error("E0204", span, message)
                        .help("end it with `..` to skip the other fields");
                    self.ck.diags.push(d);
                }
                PatKind::Variant(adt, v, out)
            }
            ast::PatKind::Or(ps) => {
                let mut out = Vec::new();
                let mut first: Names = Vec::new();
                for (i, p) in ps.iter().enumerate() {
                    let mut own: Names = Vec::new();
                    let mut pat = self.pat(p, &ty, mode, &mut own);
                    if i == 0 {
                        first = own;
                    } else {
                        self.same_names(&first, &own, p.span);
                        rename(&mut pat, &|id| {
                            let name = own.iter().find(|(_, i)| *i == id).map(|(n, _)| n);
                            let found = first.iter().find(|(n, _)| Some(n) == name);
                            found.map_or(id, |(_, i)| *i)
                        });
                    }
                    out.push(pat);
                }
                names.extend(first);
                PatKind::Or(out)
            }
        };
        Pat { kind, ty, span }
    }

    fn same_names(&mut self, first: &Names, own: &Names, span: Span) {
        for (a, b) in [(first, own), (own, first)] {
            if let Some((n, _)) = a.iter().find(|(n, _)| b.iter().all(|(m, _)| m != n)) {
                let message = format!("`{n}` is not bound by every alternative");
                self.error("E0304", span, message);
                return;
            }
        }
        for (n, id) in own {
            let other = first.iter().find(|(m, _)| m == n).unwrap().1;
            let (a, b) = (self.locals[other].ty.clone(), self.locals[*id].ty.clone());
            if !self.unify(&a, &b) {
                self.mismatch(self.locals[*id].span, &a, &b);
            }
        }
    }

    /// Matches the parts of a tuple or variant, where `..` can skip some.
    fn parts(
        &mut self,
        ps: &'a [ast::Pat],
        tys: &[Ty],
        mode: Bind,
        names: &mut Names,
        span: Span,
    ) -> Vec<Pat> {
        let rest = ps.iter().position(is_rest);
        let given = ps.len() - rest.is_some() as usize;
        if given > tys.len() || rest.is_none() && given != tys.len() {
            let message =
                format!("this pattern has {given} parts, but the value has {}", tys.len());
            self.error("E0204", span, message);
        }
        let back = rest.map_or(0, |r| ps.len() - r - 1);
        let mut out = Vec::new();
        for (i, t) in tys.iter().enumerate() {
            let p = match rest {
                Some(r) if i >= r && i + back >= tys.len() => ps.get(i + ps.len() - tys.len()),
                Some(r) if i >= r => None,
                _ => ps.get(i),
            };
            out.push(match p {
                Some(p) => self.pat(p, t, mode, names),
                None => Pat { kind: PatKind::Wild, ty: t.clone(), span },
            });
        }
        out
    }

    /// Whether a lone name in a pattern refers to a variant or a constant.
    pub fn is_constructor(&self, name: &str) -> bool {
        let ident = ast::Ident { name: name.into(), span: Span::default() };
        let segments = vec![ast::Segment { ident, args: Vec::new() }];
        let path = ast::Path { global: false, segments, span: Span::default() };
        match self.ck.resolve(self.module, &path, Ns::Value) {
            Ok((Def::Variant(..) | Def::Const(_), _)) => return true,
            Ok(_) => return false,
            Err(_) => {}
        }
        // A struct without fields is its own only value.
        matches!(self.ck.resolve(self.module, &path, Ns::Type), Ok((Def::Adt(id), _))
            if !self.ck.adts[id].is_enum && self.ck.adts[id].variants[0].shape == Shape::Unit)
    }

    fn names_constant(&self, p: &ast::Pat) -> bool {
        let found = match &p.kind {
            ast::PatKind::Path(path) => self.ck.resolve(self.module, path, Ns::Value),
            ast::PatKind::Bind { name, .. } => {
                let segments = vec![ast::Segment { ident: name.clone(), args: Vec::new() }];
                let path = ast::Path { global: false, segments, span: p.span };
                self.ck.resolve(self.module, &path, Ns::Value)
            }
            _ => return false,
        };
        matches!(found, Ok((Def::Const(_), _)))
    }

    fn path_pat(&mut self, path: &ast::Path, ty: &Ty, span: Span) -> Pat {
        let wild = Pat { kind: PatKind::Wild, ty: ty.clone(), span };
        if let Ok((Def::Const(id), _)) = self.ck.resolve(self.module, path, Ns::Value) {
            let of = self.ck.consts[id].ty.clone();
            if !self.unify(ty, &of) {
                self.mismatch(span, ty, &of);
                return wild;
            }
            return match self.ck.const_lit(id) {
                Some(l) => Pat { kind: PatKind::Lit(l), ty: ty.clone(), span },
                None => {
                    let message = "only constants with a plain number, text, `char` or `bool` \
                                   can be matched";
                    self.error("E0411", span, message);
                    wild
                }
            };
        }
        let Some((adt, v, args)) = self.constructor(path) else { return wild };
        let whole = Ty::Adt(adt, args);
        if !self.unify(ty, &whole) {
            self.mismatch(span, ty, &whole);
        }
        let variant = &self.ck.adts[adt].variants[v];
        if variant.shape != Shape::Unit {
            let (open, close) =
                if variant.shape == Shape::Tuple { ("(", ")") } else { (" { ", " }") };
            let message = format!("`{0}` has values; write `{0}{open}..{close}`", variant.name);
            self.error("E0204", span, message);
            return wild;
        }
        Pat { kind: PatKind::Variant(adt, v, Vec::new()), ty: ty.clone(), span }
    }

    fn pat_lit(&mut self, l: &ast::PatLit, ty: &Ty) -> Option<Lit> {
        let span = l.lit.span;
        let (lit, lit_ty) = match &l.lit.kind {
            LitKind::Int(v, suffix) => {
                let t = match suffix {
                    Some(s) => Ty::Int(IntTy::from_name(s).unwrap()),
                    None => self.var(VarKind::Int, span),
                };
                let v = *v as i128;
                (Lit::Int(if l.negative { v.wrapping_neg() } else { v }), t)
            }
            LitKind::Float(text, suffix) => {
                let t = match suffix.as_deref() {
                    Some("f32") => Ty::Float(32),
                    Some(_) => Ty::Float(64),
                    None => self.var(VarKind::Float, span),
                };
                let v: f64 = text.parse().unwrap_or(0.0);
                (Lit::Float(if l.negative { -v } else { v }), t)
            }
            LitKind::Bool(b) => (Lit::Bool(*b), Ty::Bool),
            LitKind::Char(c) => (Lit::Char(*c), Ty::Char),
            LitKind::Str(s) => (Lit::Str(s.clone()), Ty::str_ref()),
        };
        if l.negative && !matches!(lit, Lit::Int(_) | Lit::Float(_)) {
            self.error("E0201", span, "only numbers can be negative");
        }
        if !self.unify(ty, &lit_ty) {
            self.mismatch(span, ty, &lit_ty);
            return None;
        }
        Some(lit)
    }
}

fn is_str_ref(b: &Body, ty: &Ty) -> bool {
    matches!(ty, Ty::Ref(_, t) if b.at(t) == Ty::Str)
}

fn is_rest(p: &ast::Pat) -> bool {
    matches!(p.kind, ast::PatKind::Rest)
}

/// `..`, or `name @ ..` with its name.
fn rest_of(p: &ast::Pat) -> Option<Option<&ast::Ident>> {
    match &p.kind {
        ast::PatKind::Rest => Some(None),
        ast::PatKind::Bind { name, sub: Some(s), .. } if is_rest(s) => Some(Some(name)),
        _ => None,
    }
}

fn rename(p: &mut Pat, f: &impl Fn(LocalId) -> LocalId) {
    match &mut p.kind {
        PatKind::Bind(id, _, sub) => {
            *id = f(*id);
            if let Some(s) = sub {
                rename(s, f);
            }
        }
        PatKind::Deref(p) => rename(p, f),
        PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) | PatKind::Or(ps) => {
            ps.iter_mut().for_each(|p| rename(p, f))
        }
        PatKind::Slice(a, b) => {
            a.iter_mut().for_each(|p| rename(p, f));
            if let Some((middle, back)) = b {
                back.iter_mut().for_each(|p| rename(p, f));
                if let Some(p) = middle {
                    rename(p, f);
                }
            }
        }
        PatKind::Wild | PatKind::Lit(_) | PatKind::Range(..) => {}
    }
}
