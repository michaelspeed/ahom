//! Services, and the layers that provide them.
//!
//! A service becomes a trait, and a layer a struct that implements it. Whoever needs a service gets
//! a `&dyn` of that trait as an additional argument, so a closure keeps the service that was there
//! when it was made. The parameters of a layer are its state. A call takes the state out, uses it
//! like variables of its own, and puts it back.

use crate::body::{Body, mk};
use crate::builtins::OPTION;
use crate::defs::{
    Checker, Def, FieldDef, Header, ModId, Ns, PathError, Right, TyScope, VariantDef,
};
use crate::tir::{self, Bind, Expr, ExprKind, FnId, Pat, PatKind, Shape, Stmt};
use crate::ty::{AdtId, IntTy, TraitId, TraitRef, Ty};
use ahom_syntax::ast::*;
use ahom_syntax::{Diagnostic, Span, ast};

pub struct ServiceDef<'a> {
    pub ast: &'a ServiceItem,
    pub name: String,
    pub span: Span,
    /// The one that stands for it.
    pub of: TraitId,
    /// The layers whose names start with the service.
    pub layers: Vec<(&'a str, usize)>,
}

pub struct LayerDef<'a> {
    pub ast: &'a LayerItem,
    pub module: ModId,
    pub visible: Option<ModId>,
    pub adt: AdtId,
    pub service: Option<usize>,
    pub needs: Vec<usize>,
}

/// Every function of a service looks at the layer behind it.
fn with_self(item: &Item) -> Item {
    let mut item = item.clone();
    if let ItemKind::Fn(f) = &mut item.kind {
        let span = f.name.span;
        f.params.insert(0, Param { kind: ParamKind::SelfRef { mutable: false }, span });
    }
    item
}

impl<'a> Checker<'a> {
    pub fn service_ty(&self, service: usize) -> Ty {
        let id = self.services[service].of;
        Ty::Dyn(TraitRef { id, args: Vec::new() }, Vec::new()).shared()
    }

    /// Keeps the functions that a service or layer may hold, and says what is wrong with the others.
    fn service_fns(&mut self, fns: &[Item], bodies: bool) -> Vec<Item> {
        let mut out = Vec::new();
        for item in fns {
            self.attrs(item);
            let ItemKind::Fn(f) = &item.kind else {
                self.error("E0002", item.span, "only functions belong here");
                continue;
            };
            if let Some(p) = f.params.iter().find(|p| !matches!(p.kind, ParamKind::Typed(..))) {
                self.error("E0002", p.span, "a function of a service has no `self`");
                continue;
            }
            if let Some(p) = f.generics.params.first() {
                let message = "a function of a service has no type parameters";
                self.error("E0002", p.name.span, message);
                continue;
            }
            match &f.body {
                Some(b) if !bodies => {
                    let d = Diagnostic::error("E0002", b.span, "a service only lists functions")
                        .help("their code belongs into a `layer`");
                    self.diags.push(d);
                    continue;
                }
                None if bodies => {
                    self.error("E0002", f.name.span, "this function needs a body");
                    continue;
                }
                _ => out.push(with_self(item)),
            }
        }
        out
    }

    pub fn declare_service(&mut self, module: ModId, item: &'a Item, s: &'a ServiceItem) {
        if let Some(p) = s.generics.params.first() {
            self.error("E0002", p.name.span, "a service has no type parameters");
        }
        let of = TraitItem {
            name: s.name.clone(),
            generics: Generics::default(),
            supers: Vec::new(),
            members: self.service_fns(&s.fns, false),
            derive: None,
        };
        let made =
            Item { attrs: Vec::new(), vis: item.vis, kind: ItemKind::Trait(of), span: item.span };
        let ItemKind::Trait(ast) = &self.arena.add(made).kind else { unreachable!() };
        let id = self.add_trait(module, ast);
        self.dyn_checks.push((id, Vec::new(), s.name.span));
        let (name, span) = (s.name.name.clone(), s.name.span);
        self.services.push(ServiceDef { ast: s, name, span, of: id, layers: Vec::new() });
        self.add(module, Ns::Type, &s.name, item.vis, Def::Service(self.services.len() - 1));
    }

    pub fn declare_layer(&mut self, module: ModId, item: &'a Item, l: &'a LayerItem) {
        let name = &l.path.segments.last().unwrap().ident;
        let adt = self.add_adt(module, item, name, Vec::new());
        let visible = self.visible(item.vis, module);
        let needs = Vec::new();
        self.layers.push(LayerDef { ast: l, module, visible, adt, service: None, needs });
        let id = self.layers.len() - 1;
        self.new_layers.push(id);
        if l.path.segments.len() == 1 {
            self.add(module, Ns::Value, name, item.vis, Def::Layer(id));
        }
    }

    /// Finds the service of each new layer, and writes the `impl` for it.
    pub fn connect_layers(&mut self) {
        for id in std::mem::take(&mut self.new_layers) {
            let (l, module, adt) =
                (self.layers[id].ast, self.layers[id].module, self.layers[id].adt);
            let service = match (&l.service, l.path.segments.len()) {
                (Some(t), 1) => {
                    let TypeKind::Path(p) = &t.kind else {
                        self.error("E0101", t.span, "this is not a service");
                        continue;
                    };
                    self.service_at(p, module)
                }
                (None, n) if n > 1 => {
                    let segments = l.path.segments[..n - 1].to_vec();
                    self.service_at(&Path { segments, ..l.path.clone() }, module)
                }
                _ => {
                    let d = Diagnostic::error("E0002", l.path.span, "a layer belongs to a service")
                        .help("write `layer Service::name(..)` or `layer Name: Service (..)`");
                    self.diags.push(d);
                    None
                }
            };
            let Some(service) = service else { continue };
            let of = self.services[service].of;
            if l.service.is_none() {
                let name = &l.path.segments.last().unwrap().ident;
                if self.services[service].layers.iter().any(|x| x.0 == name.name) {
                    self.error("E0102", name.span, format!("`{}` is defined twice", name.name));
                }
                self.services[service].layers.push((&name.name, id));
            }
            self.layers[id].service = Some(service);
            let span = l.path.span;
            let made = ImplItem {
                is_unsafe: false,
                generics: Generics::default(),
                of_trait: Some(Type { kind: TypeKind::Known(of), span }),
                ty: Type { kind: TypeKind::Known(adt), span },
                members: self.service_fns(&l.fns, true),
            };
            let made =
                Item { attrs: Vec::new(), vis: Vis::Private, kind: ItemKind::Impl(made), span };
            let ItemKind::Impl(made) = &self.arena.add(made).kind else { unreachable!() };
            self.headers.push(Header::Impl(made, module, Some(id)));
        }
    }

    pub fn service_at(&mut self, p: &Path, module: ModId) -> Option<usize> {
        match self.resolve(module, p, Ns::Type) {
            Ok((Def::Service(s), n)) if n == p.segments.len() => Some(s),
            Ok((Def::Error, _)) => None,
            Ok(_) => {
                self.error("E0101", p.span, "this is not a service");
                None
            }
            Err(e) => {
                let names: Vec<&Ident> = p.segments.iter().map(|s| &s.ident).collect();
                self.path_error(&e, &names);
                None
            }
        }
    }

    /// The services that `needs` lists.
    pub fn needs(&mut self, clauses: &[Clause], module: ModId) -> Vec<usize> {
        let mut out = Vec::new();
        for c in clauses {
            let ClauseKind::Needs(ts) = &c.kind else { continue };
            for t in ts {
                let TypeKind::Path(p) = &t.kind else {
                    self.error("E0101", t.span, "`needs` lists services");
                    continue;
                };
                if let Some(s) = self.service_at(p, module)
                    && !out.contains(&s)
                {
                    out.push(s);
                }
            }
        }
        out
    }

    /// The struct behind a layer: its state, and the services that it uses itself.
    pub fn layer_header(&mut self, adt: AdtId) {
        let id = self.layers.iter().position(|l| l.adt == adt).unwrap();
        let (l, module) = (self.layers[id].ast, self.layers[id].module);
        for c in l.clauses.iter().filter(|c| !matches!(c.kind, ClauseKind::Needs(_))) {
            self.error("E0002", c.span, "a layer can only have `needs`");
        }
        let needs = self.needs(&l.clauses, module);
        let mut state = Vec::new();
        for p in l.params.iter().flatten() {
            let ParamKind::Typed(pat, t) = &p.kind else {
                self.error("E0002", p.span, "a layer has no `self`");
                continue;
            };
            if !matches!(pat.kind, ast::PatKind::Bind { sub: None, .. }) {
                self.error("E0002", pat.span, "the state of a layer needs a name");
            }
            let ty = self.ty(t, &mut TyScope::new(module, &[]));
            self.sized(&ty, t.span);
            if self.is_linear(&ty) {
                self.error("E0412", t.span, "a layer cannot keep a value that has to be used up");
            }
            state.push(ty);
        }
        let span = l.path.span;
        let field = |name: &str, ty: Ty| FieldDef {
            name: name.into(),
            ty,
            visible: None,
            span,
            name_span: span,
        };
        let mut fields = vec![field("state", Ty::Adt(OPTION, vec![Ty::Tuple(state)]))];
        for n in needs.iter() {
            fields.push(field(&self.services[*n].name, self.service_ty(*n)));
        }
        fields.push(field("lock", Ty::array(Ty::Int(IntTy::Usize), 2)));
        let name = self.adts[adt].name.clone();
        self.shapes = None;
        self.adts[adt].variants = vec![VariantDef { name, shape: Shape::Named, fields }];
        self.layers[id].needs = needs;
    }

    /// What stands behind a service in `main` and in tests, if the system has something.
    pub fn host_layer(&self, service: usize) -> Option<usize> {
        let s = &self.services[service];
        let found = s.layers.iter().find(|l| l.0 == "host")?.1;
        self.is_std(self.layers[found].module).then_some(found)
    }

    /// Whether the function belongs to a service, or to a layer.
    pub fn of_service(&self, id: FnId) -> bool {
        let f = &self.fns[id];
        f.layer.is_some() || f.in_trait.is_some_and(|t| self.services.iter().any(|s| s.of == t))
    }

    /// The function of a service, or a layer that belongs to it.
    fn in_service(&self, service: usize, name: &str) -> Option<Def> {
        let s = &self.services[service];
        let of = self.traits[s.of].fns.get(name);
        let layer = s.layers.iter().find(|l| l.0 == name);
        of.map(|f| Def::Fn(*f)).or(layer.map(|l| Def::Layer(l.1)))
    }
}

impl<'a> Body<'_, 'a> {
    /// What a path that starts with a service leads to.
    pub fn service_path(&mut self, service: usize, rest: &[Segment], p: &Path) -> Option<Def> {
        let s = &self.ck.services[service];
        let [name] = rest else {
            let message = format!("`{}` is a service, not a value", s.name);
            let d = Diagnostic::error("E0101", p.span, message)
                .help(format!("call one of its functions, as in `{}::name(..)`", s.name));
            self.ck.diags.push(d);
            return None;
        };
        let found = self.ck.in_service(service, &name.ident.name);
        if let Some(def) = found {
            self.ck.note_def(name.ident.span, def);
        }
        if found.is_none() {
            let message = format!("`{}` has no function `{}`", s.name, name.ident.name);
            let d =
                Diagnostic::error("E0207", name.ident.span, message).see(s.span, "declared here");
            self.ck.diags.push(d);
        }
        found
    }

    /// Whether a service can be used here. What the host has is made the first time that a test
    /// or `main` asks for it.
    pub fn has_service(&mut self, service: usize) -> bool {
        if self.service_at(service).is_some() {
            return true;
        }
        let Some(layer) = self.ck.host_layer(service).filter(|_| self.needs.is_none()) else {
            return false;
        };
        let mut stmts = Vec::new();
        let (before, first) = (self.services.len(), self.locals.len());
        self.make_layer(layer, "host", Vec::new(), Vec::new(), Span::default(), &mut stmts);
        self.host_services.extend(self.services.split_off(before));
        self.host_locals.extend(first..self.locals.len());
        self.host.extend(stmts);
        true
    }

    /// Makes what the body uses of the system first.
    pub fn with_host(&mut self, e: Expr) -> Expr {
        if self.host.is_empty() {
            return e;
        }
        let (ty, span) = (e.ty.clone(), e.span);
        mk(ExprKind::Block(std::mem::take(&mut self.host), Some(Box::new(e))), ty, span)
    }

    /// The variable that holds a service.
    fn service_at(&self, service: usize) -> Option<usize> {
        let mut all = self.services.iter().rev().chain(&self.host_services);
        all.find(|s| s.0 == service).map(|s| s.1)
    }

    /// The additional arguments of a call that needs these services.
    pub fn given(&mut self, needs: &[usize], span: Span) -> Vec<Expr> {
        let mut out = Vec::new();
        for n in needs.iter() {
            out.push(match self.service_at(*n) {
                Some(local) => {
                    let ty = self.locals[local].ty.clone();
                    mk(ExprKind::Local(local), ty, span)
                }
                // Already refused.
                None => self.err(span),
            });
        }
        out
    }

    /// `Service::name(..)`
    pub fn service_call(
        &mut self,
        service: usize,
        id: FnId,
        args: &'a [ast::Expr],
        span: Span,
    ) -> Expr {
        let name = format!("{}::{}", self.ck.services[service].name, self.ck.fns[id].name);
        let mut needs = vec![service];
        self.check_needs(&needs, &name, span);
        needs = self.ck.fns[id].needs.clone();
        self.check_needs(&needs, &name, span);
        let Ty::Ref(_, this) = self.ck.service_ty(service) else { unreachable!() };
        let targs = vec![*this];
        let (params, ret) = self.signature(id, &targs, span);
        let args = self.arguments(args, &params[1..], span);
        let mut all = self.given(&[service], span);
        all.extend(args);
        all.extend(self.given(&needs, span));
        self.progress();
        mk(ExprKind::Call(id, targs, all), ret, span)
    }

    fn keep(&mut self, name: &str, ty: Ty, init: Expr, stmts: &mut Vec<Stmt>) -> usize {
        let span = init.span;
        let id = self.local(name, ty.clone(), false, span);
        let pat = Pat { kind: PatKind::Bind(id, Bind::Move, None), ty, span };
        stmts.push(Stmt::Let { pat, init, els: None });
        id
    }

    /// Makes a service available from here on.
    fn offer(&mut self, service: usize, value: Expr, stmts: &mut Vec<Stmt>) {
        let name = self.ck.services[service].name.clone();
        let local = self.keep(&name, value.ty.clone(), value, stmts);
        self.locals[local].service = true;
        self.services.push((service, local));
    }

    /// The parameters that a function has for the services it needs.
    pub fn offered(&mut self, needs: &[usize], span: Span) -> Vec<Pat> {
        let mut out = Vec::new();
        for n in needs.iter() {
            let (name, ty) = (self.ck.services[*n].name.clone(), self.ck.service_ty(*n));
            let id = self.local(&name, ty.clone(), false, span);
            self.locals[id].service = true;
            self.services.push((*n, id));
            out.push(Pat { kind: PatKind::Bind(id, Bind::Move, None), ty, span });
        }
        out
    }

    /// Whether the functions of a layer cannot change its state.
    fn is_still(&self, params: &[&ast::Pat], tys: &[Ty]) -> bool {
        let simple = params.iter().all(|p| match &p.kind {
            ast::PatKind::Bind { mutable, sub, .. } => !mutable && sub.is_none(),
            ast::PatKind::Wild => true,
            _ => false,
        });
        // What is behind a `&mut` can change, wherever that is.
        let mut found = false;
        let mut adts = Vec::new();
        let mut look = |ty: &Ty, adts: &mut Vec<AdtId>| {
            ty.map(&mut |t| {
                found |= matches!(t, Ty::Ref(true, _));
                if let Ty::Adt(id, _) = t
                    && !adts.contains(id)
                {
                    adts.push(*id);
                }
                None
            });
        };
        tys.iter().for_each(|t| look(t, &mut adts));
        let mut at = 0;
        while at < adts.len() {
            for f in self.ck.adts[adts[at]].variants.iter().flat_map(|v| &v.fields) {
                look(&f.ty, &mut adts);
            }
            at += 1;
        }
        simple && !found
    }

    /// Takes the state of a layer out for the time of a call. A name for each part of it is added
    /// to `names`.
    pub fn enter_layer(
        &mut self,
        layer: usize,
        this: Expr,
        names: &mut Vec<(String, usize)>,
        stmts: &mut Vec<Stmt>,
    ) {
        let l = &self.ck.layers[layer];
        let (ast, adt, needs) = (l.ast, l.adt, l.needs.clone());
        let span = this.span;
        let fields: Vec<Ty> =
            self.ck.adts[adt].variants[0].fields.iter().map(|f| f.ty.clone()).collect();
        let whole = mk(ExprKind::Deref(Box::new(this)), Ty::Adt(adt, Vec::new()), span);
        let field =
            |i: usize| mk(ExprKind::Field(Box::new(whole.clone()), i), fields[i].clone(), span);
        for (i, n) in needs.iter().enumerate() {
            self.offer(*n, field(i + 1), stmts);
        }
        let Ty::Adt(_, args) = &fields[0] else { unreachable!() };
        let Ty::Tuple(tys) = &args[0] else { unreachable!() };
        if tys.is_empty() {
            return;
        }
        let params = ast.params.iter().flatten().filter_map(|p| match &p.kind {
            ParamKind::Typed(pat, _) => Some(pat),
            _ => None,
        });
        let params: Vec<&ast::Pat> = params.collect();
        let message =
            format!("`{}` was called while another call of it runs", path_text(&ast.path));
        let text = mk(ExprKind::Str(message), Ty::str_ref(), span);
        let stop = mk(ExprKind::Builtin(tir::Builtin::Panic, vec![text]), Ty::Never, span);
        if self.is_still(&params, tys) {
            // Nothing changes it, so any number of calls can look at it at once.
            let mut pats = Vec::new();
            for (p, t) in params.iter().zip(tys) {
                let PatKind::Bind(id, _, _) = self.pattern(p, t, names).kind else {
                    pats.push(Pat { kind: PatKind::Wild, ty: t.clone(), span });
                    continue;
                };
                self.locals[id].ty = t.clone().shared();
                self.locals[id].behind = true;
                let kind = PatKind::Bind(id, Bind::Ref(false), None);
                pats.push(Pat { kind, ty: t.clone(), span: p.span });
            }
            let state = Pat { kind: PatKind::Tuple(pats), ty: args[0].clone(), span };
            let kind = PatKind::Variant(OPTION, 1, vec![state]);
            let pat = Pat { kind, ty: fields[0].clone(), span };
            stmts.push(Stmt::Let { pat, init: field(0), els: Some(stop) });
            return;
        }
        let pats: Vec<Pat> =
            params.into_iter().zip(tys).map(|(p, t)| self.pattern(p, t, names)).collect();
        let locals = pats.iter().filter_map(|p| match p.kind {
            PatKind::Bind(id, _, _) => Some(mk(ExprKind::Local(id), p.ty.clone(), p.span)),
            _ => None,
        });
        let parts: Vec<Expr> = locals.collect();
        let lock = fields.len() - 1;
        let turn = |b| {
            let ty = fields[lock].clone().shared();
            let at = mk(ExprKind::Ref(false, Box::new(field(lock))), ty, span);
            mk(ExprKind::Builtin(b, vec![at]), Ty::unit(), span)
        };
        stmts.push(Stmt::Expr(turn(tir::Builtin::Enter)));
        self.later_on(turn(tir::Builtin::Leave), stmts);
        let option = |variant, fields| {
            let kind = ExprKind::Adt { adt: OPTION, variant, fields, base: None };
            mk(kind, fields_ty(&args[0]), span)
        };
        let back = option(1, vec![(0, mk(ExprKind::Tuple(parts), args[0].clone(), span))]);
        let place = Ty::Ref(true, Box::new(fields[0].clone()));
        let place = mk(ExprKind::Ref(true, Box::new(field(0))), place, span);
        let taken = ExprKind::Builtin(tir::Builtin::Replace, vec![place, option(0, Vec::new())]);
        let pat = |kind, ty: &Ty| Pat { kind, ty: ty.clone(), span };
        let state = pat(PatKind::Tuple(pats), &args[0]);
        stmts.push(Stmt::Let {
            pat: pat(PatKind::Variant(OPTION, 1, vec![state]), &fields[0]),
            init: mk(taken, fields[0].clone(), span),
            els: Some(stop),
        });
        let set = ExprKind::Assign(None, Box::new(field(0)), Box::new(back));
        self.later_on(mk(set, Ty::unit(), span), stmts);
    }

    fn later_on(&mut self, e: Expr, stmts: &mut Vec<Stmt>) {
        let id = self.next_defer;
        self.next_defer += 1;
        self.defers.push((id, false));
        stmts.push(Stmt::Defer(id, e));
    }

    /// `provide { Store::memory(..) } { .. }`
    pub fn provide(
        &mut self,
        layers: &'a [ast::Expr],
        b: &'a ast::Block,
        wanted: Option<&Ty>,
        span: Span,
    ) -> Expr {
        let before = self.services.len();
        let mut stmts = Vec::new();
        if self.pure {
            self.error(
                "E0501",
                span,
                "a contract only looks at values, and cannot provide anything",
            );
        }
        for e in layers {
            self.layer(e, &mut stmts);
        }
        let body = self.block(b, wanted);
        self.services.truncate(before);
        let ty = body.ty.clone();
        mk(ExprKind::Block(stmts, Some(Box::new(body))), ty, span)
    }

    fn layer(&mut self, e: &'a ast::Expr, stmts: &mut Vec<Stmt>) {
        let (path, args) = match &e.kind {
            ast::ExprKind::Path(p) => (p, &[][..]),
            ast::ExprKind::Call(f, args) if matches!(f.kind, ast::ExprKind::Path(_)) => {
                let ast::ExprKind::Path(p) = &f.kind else { unreachable!() };
                (p, &args[..])
            }
            _ => {
                let d = Diagnostic::error("E0501", e.span, "this is not a layer")
                    .help("name one, as in `provide { Store::memory() } { .. }`");
                self.ck.diags.push(d);
                return;
            }
        };
        let found = match self.ck.resolve(self.module, path, Ns::Value) {
            Ok((Def::Service(s), n)) => self.service_path(s, &path.segments[n..], path),
            Ok((def, _)) => Some(def),
            Err(PathError::Missing(i) | PathError::Private(i)) => {
                let name = &path.segments[i].ident;
                self.error("E0101", name.span, format!("no layer `{}` is found", name.name));
                None
            }
        };
        let id = match found {
            Some(Def::Layer(id)) => id,
            None | Some(Def::Error) => return,
            _ => return self.error("E0501", path.span, "this is not a layer"),
        };
        if self.ck.is_std(self.ck.layers[id].module)
            && path.segments.last().unwrap().ident.name == "host"
        {
            self.ck.may(self.module, Right::System, path.span);
        }
        let l = &self.ck.layers[id];
        let (adt, needs, visible) = (l.adt, l.needs.clone(), l.visible);
        if l.service.is_none() {
            return;
        }
        self.seen(visible, &path.segments.last().unwrap().ident);
        let name = path_text(path);
        self.check_needs(&needs, &name, e.span);
        let fields: Vec<Ty> =
            self.ck.adts[adt].variants[0].fields.iter().map(|f| f.ty.clone()).collect();
        let Ty::Adt(_, state) = &fields[0] else { unreachable!() };
        let Ty::Tuple(tys) = &state[0] else { unreachable!() };
        let args = self.arguments(args, tys, e.span);
        let given = self.given(&needs, e.span);
        self.make_layer(id, &name, args, given, e.span, stmts);
    }

    /// Makes a layer, and offers its service.
    fn make_layer(
        &mut self,
        id: usize,
        name: &str,
        args: Vec<Expr>,
        given: Vec<Expr>,
        span: Span,
        stmts: &mut Vec<Stmt>,
    ) {
        let l = &self.ck.layers[id];
        let (adt, Some(service)) = (l.adt, l.service) else { return };
        let fields: Vec<Ty> =
            self.ck.adts[adt].variants[0].fields.iter().map(|f| f.ty.clone()).collect();
        let Ty::Adt(_, state) = &fields[0] else { unreachable!() };
        let args = mk(ExprKind::Tuple(args), state[0].clone(), span);
        let some = ExprKind::Adt { adt: OPTION, variant: 1, fields: vec![(0, args)], base: None };
        let mut parts = vec![mk(some, fields[0].clone(), span)];
        parts.extend(given);
        let word = mk(ExprKind::Int(0), Ty::Int(IntTy::Usize), span);
        let words = ExprKind::Array(vec![word.clone(), word]);
        parts.push(mk(words, Ty::array(Ty::Int(IntTy::Usize), 2), span));
        let ty = Ty::Adt(adt, Vec::new());
        let parts = parts.into_iter().enumerate().collect();
        let made = ExprKind::Adt { adt, variant: 0, fields: parts, base: None };
        let made = mk(made, ty.clone(), span);
        let local = self.keep(name, ty.clone(), made, stmts);
        let layer = mk(ExprKind::Local(local), ty.clone(), span);
        let layer = mk(ExprKind::Ref(false, Box::new(layer)), ty.clone().shared(), span);
        let to = self.ck.service_ty(service);
        let value = self.to_dyn(layer, &ty, to);
        self.offer(service, value, stmts);
    }
}

fn fields_ty(state: &Ty) -> Ty {
    Ty::Adt(OPTION, vec![state.clone()])
}

fn path_text(p: &Path) -> String {
    p.segments.iter().map(|s| s.ident.name.as_str()).collect::<Vec<_>>().join("::")
}
