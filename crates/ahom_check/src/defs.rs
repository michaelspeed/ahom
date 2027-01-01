//! Collects items, resolves paths, and works out the types in item headers.

use crate::Checked;
use crate::body;
use crate::choices::marked;
use crate::consteval::Val;
use crate::contract;
use crate::derive::{self, Arena};
use crate::service::{LayerDef, ServiceDef};
use crate::tir::{self, Builtin, ConstId, FnId, Shape};
use crate::traits::{Answer, Source, TraitDef, header_span};
use crate::ty::{AdtId, Cap, IntTy, Pred, TraitId, TraitRef, Ty, home};
use ahom_syntax::ast::*;
use ahom_syntax::{Diagnostic, SourceMap, Span};
use std::collections::{HashMap, HashSet};

pub type ModId = usize;
pub const ROOT: ModId = 0;
pub const PRELUDE: ModId = 1;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Ns {
    Type,
    Value,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Def {
    Mod(ModId),
    Adt(AdtId),
    Alias(usize),
    Trait(TraitId),
    Int(IntTy),
    Float(u8),
    Bool,
    Char,
    Str,
    String,
    Vec,
    Box,
    Range,
    /// What the methods that walk lists and texts return.
    Items,
    /// A host service.
    Service(usize),
    Layer(usize),
    Variant(AdtId, usize),
    Fn(FnId),
    Const(ConstId),
    Builtin(Builtin),
    /// An item that was already refused.
    Error,
}

/// `None` is visible everywhere, and otherwise only inside that module.
type Visible = Option<ModId>;

struct Module<'a> {
    parent: Option<ModId>,
    /// The items of a block, whose names add to the ones outside.
    block: bool,
    items: HashMap<(Ns, String), (Def, Visible, Span)>,
    uses: Vec<Use<'a>>,
}

/// A package, whose modules start at `root`.
struct Home<'a> {
    root: ModId,
    name: &'a str,
    uses: HashMap<&'a str, ModId>,
    /// Whether it may do what each `Right` is about.
    may: [bool; 2],
}

/// What a package may only do if whoever uses it allows that.
#[derive(Clone, Copy)]
pub enum Right {
    Unsafe,
    System,
}

#[derive(Clone)]
struct Use<'a> {
    global: bool,
    path: Vec<&'a Ident>,
    /// `None` for a glob.
    name: Option<&'a Ident>,
    visible: Visible,
}

pub struct FieldDef {
    pub name: String,
    pub ty: Ty,
    pub visible: Visible,
    /// Its type.
    pub span: Span,
    pub name_span: Span,
}

pub struct VariantDef {
    pub name: String,
    pub shape: Shape,
    pub fields: Vec<FieldDef>,
}

/// A type parameter, or a constant one.
#[derive(Clone, PartialEq, Debug)]
pub struct Generic {
    pub name: String,
    /// The type of a constant parameter.
    pub of: Option<IntTy>,
    /// Whether it can be a type without a fixed size.
    pub r#unsized: bool,
}

impl Generic {
    pub fn of_type(name: &str) -> Generic {
        Generic { name: name.to_string(), of: None, r#unsized: false }
    }

    /// The parameter as a type, if it stands at position `i`.
    pub fn param(&self, i: usize) -> Ty {
        Ty::Param(i, self.name.clone())
    }
}

fn generic(p: &GenericParam) -> Generic {
    let of = p.const_ty.as_ref().map(|t| number(t).unwrap_or(IntTy::Usize));
    Generic { name: p.name.name.clone(), of, r#unsized: p.r#unsized }
}

/// The type of whole numbers that a type names.
fn number(t: &Type) -> Option<IntTy> {
    match &t.kind {
        TypeKind::Path(p) if p.segments.len() == 1 => IntTy::from_name(&p.segments[0].ident.name),
        _ => None,
    }
}

pub struct AdtDef<'a> {
    pub name: String,
    pub is_enum: bool,
    pub generics: Vec<Generic>,
    /// Bounds that hold for the arguments of every value of the type.
    pub preds: Vec<Pred>,
    pub caps: Vec<Cap>,
    pub variants: Vec<VariantDef>,
    /// The numbers that `as` gives, for an enum.
    pub values: Vec<i128>,
    pub module: ModId,
    /// Whether each value has to be used up.
    pub linear: bool,
    pub invariants: &'a [Expr],
    pub invariant: Option<tir::Contract>,
    pub span: Span,
    /// Fields of refined types.
    pub refined: Vec<(usize, usize)>,
    item: &'a Item,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SelfKind {
    Value,
    Ref(bool),
}

pub struct FnDef<'a> {
    pub name: String,
    pub module: ModId,
    pub ast: &'a FnItem,
    pub generics: Vec<Generic>,
    /// The name that C knows it by, if it is written in another language.
    pub foreign: Option<String>,
    /// Bounds of the `impl` or trait around it, and later its own as well.
    pub outer_preds: Vec<Pred>,
    pub preds: Vec<Pred>,
    /// Associated types that the `impl` around it sets.
    pub assoc: HashMap<String, Ty>,
    /// The trait that declares it.
    pub in_trait: Option<TraitId>,
    /// How many of the last type parameters come from `impl Trait`.
    pub unnamed: usize,
    /// The bounds of an `impl Trait` that it returns, and the type behind it.
    pub opaque: Vec<Pred>,
    pub hidden: Option<Ty>,
    pub self_ty: Option<Ty>,
    pub self_kind: Option<SelfKind>,
    pub params: Vec<Ty>,
    /// For a function that can fail, a `Tried`.
    pub ret: Ty,
    pub fails: Vec<Ty>,
    pub needs: Vec<usize>,
    pub visible: Visible,
    pub span: Span,
    /// The name of the type that it was derived for.
    pub derived: Option<Span>,
    /// The layer that it belongs to.
    pub layer: Option<usize>,
    pub out: Option<tir::Fn>,
    pub uses: Vec<Dep>,
    pub contract: Option<tir::Contract>,
    /// Parameters of refined types, and with `None` the result.
    pub refined: Vec<(Option<usize>, usize)>,
}

/// What the value of a constant can depend on.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Dep {
    Const(ConstId),
    Fn(FnId),
}

pub struct ConstDef<'a> {
    pub ast: &'a ConstItem,
    pub module: ModId,
    pub generics: Vec<Generic>,
    pub preds: Vec<Pred>,
    pub assoc: HashMap<String, Ty>,
    pub in_trait: Option<TraitId>,
    pub self_ty: Option<Ty>,
    pub ty: Ty,
    pub visible: Visible,
    /// Whether it has one address, where its value stays once it is computed.
    pub is_static: bool,
    /// Constants and functions that its value uses.
    pub uses: Vec<Dep>,
    pub out: Option<tir::Body>,
}

/// Types may stay open until the function around the closure is checked.
pub struct ClosureDef {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub kind: tir::FnKind,
    /// The types of what it keeps by value, and whether it changes anything outside.
    pub keeps: Vec<Ty>,
    pub changes: bool,
    /// Whether it refers to variables outside.
    pub looks: bool,
    /// Each variable that it uses from outside.
    pub captures: Vec<(tir::Bind, Ty)>,
}

pub struct AliasDef<'a> {
    pub ast: &'a TypeItem,
    pub module: ModId,
    busy: bool,
}

pub struct ImplDef {
    pub ty: Ty,
    pub of_trait: Option<TraitRef>,
    pub generics: usize,
    pub preds: Vec<Pred>,
    pub assoc: HashMap<String, Ty>,
    pub span: Span,
    pub fns: HashMap<String, FnId>,
    pub consts: HashMap<String, ConstId>,
}

pub enum Header<'a> {
    Adt(AdtId),
    Fn(FnId),
    Const(ConstId),
    /// With the layer that it was made for.
    Impl(&'a ImplItem, ModId, Option<usize>),
    Trait(TraitId),
}

pub struct Checker<'a> {
    pub map: &'a SourceMap,
    pub diags: Vec<Diagnostic>,
    mods: Vec<Module<'a>>,
    pub adts: Vec<AdtDef<'a>>,
    /// The same types as the program has them, once somebody asked. See `take_shapes`.
    pub shapes: Option<Vec<tir::Adt>>,
    pub fns: Vec<FnDef<'a>>,
    pub consts: Vec<ConstDef<'a>>,
    pub aliases: Vec<AliasDef<'a>>,
    pub impls: HashMap<AdtId, Vec<ImplDef>>,
    pub traits: Vec<TraitDef<'a>>,
    pub trait_impls: Vec<ImplDef>,
    pub closures: Vec<ClosureDef>,
    /// Whether a refined type can stand where the next type is read, and the ones that did.
    allow: bool,
    /// Whether to check all of `std`, even what the program does not use.
    pub whole: bool,
    pub prove: crate::Prove,
    /// Whether to list what is public, in `std` or else in the program.
    pub offer: Option<bool>,
    /// The attributes of functions, by the places of their names.
    marks: HashMap<Span, tir::Marks>,
    /// The names that C knows functions by, with the places of the functions.
    exports: Vec<(Span, String)>,
    met: Vec<usize>,
    tests: Vec<(ModId, &'a TestItem)>,
    /// The program itself, and then the packages that it uses.
    packages: Vec<Home<'a>>,
    pub examples: Vec<tir::Example>,
    /// The names of tests that run in every order.
    pub orders: Vec<Span>,
    /// The names of tests whose time counts.
    pub benches: Vec<Span>,
    pub libraries: Vec<tir::Library>,
    pub dyn_checks: Vec<(TraitId, Vec<String>, Span)>,
    /// The bounds that are in force.
    pub env: Vec<Pred>,
    pub headers: Vec<Header<'a>>,
    pub services: Vec<ServiceDef<'a>>,
    pub layers: Vec<LayerDef<'a>>,
    pub new_layers: Vec<usize>,
    /// The functions that tasks turn into.
    pub tasks: Vec<FnId>,
    pub notes: crate::notes::Collector,
    pub arena: &'a Arena,
    /// Types that asked for a trait of the program.
    derives: Vec<(AdtId, Path)>,
}

/// Where a type is written.
pub struct TyScope<'s> {
    pub module: ModId,
    pub generics: &'s [Generic],
    pub self_ty: Option<&'s Ty>,
    pub preds: Vec<Pred>,
    /// Associated types that the `impl` around it sets.
    pub assoc: Option<&'s HashMap<String, Ty>>,
    /// Collects the type parameters that `impl Trait` stands for.
    pub unnamed: Option<Vec<String>>,
    /// The function whose result is read.
    pub result_of: Option<FnId>,
    /// `_` and left out arguments become unknown types here, if they are allowed.
    pub infer: Option<&'s mut dyn FnMut(Span) -> Ty>,
}

impl<'s> TyScope<'s> {
    pub fn new(module: ModId, generics: &'s [Generic]) -> TyScope<'s> {
        TyScope {
            module,
            generics,
            self_ty: None,
            preds: Vec::new(),
            assoc: None,
            unnamed: None,
            result_of: None,
            infer: None,
        }
    }
}

pub enum PathError {
    /// The segment at this position is not found.
    Missing(usize),
    Private(usize),
}

/// What a path leads to, and how many of its segments that took.
pub type Resolved = Result<(Def, usize), PathError>;

impl<'a> AdtDef<'a> {
    pub fn item(&self) -> &'a Item {
        self.item
    }

    pub fn has_invariant(&self) -> bool {
        !self.invariants.is_empty() || !self.refined.is_empty()
    }
}

impl<'a> Checker<'a> {
    pub fn new(map: &'a SourceMap, arena: &'a Arena) -> Checker<'a> {
        let module =
            || Module { parent: None, block: false, items: HashMap::new(), uses: Vec::new() };
        Checker {
            map,
            diags: Vec::new(),
            mods: vec![module(), module()],
            adts: Vec::new(),
            fns: Vec::new(),
            consts: Vec::new(),
            aliases: Vec::new(),
            impls: HashMap::new(),
            traits: Vec::new(),
            trait_impls: Vec::new(),
            closures: Vec::new(),
            allow: false,
            met: Vec::new(),
            tests: Vec::new(),
            packages: Vec::new(),
            examples: Vec::new(),
            orders: Vec::new(),
            benches: Vec::new(),
            libraries: Vec::new(),
            dyn_checks: Vec::new(),
            env: Vec::new(),
            notes: None,
            arena,
            derives: Vec::new(),
            whole: false,
            shapes: None,
            prove: Default::default(),
            offer: None,
            marks: HashMap::new(),
            exports: Vec::new(),
            services: Vec::new(),
            layers: Vec::new(),
            tasks: Vec::new(),
            new_layers: Vec::new(),
            headers: Vec::new(),
        }
    }

    pub fn run(mut self, prelude: &'a File, root: &'a File) -> Checked {
        let variants = |c: &mut Self| {
            for (id, name) in [(0, "Option"), (1, "Result")] {
                debug_assert_eq!(c.adts[id].name, name);
                for v in 0..c.adts[id].variants.len() {
                    let name = c.adts[id].variants[v].name.clone();
                    let def = (Def::Variant(id, v), None, Span::default());
                    c.mods[PRELUDE].items.insert((Ns::Value, name), def);
                }
            }
        };
        self.packages.push(Home { root: ROOT, name: "", uses: HashMap::new(), may: [true; 2] });
        self.declare(PRELUDE, &prelude.items);
        variants(&mut self);
        self.headers();
        self.find_tasks();
        for p in &root.packages {
            let id = self.mods.len();
            self.mods.push(Module {
                parent: None,
                block: false,
                items: HashMap::new(),
                uses: Vec::new(),
            });
            let may = [p.may_unsafe, p.may_system];
            self.packages.push(Home { root: id, name: &p.name, uses: HashMap::new(), may });
        }
        let uses = std::iter::once(&root.uses).chain(root.packages.iter().map(|p| &p.uses));
        for (i, uses) in uses.enumerate() {
            let to = |u: &'a (String, usize)| (u.0.as_str(), self.packages[u.1 + 1].root);
            let uses = uses.iter().map(to).collect();
            self.packages[i].uses = uses;
        }
        self.declare(ROOT, &root.items);
        for (i, p) in root.packages.iter().enumerate() {
            self.declare(self.packages[i + 1].root, &p.items);
        }
        self.headers();
        self.check_uses(ROOT);
        let mut next = (0, 0, 0, 0);
        // Bodies can declare more items, so the lists may grow.
        while next.0 < self.fns.len()
            || next.1 < self.consts.len()
            || next.2 < self.adts.len()
            || next.3 < self.tests.len()
        {
            if next.0 < self.fns.len() {
                if self.whole || !self.can_wait(next.0) {
                    self.check_fn(next.0);
                }
                next.0 += 1;
            } else if next.2 < self.adts.len() {
                self.adts[next.2].invariant = contract::check_invariants(&mut self, next.2);
                next.2 += 1;
            } else if next.3 < self.tests.len() {
                let (module, test) = self.tests[next.3];
                let test = contract::check_test(&mut self, module, test);
                self.examples.push(test);
                next.3 += 1;
            } else {
                if self.consts[next.1].out.is_none() {
                    let out = body::check_const(&mut self, next.1);
                    self.consts[next.1].out = Some(out);
                }
                next.1 += 1;
            }
        }
        for id in 0..self.aliases.len() {
            contract::check_refinement(&mut self, id);
        }
        self.const_cycles();
        self.flows();
        let main = self.find_main(root);
        self.diags.sort_by_key(|d| (d.span.file.0, d.span.lo));
        // A refined type is checked again wherever it is used.
        self.diags.dedup_by(|a, b| a.code == b.code && a.span == b.span && a.message == b.message);
        let failed = self.diags.iter().any(Diagnostic::is_error);
        self.env.clear();
        let mut program = None;
        if let Some(main) = main.filter(|_| !failed) {
            program = self.whole_program(main);
        }
        self.note_items();
        // What other packages do well enough is not up to this program.
        let others: std::collections::HashSet<_> = root
            .packages
            .iter()
            .skip(1)
            .filter_map(|p| p.items.first())
            .map(|i| i.span.file)
            .collect();
        self.diags.retain(|d| d.is_error() || !others.contains(&d.span.file));
        let notes = self.notes.take().map(|n| n.into_inner()).unwrap_or_default();
        let public = self.offer.map_or(Vec::new(), |std| self.public(std));
        Checked { program, diags: self.diags, notes, public }
    }

    /// Puts the program together, and checks the functions of `std` on the way that it needs.
    fn whole_program(&mut self, main: FnId) -> Option<crate::tir::Program> {
        let mut work = crate::mono::start(self, main);
        loop {
            work = match crate::mono::go_on(self, work) {
                Ok(w) => w,
                Err(d) => {
                    self.diags.push(d);
                    return None;
                }
            };
            if work.missing.is_empty() {
                return Some(crate::mono::finish(self, work));
            }
            let shared = crate::region::Shared::new(self);
            let mut found = Vec::new();
            for &id in &work.missing {
                self.check_fn(id);
                self.flow(&shared, id, &mut found);
            }
            self.enter(&[]);
            self.env.clear();
            self.diags.extend(found);
            if self.diags.iter().any(Diagnostic::is_error) {
                return None;
            }
        }
    }

    /// Whether the body of a function can wait until something needs it. `std` has many functions,
    /// and most programs use few of them.
    fn can_wait(&self, id: FnId) -> bool {
        let f = &self.fns[id];
        let plain = f.ast.clauses.iter().all(|c| matches!(c.kind, ClauseKind::Needs(_)));
        self.is_std(f.module) && f.derived.is_none() && !f.ast.is_const && plain
    }

    fn check_fn(&mut self, id: FnId) {
        let before = self.diags.len();
        let out = body::check_fn(self, id);
        let derived = self.fns[id].derived;
        Self::explain(&mut self.diags[before..], derived);
        self.fns[id].out = Some(out);
        self.fns[id].contract = contract::check_contract(self, id);
        let examples = contract::check_examples(self, id);
        if self.is_own(self.fns[id].module) {
            self.examples.extend(examples);
        }
    }

    fn flow(&mut self, shared: &crate::region::Shared, id: FnId, found: &mut Vec<Diagnostic>) {
        let Some(mut f) = self.fns[id].out.take() else { return };
        let preds: Vec<_> =
            self.fns[id].outer_preds.iter().chain(&self.fns[id].preds).cloned().collect();
        self.enter(&preds);
        let before = found.len();
        crate::flow::check_fn(self, shared, id, &mut f, found);
        Self::explain(&mut found[before..], self.fns[id].derived);
        self.fns[id].out = Some(f);
    }

    /// Checks moves, once everything has its type.
    fn flows(&mut self) {
        if self.diags.iter().any(Diagnostic::is_error) {
            return;
        }
        let mut found = Vec::new();
        let shared = crate::region::Shared::new(self);
        for id in 0..self.fns.len() {
            self.flow(&shared, id, &mut found);
        }
        self.enter(&[]);
        for id in 0..self.consts.len() {
            let Some(mut body) = self.consts[id].out.take() else { continue };
            // A trait's constant may leave its value to each `impl`.
            if self.consts[id].ast.value.is_some() {
                crate::flow::check_body(self, &shared, &mut body.expr, &mut found);
            }
            self.consts[id].out = Some(body);
        }
        let mut examples = std::mem::take(&mut self.examples);
        for e in examples.iter_mut().filter_map(|e| e.body.as_mut()) {
            crate::flow::check_body(self, &shared, e, &mut found);
        }
        self.examples = examples;
        self.diags.extend(found);
    }

    /// The result of a closure, if its type is known.
    pub fn closure_ret(&self, id: usize) -> Option<Ty> {
        let ty = self.normalize(&self.closures[id].ret);
        (!ty.is_open()).then_some(ty)
    }

    /// The text at `span`, on one line.
    pub fn source(&self, span: Span) -> String {
        let text = &self.map.file(span.file).text[span.lo as usize..span.hi as usize];
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// The types as `tir_adts` gives them, without making them again each time. Whoever takes them
    /// has to put them back.
    pub fn take_shapes(&mut self) -> Vec<tir::Adt> {
        match self.shapes.take() {
            Some(all) if all.len() == self.adts.len() => all,
            _ => self.tir_adts(),
        }
    }

    pub fn tir_adts(&self) -> Vec<tir::Adt> {
        self.adts
            .iter()
            .map(|a| tir::Adt {
                name: a.name.clone(),
                is_enum: a.is_enum,
                generics: a.generics.len(),
                caps: a.caps.clone(),
                glue: [None; 6],
                destructor: None,
                invariant: None,
                closed: false,
                variants: a
                    .variants
                    .iter()
                    .map(|v| tir::Variant {
                        name: v.name.clone(),
                        shape: v.shape,
                        fields: v.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect(),
                    })
                    .collect(),
            })
            .collect()
    }

    fn find_main(&mut self, root: &File) -> Option<FnId> {
        let Some(&(Def::Fn(id), _, _)) = self.mods[ROOT].items.get(&(Ns::Value, "main".into()))
        else {
            let start = Span { hi: root.span.lo, ..root.span };
            let d = Diagnostic::error("E0601", start, "the root file has no `main` function")
                .help("add `fn main() { .. }`");
            self.diags.push(d);
            return None;
        };
        let f = &self.fns[id];
        let ret = f.ret.is_unit() || f.ret == Ty::Int(IntTy::U8) || f.ret == Ty::Error;
        if !f.params.is_empty() || !f.generics.is_empty() || !ret {
            let d = Diagnostic::error("E0601", f.span, "`main` has the wrong shape")
                .help("it takes nothing, and returns nothing or a `u8` exit status");
            self.diags.push(d);
        }
        Some(id)
    }

    pub fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diags.push(Diagnostic::error(code, span, message));
    }

    /// Refuses something that the language has but this compiler does not do yet.
    pub fn later(&mut self, span: Span, what: &str, step: u32) {
        let message = format!("{what} not supported yet");
        let help = format!("it is planned for step {step}; see docs/plan.md");
        self.diags.push(Diagnostic::error("E0900", span, message).help(help));
    }

    // Names

    pub fn visible(&self, vis: Vis, module: ModId) -> Visible {
        match vis {
            Vis::Public => None,
            Vis::Private => Some(module),
            Vis::Crate => Some(self.root_of(module)),
            Vis::Super => Some(self.mods[self.real(module)].parent.unwrap_or(module)),
        }
    }

    fn root_of(&self, mut m: ModId) -> ModId {
        while let Some(p) = self.mods[m].parent {
            m = p;
        }
        m
    }

    /// The module that a block stands in.
    fn real(&self, mut m: ModId) -> ModId {
        while self.mods[m].block {
            m = self.mods[m].parent.unwrap();
        }
        m
    }

    pub fn can_see(&self, visible: Visible, from: ModId) -> bool {
        let Some(owner) = visible else { return true };
        let mut m = Some(from);
        while let Some(x) = m {
            if x == owner {
                return true;
            }
            m = self.mods[x].parent;
        }
        false
    }

    /// Declares the items of a block, and returns the module that holds them.
    pub fn declare_block(&mut self, parent: ModId, items: impl Iterator<Item = &'a Item>) -> ModId {
        let id = self.add_module(parent, true);
        for item in items {
            self.declare_item(id, item);
        }
        self.headers();
        self.check_uses(id);
        id
    }

    fn add_module(&mut self, parent: ModId, block: bool) -> ModId {
        self.mods.push(Module {
            parent: Some(parent),
            block,
            items: HashMap::new(),
            uses: Vec::new(),
        });
        self.mods.len() - 1
    }

    fn declare(&mut self, module: ModId, items: &'a [Item]) {
        for item in items {
            self.declare_item(module, item);
        }
    }

    pub fn add(&mut self, module: ModId, ns: Ns, name: &Ident, vis: Vis, def: Def) {
        let visible = self.visible(vis, module);
        let key = (ns, name.name.clone());
        if let Some((_, _, first)) = self.mods[module].items.get(&key) {
            let message = format!("`{}` is defined twice", name.name);
            let d =
                Diagnostic::error("E0102", name.span, message).see(*first, "first defined here");
            self.diags.push(d);
            return;
        }
        self.mods[module].items.insert(key, (def, visible, name.span));
    }

    pub fn attrs(&mut self, item: &Item) -> Vec<(Cap, Span)> {
        let mut caps = Vec::new();
        for a in &item.attrs {
            let name = match &a.path.segments[..] {
                [one] => one.ident.name.as_str(),
                _ => "",
            };
            match (name, &a.args) {
                ("derive", AttrArgs::List(args))
                    if matches!(item.kind, ItemKind::Struct(_) | ItemKind::Enum(_)) =>
                {
                    for arg in args {
                        let Some(p) = &arg.path else {
                            self.error("E0002", a.span, "`derive` takes names");
                            continue;
                        };
                        let name = &p.segments[p.segments.len() - 1].ident.name;
                        match Cap::DERIVES.iter().find(|(n, _)| n == name) {
                            Some((_, cap)) => caps.push((*cap, p.span)),
                            // The type is about to be added.
                            None => self.derives.push((self.adts.len(), p.clone())),
                        }
                    }
                }
                ("link", AttrArgs::List(args)) if matches!(item.kind, ItemKind::Extern(_)) => {
                    for arg in args {
                        let kind = arg.path.as_ref().map(|p| p.segments[0].ident.name.as_str());
                        let name = arg.value.as_ref().map(|v| &v.kind);
                        let (Some(kind @ ("name" | "framework")), Some(LitKind::Str(name))) =
                            (kind, name)
                        else {
                            let message = "`link` takes `name = \"..\"` or `framework = \"..\"`";
                            self.error("E0002", a.span, message);
                            continue;
                        };
                        let library =
                            tir::Library { name: name.clone(), framework: kind == "framework" };
                        if name.is_empty() || name.starts_with('-') {
                            self.error("E0002", a.span, "this is not the name of a library");
                        } else if !self.libraries.contains(&library) {
                            self.libraries.push(library);
                        }
                    }
                }
                ("total" | "verified", AttrArgs::None) if matches!(&item.kind, ItemKind::Fn(f) if f.body.is_some()) =>
                {
                    let ItemKind::Fn(f) = &item.kind else { unreachable!() };
                    let marks = self.marks.entry(f.name.span).or_default();
                    marks.verified = true;
                    marks.total |= name == "total";
                }
                ("export_name", AttrArgs::Value(Lit { kind: LitKind::Str(s), .. }))
                    if !s.is_empty()
                        && !s.contains('\0')
                        && matches!(&item.kind, ItemKind::Fn(f) if f.body.is_some()) =>
                {
                    let ItemKind::Fn(f) = &item.kind else { unreachable!() };
                    if self.exports.iter().any(|e| e.1 == *s) {
                        let message = format!("another function has the name `{s}` in C already");
                        self.error("E0102", a.span, message);
                    }
                    self.exports.push((f.name.span, s.clone()));
                }
                ("every_order" | "bench", AttrArgs::None) if matches!(&item.kind, ItemKind::Test(t) if t.params.is_none()) =>
                {
                    let ItemKind::Test(t) = &item.kind else { unreachable!() };
                    let list = if name == "bench" { &mut self.benches } else { &mut self.orders };
                    list.push(t.name.span);
                }
                _ => self.error("E0101", a.span, "this attribute has no meaning here"),
            }
        }
        caps
    }

    fn foreign_fn(&mut self, module: ModId, item: &'a Item, f: &'a FnItem) {
        let mut symbol = f.name.name.clone();
        for a in &item.attrs {
            match (&a.path.segments[0].ident.name[..], &a.args) {
                ("link_name", AttrArgs::Value(Lit { kind: LitKind::Str(s), .. }))
                    if !s.is_empty() && !s.contains('\0') =>
                {
                    symbol = s.clone();
                }
                _ => self.error("E0101", a.span, "this attribute has no meaning here"),
            }
        }
        if let Some(b) = &f.body {
            self.error("E0002", b.span, "this function is written in C, so it has no body here");
        }
        if let Some(p) = f.generics.params.first() {
            self.error("E0002", p.name.span, "a function of C has no type parameters");
        }
        let id = self.add_fn(module, f, item.vis, &[], None);
        self.fns[id].foreign = Some(symbol);
        self.add(module, Ns::Value, &f.name, item.vis, Def::Fn(id));
    }

    /// Whether a function of C can take or give such a value.
    fn known_to_c(ty: &Ty) -> bool {
        match ty {
            Ty::Int(t) => t.bits() < 128,
            Ty::Float(_) | Ty::Bool | Ty::Ptr(..) | Ty::Error => true,
            Ty::Fn(ps, r) => {
                ps.iter().all(Self::known_to_c) && (r.is_unit() || Self::known_to_c(r))
            }
            _ => false,
        }
    }

    fn check_foreign(&mut self, id: FnId) {
        let f = &self.fns[id];
        if f.foreign.is_none()
            && (!f.generics.is_empty()
                || f.self_ty.is_some()
                || !f.needs.is_empty()
                || !f.fails.is_empty())
        {
            let span = f.span;
            let message = "a function that C calls has no type parameters, services or failures, \
                and does not belong to a type";
            self.error("E0002", span, message);
            return;
        }
        let mut wrong = Vec::new();
        for (p, ty) in f.ast.params.iter().zip(&f.params) {
            if !Self::known_to_c(ty) {
                wrong.push((p.span, ty.clone()));
            }
        }
        if let Some(t) = &f.ast.ret
            && !Self::known_to_c(&f.ret)
            && !f.ret.is_unit()
            && f.ret != Ty::Never
        {
            wrong.push((t.span, f.ret.clone()));
        }
        for (span, ty) in wrong {
            let message = format!("a function of C cannot use `{}`", self.show(&ty));
            let d = Diagnostic::error("E0201", span, message)
                .help("it can use numbers, `bool`, raw pointers and `fn(..)` of those");
            self.diags.push(d);
        }
    }

    /// Adds the names of type parameters to those around them.
    fn generics(&mut self, g: &Generics, outer: &[Generic]) -> Vec<Generic> {
        let mut names = outer.to_vec();
        for p in &g.params {
            if let Some(t) = p.const_ty.as_ref().filter(|t| number(t).is_none()) {
                let d =
                    Diagnostic::error("E0201", t.span, "a constant parameter is a whole number")
                        .help("write its type, such as `usize`");
                self.diags.push(d);
            }
            if names.iter().any(|n| n.name == p.name.name) {
                let message = format!("the type parameter `{}` is declared twice", p.name.name);
                self.error("E0102", p.name.span, message);
            }
            names.push(generic(p));
        }
        names
    }

    fn no_defaults(&mut self, g: &Generics) {
        if let Some(GenericArg::Type(d)) = g.params.iter().find_map(|p| p.default.as_ref()) {
            self.error("E0002", d.span, "only the parameters of a trait can have defaults");
        }
    }

    fn declare_item(&mut self, module: ModId, item: &'a Item) {
        let vis = item.vis;
        let caps = self.attrs(item);
        match &item.kind {
            ItemKind::Fn(f) => {
                let id = self.add_fn(module, f, vis, &[], None);
                self.add(module, Ns::Value, &f.name, vis, Def::Fn(id));
            }
            ItemKind::Struct(s) => {
                let caps = caps.iter().map(|c| c.0).collect();
                let id = self.add_adt(module, item, &s.name, caps);
                self.adts[id].generics = self.names_only(&s.generics);
                (self.adts[id].linear, self.adts[id].invariants) = (s.linear, &s.invariants);
                self.add(module, Ns::Type, &s.name, vis, Def::Adt(id));
                if !matches!(s.fields, Fields::Named(_)) {
                    self.add(module, Ns::Value, &s.name, vis, Def::Variant(id, 0));
                }
            }
            ItemKind::Enum(e) => {
                let id = self.adts.len();
                // The names are needed to resolve paths before the fields have types.
                let variants = e
                    .variants
                    .iter()
                    .map(|v| VariantDef {
                        name: v.name.name.clone(),
                        shape: shape(&v.fields),
                        fields: Vec::new(),
                    })
                    .collect();
                self.adts.push(AdtDef {
                    name: e.name.name.clone(),
                    is_enum: true,
                    generics: self.names_only(&e.generics),
                    preds: Vec::new(),
                    caps: caps.iter().map(|c| c.0).collect(),
                    variants,
                    values: Vec::new(),
                    module,
                    linear: false,
                    invariants: &[],
                    span: e.name.span,
                    invariant: None,
                    refined: Vec::new(),
                    item,
                });
                self.headers.push(Header::Adt(id));
                self.add(module, Ns::Type, &e.name, vis, Def::Adt(id));
            }
            ItemKind::TypeAlias(t) => {
                if let Some(e) = &t.refinement {
                    if !t.generics.params.is_empty() {
                        self.error("E0002", e.span, "a refined type cannot have type parameters");
                    }
                }
                self.generics(&t.generics, &[]);
                self.no_defaults(&t.generics);
                if let Some(b) = t.generics.params.iter().flat_map(|p| &p.bounds).next() {
                    self.error("E0002", b.span, "an alias cannot have bounds");
                }
                self.aliases.push(AliasDef { ast: t, module, busy: false });
                self.add(module, Ns::Type, &t.name, vis, Def::Alias(self.aliases.len() - 1));
                if t.ty.is_none() {
                    self.error("E0002", t.name.span, "a type alias needs `= type`");
                }
            }
            ItemKind::Const(c) => {
                let id = self.add_const(module, c, vis, None);
                self.add(module, Ns::Value, &c.name, vis, Def::Const(id));
            }
            ItemKind::Mod(m) => {
                let id = self.add_module(module, false);
                self.add(module, Ns::Type, &m.name, vis, Def::Mod(id));
                self.declare(id, m.items.as_deref().unwrap_or(&[]));
            }
            ItemKind::Use(tree) => {
                let visible = self.visible(vis, module);
                self.add_use(module, tree, &Vec::new(), tree.path.global, visible);
            }
            ItemKind::Impl(i) => {
                self.headers.push(Header::Impl(i, module, None));
            }
            ItemKind::Static(c) => {
                let id = self.add_const(module, c, vis, None);
                self.consts[id].is_static = true;
                self.add(module, Ns::Value, &c.name, vis, Def::Const(id));
            }
            ItemKind::Trait(t) => {
                let id = self.add_trait(module, t);
                self.add(module, Ns::Type, &t.name, vis, Def::Trait(id));
            }
            ItemKind::Extern(e) => {
                if !matches!(&e.abi.kind, LitKind::Str(s) if s == "C") {
                    self.error("E0002", e.abi.span, "only `extern \"C\"` is known");
                }
                for item in &e.fns {
                    let ItemKind::Fn(f) = &item.kind else {
                        self.error("E0002", item.span, "only functions can be declared here");
                        continue;
                    };
                    self.foreign_fn(module, item, f);
                }
            }
            ItemKind::Service(s) => self.declare_service(module, item, s),
            ItemKind::Layer(l) => self.declare_layer(module, item, l),
            ItemKind::Test(t) => {
                // Those of other packages are not about this program.
                if self.is_own(module) {
                    self.tests.push((module, t));
                }
            }
        }
    }

    /// Adds a struct without fields. Its header fills them in.
    pub fn add_adt(
        &mut self,
        module: ModId,
        item: &'a Item,
        name: &Ident,
        caps: Vec<Cap>,
    ) -> AdtId {
        self.adts.push(AdtDef {
            name: name.name.clone(),
            is_enum: false,
            generics: Vec::new(),
            preds: Vec::new(),
            caps,
            variants: Vec::new(),
            values: Vec::new(),
            module,
            linear: false,
            invariants: &[],
            span: name.span,
            invariant: None,
            refined: Vec::new(),
            item,
        });
        self.headers.push(Header::Adt(self.adts.len() - 1));
        self.adts.len() - 1
    }

    pub fn add_trait(&mut self, module: ModId, t: &'a TraitItem) -> TraitId {
        let generics = self.generics(&t.generics, &[Generic::of_type("Self")]);
        self.traits.push(TraitDef {
            name: t.name.name.clone(),
            module,
            ast: t,
            generics,
            supers: Vec::new(),
            assoc: Vec::new(),
            fns: HashMap::new(),
            consts: HashMap::new(),
        });
        self.headers.push(Header::Trait(self.traits.len() - 1));
        self.traits.len() - 1
    }

    fn names_only(&self, g: &Generics) -> Vec<Generic> {
        g.params.iter().map(generic).collect()
    }

    fn add_use(
        &mut self,
        module: ModId,
        tree: &'a UseTree,
        prefix: &[&'a Ident],
        global: bool,
        visible: Visible,
    ) {
        let mut path = prefix.to_vec();
        path.extend(tree.path.segments.iter().map(|s| &s.ident));
        let name = match &tree.kind {
            UseKind::List(trees) => {
                for t in trees {
                    self.add_use(module, t, &path, global, visible);
                }
                return;
            }
            UseKind::Glob => None,
            UseKind::Name(Some(n)) => Some(n),
            UseKind::Name(None) => {
                // `use a::{self}` names `a` itself.
                if path.len() > 1 && path[path.len() - 1].name == "self" {
                    path.pop();
                }
                Some(path[path.len() - 1])
            }
        };
        self.mods[module].uses.push(Use { global, path, name, visible });
    }

    fn check_uses(&mut self, first: ModId) {
        for m in first..self.mods.len() {
            let uses = self.mods[m].uses.clone();
            for (i, u) in uses.iter().enumerate() {
                let names: Vec<&str> = u.path.iter().map(|i| i.name.as_str()).collect();
                if self.notes.is_some() && names.last().is_some_and(|n| marked(n)) {
                    self.choose(m, &names, Vec::new());
                }
                if self.notes.is_some() {
                    for (k, part) in u.path.iter().enumerate() {
                        for ns in [Ns::Type, Ns::Value] {
                            let to = &names[..k + 1];
                            let found = self.resolve_from(m, to, u.global, ns, &mut Vec::new());
                            if let Ok((def, n)) = found
                                && n == to.len()
                            {
                                self.note_def(part.span, def);
                            }
                        }
                    }
                }
                if let Some(name) = u.name {
                    let twice = uses[..i].iter().find(|o| {
                        o.name.is_some_and(|n| n.name == name.name)
                            && [Ns::Type, Ns::Value].iter().any(|&ns| {
                                let found = |u: &Use| self.follow(m, u, ns, &mut Vec::new());
                                found(o).is_ok() && found(u).is_ok()
                            })
                    });
                    if let Some(first) = twice {
                        let message = format!("`{}` is imported twice", name.name);
                        let d = Diagnostic::error("E0102", name.span, message)
                            .see(first.name.unwrap().span, "first imported here");
                        self.diags.push(d);
                    }
                    for ns in [Ns::Type, Ns::Value] {
                        let item = self.mods[m].items.get(&(ns, name.name.clone()));
                        if let Some((_, _, span)) = item
                            && self.follow(m, u, ns, &mut Vec::new()).is_ok()
                        {
                            let message = format!("`{}` is defined twice", name.name);
                            let d = Diagnostic::error("E0102", name.span, message)
                                .see(*span, "also defined here");
                            self.diags.push(d);
                            break;
                        }
                    }
                }
                let a = self.follow(m, u, Ns::Type, &mut Vec::new());
                let b = self.follow(m, u, Ns::Value, &mut Vec::new());
                let error = match (a, b) {
                    (Err(PathError::Private(i)), Err(_)) | (Err(_), Err(PathError::Private(i))) => {
                        PathError::Private(i)
                    }
                    (Err(PathError::Missing(i)), Err(PathError::Missing(j))) => {
                        PathError::Missing(i.max(j))
                    }
                    _ => continue,
                };
                self.path_error(&error, &u.path);
            }
        }
    }

    pub fn path_error(&mut self, error: &PathError, path: &[&Ident]) {
        let (code, i, what) = match error {
            PathError::Missing(i) => ("E0101", *i, "is not found"),
            PathError::Private(i) => ("E0103", *i, "is private"),
        };
        let name = path[i.min(path.len() - 1)];
        let place = match i {
            0 => String::new(),
            _ => format!(" in `{}`", path[i - 1].name),
        };
        let mut d = Diagnostic::error(code, name.span, format!("`{}` {what}{place}", name.name));
        if let PathError::Private(_) = error {
            let from = crate::choices::in_std(&name.name).next();
            d = d.help(match from.filter(|_| path[0].name == "std") {
                Some(m) => format!("it comes from `std::{m}`"),
                None => "mark it `pub` to use it from here".to_string(),
            });
        }
        // Whoever knows more names adds what they suggest.
        if let PathError::Missing(0) = error
            && let Some(text) = self.suggest(&name.name, &[])
        {
            d = d.help(text);
        }
        self.diags.push(d);
    }

    /// The paths of the program's own items with this name.
    pub fn own_paths(&self, name: &str) -> Vec<String> {
        let mut out = Vec::new();
        let mut todo = vec![(ROOT, String::new())];
        while let Some((m, path)) = todo.pop() {
            for ((ns, n), (def, visible, _)) in &self.mods[m].items {
                if !self.can_see(*visible, ROOT) {
                    continue;
                }
                if n == name && m != ROOT && !out.contains(&format!("{path}{n}")) {
                    out.push(format!("{path}{n}"));
                }
                if let (Ns::Type, Def::Mod(inner)) = (ns, def)
                    && self.mods[*inner].parent == Some(m)
                {
                    todo.push((*inner, format!("{path}{n}::")));
                }
            }
        }
        out.sort();
        out
    }

    fn follow(
        &self,
        m: ModId,
        u: &Use,
        ns: Ns,
        seen: &mut Vec<(ModId, Ns, String)>,
    ) -> Result<Def, PathError> {
        let ns = if u.name.is_none() { Ns::Type } else { ns };
        let names: Vec<&str> = u.path.iter().map(|i| i.name.as_str()).collect();
        let (def, used) = self.resolve_from(m, &names, u.global, ns, seen)?;
        if used < names.len() {
            return Err(PathError::Missing(used));
        }
        if u.name.is_none() && !matches!(def, Def::Mod(_) | Def::Adt(_) | Def::Error) {
            return Err(PathError::Missing(used - 1));
        }
        Ok(def)
    }

    /// Looks a name up in one module.
    fn member(
        &self,
        m: ModId,
        name: &str,
        ns: Ns,
        from: ModId,
        seen: &mut Vec<(ModId, Ns, String)>,
    ) -> Option<Result<Def, ()>> {
        if let Some((def, visible, _)) = self.mods[m].items.get(&(ns, name.to_string())) {
            return Some(if self.can_see(*visible, from) { Ok(*def) } else { Err(()) });
        }
        let key = (m, ns, name.to_string());
        if seen.contains(&key) {
            return None;
        }
        seen.push(key);
        let mut hidden = false;
        for u in self.mods[m].uses.iter().filter(|u| u.name.is_some_and(|n| n.name == name)) {
            if let Ok(def) = self.follow(m, u, ns, seen) {
                if self.can_see(u.visible, from) {
                    seen.pop();
                    return Some(Ok(def));
                }
                hidden = true;
            }
        }
        for u in self.mods[m].uses.iter().filter(|u| u.name.is_none()) {
            if !self.can_see(u.visible, from) {
                continue;
            }
            let found = match self.follow(m, u, ns, seen) {
                Ok(Def::Mod(target)) => self.member(target, name, ns, m, seen),
                Ok(Def::Adt(id)) if ns == Ns::Value => self.variant(id, name).map(Ok),
                Ok(Def::Error) => Some(Ok(Def::Error)),
                _ => None,
            };
            if let Some(Ok(def)) = found {
                seen.pop();
                return Some(Ok(def));
            }
        }
        seen.pop();
        hidden.then_some(Err(()))
    }

    fn variant(&self, id: AdtId, name: &str) -> Option<Def> {
        let adt = &self.adts[id];
        if !adt.is_enum {
            return None;
        }
        adt.variants.iter().position(|v| v.name == name).map(|v| Def::Variant(id, v))
    }

    pub fn builtin(name: &str, ns: Ns) -> Option<Def> {
        if ns == Ns::Value {
            return Some(Def::Builtin(match name {
                "host_back" => Builtin::HostBack,
                "host_float" => Builtin::HostFloat,
                "host_text" => Builtin::HostText,
                "host_hash" => Builtin::HostHash,
                "host_seed" => Builtin::HostSeed,
                "host_bits" => Builtin::HostBits,
                "host_end" => Builtin::HostEnd,
                "host_size" => Builtin::HostSize,
                "host_native" => Builtin::HostNative,
                "host_number" => Builtin::HostNumber,
                "host_ends" => Builtin::HostEnds,
                "host_print" => Builtin::Print,
                "host_eprint" => Builtin::Eprint,
                "panic" => Builtin::Panic,
                "assert" => Builtin::Assert,
                "forall" => Builtin::ForAll,
                "exists" => Builtin::Exists,
                "replace" => Builtin::Replace,
                "size_of" => Builtin::SizeOf,
                _ => return None,
            }));
        }
        if let Some(t) = IntTy::from_name(name) {
            return Some(Def::Int(t));
        }
        Some(match name {
            "f32" => Def::Float(32),
            "f64" => Def::Float(64),
            "bool" => Def::Bool,
            "char" => Def::Char,
            "str" => Def::Str,
            "String" => Def::String,
            "Vec" => Def::Vec,
            "Box" => Def::Box,
            "Range" => Def::Range,
            "Items" => Def::Items,
            _ => return None,
        })
    }

    /// The names in a module, and what they stand for.
    pub fn names_in(&self, m: ModId, from: ModId) -> Vec<(String, Def)> {
        let mut out = Vec::new();
        for ((_, name), (def, visible, _)) in &self.mods[m].items {
            if self.can_see(*visible, from) {
                out.push((name.clone(), *def));
            }
        }
        for u in self.mods[m].uses.iter().filter(|u| self.can_see(u.visible, from)) {
            let Some(name) = u.name else { continue };
            for ns in [Ns::Type, Ns::Value] {
                if let Ok(def) = self.follow(m, u, ns, &mut Vec::new()) {
                    out.push((name.name.clone(), def));
                }
            }
        }
        out
    }

    /// The public names of a module, also those that it takes from others.
    pub fn exports(&self, m: ModId) -> Vec<(String, Def)> {
        let mut out: Vec<(String, u8, Def)> = Vec::new();
        self.add_exports(m, &mut out, &mut Vec::new());
        out.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
        out.dedup_by(|a, b| a.0 == b.0 && (a.1 == b.1 || a.2 == b.2));
        out.into_iter().map(|(name, _, def)| (name, def)).collect()
    }

    fn add_exports(&self, m: ModId, out: &mut Vec<(String, u8, Def)>, seen: &mut Vec<ModId>) {
        if seen.contains(&m) {
            return;
        }
        seen.push(m);
        let space = |ns| if ns == Ns::Type { 0 } else { 1 };
        for ((ns, name), (def, visible, _)) in &self.mods[m].items {
            // A struct of a tuple is also the function that makes it.
            let maker = *ns == Ns::Value && matches!(def, Def::Variant(..));
            if visible.is_none() && !maker {
                out.push((name.clone(), space(*ns), *def));
            }
        }
        let names: Vec<_> = self.mods[m].uses.iter().filter(|u| u.visible.is_none()).collect();
        for u in names.iter().filter(|u| u.name.is_some()) {
            for ns in [Ns::Type, Ns::Value] {
                if let Ok(def) = self.follow(m, u, ns, &mut Vec::new())
                    && !(ns == Ns::Value && matches!(def, Def::Adt(_) | Def::Error))
                {
                    let maker = matches!(def, Def::Variant(id, _) if !self.adts[id].is_enum);
                    if !maker {
                        out.push((u.name.unwrap().name.clone(), space(ns), def));
                    }
                }
            }
        }
        for u in names.iter().filter(|u| u.name.is_none()) {
            if let Ok(Def::Mod(inner)) = self.follow(m, u, Ns::Type, &mut Vec::new()) {
                self.add_exports(inner, out, seen);
            }
        }
    }

    /// The file of a module that has one of its own.
    pub fn file_of(&self, m: ModId) -> Option<ahom_syntax::FileId> {
        let first = |m: ModId| {
            self.mods[m]
                .items
                .values()
                .map(|i| i.2)
                .min_by_key(|s| (s.file.0, s.lo))
                .map(|s| s.file)
        };
        first(m).filter(|f| self.mods[m].parent.and_then(first) != Some(*f))
    }

    pub fn service_item(&self, id: usize) -> &'a ahom_syntax::ast::ServiceItem {
        self.services[id].ast
    }

    /// What `use a::*` lines in a module lead to.
    pub fn globs_in(&self, m: ModId, from: ModId) -> Vec<Def> {
        let globs = self.mods[m].uses.iter().filter(|u| u.name.is_none());
        let seen = globs.filter(|u| self.can_see(u.visible, from));
        seen.filter_map(|u| self.follow(m, u, Ns::Type, &mut Vec::new()).ok()).collect()
    }

    /// The module around a block.
    pub fn around(&self, m: ModId) -> Option<ModId> {
        if self.mods[m].block { self.mods[m].parent } else { None }
    }

    /// What a whole path leads to.
    pub fn known_def(&self, m: ModId, path: &[&str]) -> Option<Def> {
        let (def, n) = self.resolve_from(m, path, false, Ns::Type, &mut Vec::new()).ok()?;
        (n == path.len()).then_some(def)
    }

    /// Whether a module comes with the compiler.
    /// The name by which C can call a function.
    pub fn export(&self, id: FnId) -> Option<&String> {
        self.exports.iter().find(|e| e.0 == self.fns[id].span).map(|e| &e.1)
    }

    /// The functions that C can call.
    pub fn exported(&self) -> Vec<FnId> {
        let all = 0..if self.exports.is_empty() { 0 } else { self.fns.len() };
        all.filter(|id| self.export(*id).is_some()).collect()
    }

    pub fn marks(&self, id: FnId) -> tir::Marks {
        self.marks.get(&self.fns[id].span).copied().unwrap_or_default()
    }

    fn home(&self, m: ModId) -> &Home<'a> {
        let root = self.root_of(m);
        self.packages.iter().find(|p| p.root == root).unwrap_or(&self.packages[0])
    }

    /// Whether a module belongs to the program itself or to the library next to it, and not to a
    /// package that it uses.
    pub fn is_own(&self, m: ModId) -> bool {
        let root = self.root_of(m);
        root == ROOT || self.packages.get(1).is_some_and(|p| p.root == root)
    }

    /// Reports what a package does without being allowed to.
    pub fn may(&mut self, m: ModId, right: Right, span: Span) {
        if self.is_std(m) || self.home(m).may[right as usize] {
            return;
        }
        let name = self.home(m).name;
        let (what, word) = match right {
            Right::Unsafe => ("has unsafe code", "unsafe"),
            Right::System => ("reaches the system by itself", "system"),
        };
        let message = format!("the package `{name}` {what}, which is not allowed");
        let d = Diagnostic::error("E0013", span, message).help(format!(
            "write `allow = [\"{word}\"]` for it in ahom.toml if you trust it, in each package on \
             the way to it"
        ));
        self.diags.push(d);
    }

    pub fn is_std(&self, m: ModId) -> bool {
        m == PRELUDE || self.mods[m].parent.is_some_and(|p| self.is_std(p))
    }

    pub fn is_closed(&self, id: AdtId) -> bool {
        let mut fields = self.adts[id].variants.iter().flat_map(|v| &v.fields);
        fields.any(|f| f.visible.is_some_and(|m| self.is_std(m)))
    }

    /// Something in a module of `std`, which can be private there.
    pub fn std_def(&self, module: &str, name: &str) -> Option<Def> {
        let mut m = PRELUDE;
        for name in ["std", module] {
            let Some((Def::Mod(inner), _, _)) = self.mods[m].items.get(&(Ns::Type, name.into()))
            else {
                return None;
            };
            m = *inner;
        }
        let find = |ns| self.mods[m].items.get(&(ns, name.into())).map(|i| i.0);
        find(Ns::Value).or_else(|| find(Ns::Type))
    }

    pub fn resolve(&self, m: ModId, path: &Path, ns: Ns) -> Resolved {
        let names: Vec<&str> = path.segments.iter().map(|s| s.ident.name.as_str()).collect();
        let found = self.resolve_from(m, &names, path.global, ns, &mut Vec::new());
        if self.notes.is_some() && names.last().is_some_and(|n| marked(n)) {
            self.choose(m, &names, Vec::new());
        }
        if self.notes.is_some()
            && let Ok((def, n)) = found
        {
            self.note_def(path.segments[n - 1].ident.span, def);
            // The enum before a variant.
            if let Def::Variant(id, _) = def
                && n > 1
            {
                self.note_def(path.segments[n - 2].ident.span, Def::Adt(id));
            }
        }
        found
    }

    pub fn variant_span(&self, id: AdtId, v: usize) -> Span {
        match &self.adts[id].item.kind {
            ItemKind::Enum(e) => e.variants[v].name.span,
            _ => self.adts[id].span,
        }
    }

    /// Whether a module, or a block in it, can use a trait by its plain name.
    pub fn has_in_scope(&self, m: ModId, id: TraitId) -> bool {
        let name = self.traits[id].name.as_str();
        self.resolve_from(m, &[name], false, Ns::Type, &mut Vec::new()).ok()
            == Some((Def::Trait(id), 1))
    }

    fn resolve_from(
        &self,
        m: ModId,
        path: &[&str],
        global: bool,
        ns: Ns,
        seen: &mut Vec<(ModId, Ns, String)>,
    ) -> Resolved {
        let ns_at = |i: usize| if i + 1 == path.len() { ns } else { Ns::Type };
        let mut i = 0;
        let mut at = self.real(m);
        let mut def = None;
        let package = || self.home(m).uses.get(path[0]).map(|p| Def::Mod(*p));
        if global {
            // `::std` works even if something else has the name.
            let std = || self.mods[PRELUDE].items.get(&(Ns::Type, "std".into())).map(|i| i.0);
            let std = if path[0] == "std" { std() } else { None };
            def = package().or(std);
            if def.is_none() {
                return Err(PathError::Missing(0));
            }
            i = 1;
        }
        while i < path.len() && !global {
            match path[i] {
                "crate" if i == 0 => at = self.root_of(m),
                "self" if i == 0 => {}
                "super" if i == 0 || def == Some(Def::Mod(at)) && path[i - 1] == "super" => {
                    at = self.mods[at].parent.map(|p| self.real(p)).ok_or(PathError::Missing(i))?
                }
                _ => break,
            }
            def = Some(Def::Mod(at));
            i += 1;
        }
        if def.is_none() {
            let mut scope = Some(m);
            let mut hidden = false;
            while let Some(s) = scope {
                match self.member(s, path[0], ns_at(0), m, seen) {
                    Some(Ok(d)) => {
                        def = Some(d);
                        break;
                    }
                    Some(Err(())) => hidden = true,
                    None => {}
                }
                scope = if self.mods[s].block { self.mods[s].parent } else { None };
            }
            let found = def
                .or_else(package)
                .or_else(|| self.member(PRELUDE, path[0], ns_at(0), PRELUDE, seen)?.ok())
                .or_else(|| Self::builtin(path[0], ns_at(0)));
            def = match found {
                Some(d) => Some(d),
                None if hidden => return Err(PathError::Private(0)),
                None => return Err(PathError::Missing(0)),
            };
            i = 1;
        }
        let mut def = def.unwrap();
        while i < path.len() {
            def = match def {
                Def::Mod(t) => match self.member(t, path[i], ns_at(i), m, seen) {
                    Some(Ok(d)) => d,
                    Some(Err(())) => return Err(PathError::Private(i)),
                    None => return Err(PathError::Missing(i)),
                },
                Def::Adt(id) if i + 1 == path.len() => match self.variant(id, path[i]) {
                    Some(v) => v,
                    None => return Ok((def, i)),
                },
                Def::Error => return Ok((Def::Error, path.len())),
                _ => return Ok((def, i)),
            };
            i += 1;
        }
        Ok((def, i))
    }

    // Headers

    pub fn add_fn(
        &mut self,
        module: ModId,
        ast: &'a FnItem,
        vis: Vis,
        outer: &[Generic],
        self_ty: Option<Ty>,
    ) -> FnId {
        let generics = self.generics(&ast.generics, outer);
        let visible = self.visible(vis, module);
        self.fns.push(FnDef {
            name: ast.name.name.clone(),
            module,
            ast,
            generics,
            foreign: None,
            outer_preds: Vec::new(),
            preds: Vec::new(),
            assoc: HashMap::new(),
            in_trait: None,
            unnamed: 0,
            opaque: Vec::new(),
            hidden: None,
            self_ty,
            self_kind: None,
            params: Vec::new(),
            ret: Ty::Error,
            fails: Vec::new(),
            needs: Vec::new(),
            visible,
            span: ast.name.span,
            derived: None,
            layer: None,
            out: None,
            uses: Vec::new(),
            contract: None,
            refined: Vec::new(),
        });
        self.headers.push(Header::Fn(self.fns.len() - 1));
        self.fns.len() - 1
    }

    pub fn add_const(
        &mut self,
        module: ModId,
        ast: &'a ConstItem,
        vis: Vis,
        self_ty: Option<Ty>,
    ) -> ConstId {
        let visible = self.visible(vis, module);
        self.consts.push(ConstDef {
            ast,
            module,
            generics: Vec::new(),
            preds: Vec::new(),
            assoc: HashMap::new(),
            in_trait: None,
            self_ty,
            ty: Ty::Error,
            visible,
            is_static: false,
            uses: Vec::new(),
            out: None,
        });
        self.headers.push(Header::Const(self.consts.len() - 1));
        self.consts.len() - 1
    }

    /// Finds the traits that types asked for, and writes out their code.
    fn derive(&mut self) {
        for (id, path) in std::mem::take(&mut self.derives) {
            let names: Vec<&Ident> = path.segments.iter().map(|s| &s.ident).collect();
            let name = &names[names.len() - 1].name;
            let of = match self.resolve(self.adts[id].module, &path, Ns::Type) {
                Ok((Def::Trait(t), n)) if n == names.len() => t,
                Ok((Def::Error, _)) => continue,
                _ => {
                    let message = format!("nothing named `{name}` can be derived");
                    let d = Diagnostic::error("E0101", path.span, message).help(
                        "`Copy`, `Clone`, `Eq`, `Ord` and `Debug` can, and traits with a `derive` block",
                    );
                    self.diags.push(d);
                    continue;
                }
            };
            let (ast, module) = (self.traits[of].ast, self.traits[of].module);
            let Some(code) = &ast.derive else {
                let message = format!("`{name}` does not say how it can be derived");
                let d = Diagnostic::error("E0101", path.span, message)
                    .help("add a `derive { .. }` block to the trait, or write the `impl`");
                self.diags.push(d);
                continue;
            };
            let made = derive::expand(self.adts[id].item, id, ast, &code.members, path.span);
            if !made.diags.is_empty() {
                let span = self.adts[id].span;
                let diags = made.diags.into_iter().map(|d| d.see(span, "derived for this type"));
                self.diags.extend(diags);
                continue;
            }
            let kind = ItemKind::Impl(made.made);
            let made = Item { attrs: Vec::new(), vis: Vis::Private, kind, span: path.span };
            let ItemKind::Impl(made) = &self.arena.add(made).kind else { unreachable!() };
            self.headers.push(Header::Impl(made, module, None));
        }
    }

    /// Says for which type the code was written that new messages are about.
    fn explain(diags: &mut [Diagnostic], derived: Option<Span>) {
        for d in diags.iter_mut().filter(|_| derived.is_some()) {
            d.notes.push((derived, "derived for this type".into()));
        }
    }

    fn headers(&mut self) {
        self.derive();
        self.connect_layers();
        let mut adts = Vec::new();
        let first_impl = self.trait_impls.len();
        // Bounds on one trait can come from another, so all of those are read before the rest.
        let mut todo = std::mem::take(&mut self.headers);
        todo.sort_by_key(|h| !matches!(h, Header::Trait(_)));
        for h in &todo {
            if let Header::Trait(id) = h {
                self.trait_supers(*id);
            }
        }
        while !todo.is_empty() {
            for h in todo {
                match h {
                    Header::Adt(id) => {
                        self.adt_header(id);
                        adts.push(id);
                    }
                    Header::Trait(id) => self.trait_header(id),
                    Header::Fn(id) => self.fn_header(id),
                    Header::Const(id) => {
                        let def = &self.consts[id];
                        let (ast, module) = (def.ast, def.module);
                        if ast.value.is_none() && def.in_trait.is_none() {
                            self.error("E0002", ast.name.span, "a constant needs `= value`");
                        }
                        let def = &self.consts[id];
                        let (generics, assoc) = (def.generics.clone(), def.assoc.clone());
                        let self_ty = def.self_ty.clone();
                        let mut scope = TyScope::new(module, &generics);
                        scope.self_ty = self_ty.as_ref();
                        scope.preds = def.preds.clone();
                        scope.assoc = Some(&assoc);
                        self.consts[id].ty = self.ty(&ast.ty, &mut scope);
                    }
                    Header::Impl(i, module, layer) => self.impl_header(i, module, layer),
                }
            }
            todo = std::mem::take(&mut self.headers);
        }
        for id in adts {
            self.adt_checks(id);
        }
        self.check_dyns();
        for i in first_impl..self.trait_impls.len() {
            let before = self.diags.len();
            self.check_impl(i);
            if let Ty::Adt(id, _) = self.trait_impls[i].ty
                && self.layers.iter().any(|l| l.adt == id)
            {
                for d in &mut self.diags[before..] {
                    d.message = d
                        .message
                        .replace("the trait", "the service")
                        .replace("this `impl` of", "this layer of");
                }
            }
        }
    }

    /// The numbers of the variants. Those without one follow the variant before.
    fn variant_values(&mut self, e: &EnumItem, module: ModId) -> Vec<i128> {
        let mut out: Vec<i128> = Vec::new();
        for v in &e.variants {
            let mut value = out.last().map_or(0, |v| v.saturating_add(1));
            if let Some(given) = &v.value {
                if e.variants.iter().any(|v| !matches!(v.fields, Fields::Unit)) {
                    let message = "only an enum without fields can have numbers";
                    self.error("E0204", given.span, message);
                    return Vec::new();
                }
                match self.const_value(given, None, module, &[]) {
                    Some(Val::Int(v, _)) => value = v,
                    Some(_) => self.error("E0201", given.span, "a whole number belongs here"),
                    None => {}
                }
            }
            if let Some(same) = out.iter().position(|x| *x == value) {
                let (name, other) = (&v.name.name, &e.variants[same].name);
                let message = format!("`{name}` has the same number as `{}`: {value}", other.name);
                let d = Diagnostic::error("E0102", v.name.span, message).see(other.span, "here");
                self.diags.push(d);
            }
            out.push(value);
        }
        out
    }

    fn adt_header(&mut self, id: AdtId) {
        let item = self.adts[id].item;
        if let ItemKind::Layer(_) = item.kind {
            return self.layer_header(id);
        }
        let module = self.adts[id].module;
        let variants: Vec<(&'a Ident, &'a Fields)> = match &item.kind {
            ItemKind::Struct(s) => {
                self.generics(&s.generics, &[]);
                vec![(&s.name, &s.fields)]
            }
            ItemKind::Enum(e) => {
                self.generics(&e.generics, &[]);
                self.adts[id].values = self.variant_values(e, module);
                e.variants.iter().map(|v| (&v.name, &v.fields)).collect()
            }
            _ => unreachable!(),
        };
        let generics = self.adts[id].generics.clone();
        let self_ty = self.self_type(id);
        let g = match &item.kind {
            ItemKind::Struct(s) => &s.generics,
            ItemKind::Enum(e) => &e.generics,
            _ => unreachable!(),
        };
        self.no_defaults(g);
        let mut scope = TyScope::new(module, &generics);
        self.preds(g, 0, &mut scope);
        let preds = scope.preds;
        let mut out: Vec<VariantDef> = Vec::new();
        for (name, fields) in variants {
            if out.iter().any(|v| v.name == name.name) {
                self.error("E0102", name.span, format!("`{}` is defined twice", name.name));
            }
            let list = match fields {
                Fields::Unit => &[][..],
                Fields::Tuple(fs) | Fields::Named(fs) => fs,
            };
            let mut defs: Vec<FieldDef> = Vec::new();
            for f in list {
                if defs.iter().any(|d| d.name == f.name.name) {
                    let message = format!("the field `{}` is defined twice", f.name.name);
                    self.error("E0102", f.name.span, message);
                }
                let mut scope = TyScope::new(module, &generics);
                scope.self_ty = Some(&self_ty);
                scope.preds = preds.clone();
                let is_struct = matches!(item.kind, ItemKind::Struct(_));
                let ty = if is_struct {
                    let (ty, met) = self.refined_ty(&f.ty, &mut scope);
                    self.adts[id].refined.extend(met.into_iter().map(|a| (defs.len(), a)));
                    ty
                } else {
                    self.ty(&f.ty, &mut scope)
                };
                let is_enum = self.adts[id].is_enum;
                let visible = if is_enum { None } else { self.visible(f.vis, module) };
                let (name, name_span) = (f.name.name.clone(), f.name.span);
                defs.push(FieldDef { name, ty, visible, span: f.ty.span, name_span });
            }
            out.push(VariantDef { name: name.name.clone(), shape: shape(fields), fields: defs });
        }
        self.adts[id].variants = out;
        self.shapes = None;
        self.adts[id].preds = preds;
    }

    fn self_type(&self, id: AdtId) -> Ty {
        let args = self.adts[id].generics.iter().enumerate().map(|(i, g)| g.param(i));
        Ty::Adt(id, args.collect())
    }

    fn adt_checks(&mut self, id: AdtId) {
        self.check_linear_fields(id);
        let adt = &self.adts[id];
        let name = adt.name.clone();
        let mut diags = Vec::new();
        let contains = |outer: AdtId, inner: AdtId| {
            let mut fields = self.adts[outer].variants.iter().flat_map(|v| &v.fields);
            fields.any(|f| self.holds(&f.ty, inner, &mut Vec::new()))
        };
        // A cycle is reported once, at its first type.
        let known = (0..id).any(|first| contains(first, id) && contains(id, first));
        for f in adt.variants.iter().flat_map(|v| &v.fields).filter(|_| !known) {
            if self.holds(&f.ty, id, &mut Vec::new()) {
                let message = format!("`{name}` contains itself, so it has no finite size");
                let d = Diagnostic::error("E0206", f.span, message)
                    .help(format!("put it behind a pointer, as in `Box<{name}>`"));
                diags.push(d);
                break;
            }
        }
        for &cap in &adt.caps {
            for need in match cap {
                Cap::Copy => &[Cap::Clone][..],
                Cap::Ord => &[Cap::Eq],
                _ => &[],
            } {
                if !adt.caps.contains(need) {
                    let message = format!("`{}` needs `{}` as well", cap.name(), need.name());
                    let span = adt.item.attrs[0].span;
                    diags.push(
                        Diagnostic::error("E0205", span, message)
                            .help(format!("add `{}` to the `derive`", need.name())),
                    );
                }
            }
            for f in adt.variants.iter().flat_map(|v| &v.fields) {
                if !self.has(&f.ty, cap, true) {
                    let message = format!(
                        "`{name}` cannot have `{}`, because `{}` does not",
                        cap.name(),
                        self.show(&f.ty)
                    );
                    diags.push(Diagnostic::error("E0205", f.span, message));
                }
            }
        }
        self.diags.extend(diags);
    }

    /// Whether a value of type `ty` directly contains one of `target`.
    fn holds(&self, ty: &Ty, target: AdtId, seen: &mut Vec<AdtId>) -> bool {
        match ty {
            Ty::Tuple(ts) => ts.iter().any(|t| self.holds(t, target, seen)),
            Ty::Array(t, _) | Ty::Range(t) => self.holds(t, target, seen),
            Ty::Adt(id, _) if *id == target => true,
            Ty::Adt(id, args) => {
                if seen.contains(id) {
                    return false;
                }
                seen.push(*id);
                let found = self.adts[*id]
                    .variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .any(|f| self.holds(&f.ty.subst(args), target, seen));
                seen.pop();
                found
            }
            _ => false,
        }
    }

    /// `params` is the answer for type parameters.
    pub fn has(&self, ty: &Ty, cap: Cap, params: bool) -> bool {
        match ty {
            Ty::Int(_) | Ty::Float(_) | Ty::Bool | Ty::Char | Ty::Never | Ty::Error => true,
            Ty::Num(_) => true,
            Ty::Infer(_) => true,
            Ty::Str => !matches!(cap, Cap::Copy | Cap::Clone),
            Ty::Fn(..) => matches!(cap, Cap::Copy | Cap::Clone),
            Ty::Ptr(..) => cap != Cap::Display,
            Ty::Closure(id, args) => {
                let c = &self.closures[*id];
                matches!(cap, Cap::Copy | Cap::Clone)
                    && !c.changes
                    && c.keeps.iter().all(|t| self.has(&t.subst(args), cap, params))
            }
            Ty::Opaque(..) => self.own_bounds(ty).iter().any(|p| p.tr.id == cap as usize),
            Ty::Dyn(..) => {
                matches!(cap, Cap::Debug | Cap::Display)
                    && self.own_bounds(ty).iter().any(|p| p.tr.id == cap as usize)
            }
            Ty::Assoc(..) if params => true,
            Ty::Assoc(..) => self.env.iter().any(|p| p.ty == *ty && p.tr.id == cap as usize),
            Ty::String => cap != Cap::Copy,
            Ty::Tuple(ts) => cap != Cap::Display && ts.iter().all(|t| self.has(t, cap, params)),
            Ty::Array(t, _) => cap != Cap::Display && self.has(t, cap, params),
            Ty::Vec(t) => !matches!(cap, Cap::Display | Cap::Copy) && self.has(t, cap, params),
            Ty::Slice(t) => {
                matches!(cap, Cap::Eq | Cap::Ord | Cap::Debug) && self.has(t, cap, params)
            }
            Ty::Box(t) => cap != Cap::Copy && self.has(t, cap, params),
            Ty::Range(_) => matches!(cap, Cap::Clone | Cap::Debug | Cap::Eq),
            Ty::Iter(t) => cap == Cap::Clone && self.has(t, cap, params),
            Ty::Ref(false, _) if matches!(cap, Cap::Copy | Cap::Clone) => true,
            Ty::Ref(true, _) if matches!(cap, Cap::Copy | Cap::Clone) => false,
            Ty::Ref(_, t) => self.has(t, cap, params),
            Ty::Adt(id, args) => {
                let derived = self.adts[*id].caps.contains(&cap)
                    && self.adts[*id]
                        .generics
                        .iter()
                        .zip(args)
                        .all(|(g, t)| g.of.is_some() || self.has(t, cap, params));
                derived || self.has_impl(ty, cap)
            }
            Ty::Param(..) => {
                params || self.env.iter().any(|p| p.ty == *ty && p.tr.id == cap as usize)
            }
        }
    }

    /// Whether a struct or enum gets a trait by an `impl` instead of by `derive`.
    fn has_impl(&self, ty: &Ty, cap: Cap) -> bool {
        self.trait_impls.iter().any(|i| {
            i.of_trait.as_ref().is_some_and(|t| t.id == cap as usize)
                && overlaps(&i.ty, ty)
                && matches!(self.solve_impls(ty, &cap.tr()), Answer::Yes(Source::Impl(..)))
        })
    }

    fn fn_header(&mut self, id: FnId) {
        let ast = self.fns[id].ast;
        let (module, generics) = (self.fns[id].module, self.fns[id].generics.clone());
        let self_ty = self.fns[id].self_ty.clone();
        if ast.is_const && ast.is_unsafe {
            self.error("E0411", ast.name.span, "a `const fn` cannot be unsafe");
        }
        for o in &ast.origin {
            let known = ast.params.iter().any(|p| match &p.kind {
                ParamKind::Typed(pat, _) => self.source(pat.span) == o.name,
                _ => o.name == "self",
            });
            if !known {
                let message = format!("there is no parameter `{}`", o.name);
                self.error("E0101", o.span, message);
            }
        }
        if ast.body.is_none() && self.fns[id].in_trait.is_none() && self.fns[id].foreign.is_none() {
            self.error("E0002", ast.name.span, "this function needs a body");
        }
        self.no_defaults(&ast.generics);
        let assoc = self.fns[id].assoc.clone();
        let mut scope = TyScope::new(module, &generics);
        scope.self_ty = self_ty.as_ref();
        scope.preds = self.fns[id].outer_preds.clone();
        scope.assoc = Some(&assoc);
        let outer = scope.preds.len();
        self.preds(&ast.generics, generics.len() - ast.generics.params.len(), &mut scope);
        scope.unnamed = Some(Vec::new());
        let mut params = Vec::new();
        let mut kind = None;
        let mut refined = Vec::new();
        for (i, p) in ast.params.iter().enumerate() {
            let (k, ty) = match &p.kind {
                ParamKind::Typed(_, t) => {
                    let (ty, met) = self.refined_ty(t, &mut scope);
                    params.push(ty);
                    refined.extend(met.into_iter().map(|a| (Some(i), a)));
                    self.sized(&params[i], t.span);
                    continue;
                }
                ParamKind::SelfValue { .. } => (SelfKind::Value, self_ty.clone()),
                ParamKind::SelfRef { mutable } => (
                    SelfKind::Ref(*mutable),
                    self_ty.clone().map(|t| Ty::Ref(*mutable, Box::new(t))),
                ),
            };
            if ty.is_none() || i > 0 {
                self.error("E0002", p.span, "`self` can only be the first parameter of a method");
            }
            kind = Some(k);
            params.push(ty.unwrap_or(Ty::Error));
        }
        let unnamed = scope.unnamed.take().unwrap();
        let preds = scope.preds;
        self.fns[id].preds = preds[outer..].to_vec();
        self.fns[id].unnamed = unnamed.len();
        self.fns[id].generics.extend(unnamed.iter().map(|n| Generic::of_type(n)));
        let generics = self.fns[id].generics.clone();
        let mut scope = TyScope::new(module, &generics);
        scope.self_ty = self_ty.as_ref();
        scope.preds = preds;
        scope.assoc = Some(&assoc);
        scope.result_of = Some(id);
        let ret = match &ast.ret {
            Some(t) => {
                let (ty, met) = self.refined_ty(t, &mut scope);
                refined.extend(met.into_iter().map(|a| (None, a)));
                self.sized(&ty, t.span);
                ty
            }
            None => Ty::unit(),
        };
        let mut fails = Vec::new();
        for c in &ast.clauses {
            match &c.kind {
                ClauseKind::Fails(ts) => {
                    for t in ts {
                        let ty = self.ty(t, &mut scope);
                        self.sized(&ty, t.span);
                        if ty == Ty::Never || fails.contains(&ty) {
                            let message = format!("`{}` does not belong here", self.show(&ty));
                            self.error("E0502", t.span, message);
                        } else if ty != Ty::Error {
                            fails.push(ty);
                        }
                    }
                    if ast.is_const || self.fns[id].foreign.is_some() {
                        let message = "a `const fn` or a function of C cannot fail this way";
                        self.error("E0502", c.span, message);
                        fails.clear();
                    }
                    if fails.len() > crate::fail::MOST {
                        let most = crate::fail::MOST;
                        let message = format!("a function can fail in at most {most} ways");
                        let d = Diagnostic::error("E0502", c.span, message)
                            .help("an enum can hold several of them");
                        self.diags.push(d);
                        fails.truncate(most);
                    }
                }
                _ => {}
            }
        }
        let is_main = module == ROOT && ast.name.name == "main" && self_ty.is_none();
        let ret = if fails.is_empty() || is_main { ret } else { crate::fail::tried(ret, &fails) };
        let needs = self.needs(&ast.clauses, module);
        if is_main && needs.iter().any(|n| self.host_layer(*n).is_none()) {
            let d = Diagnostic::error("E0501", ast.name.span, "nobody can provide this to `main`")
                .help("`provide { .. } { .. }` inside of it does");
            self.diags.push(d);
        }
        if ast.is_const && !needs.is_empty() {
            self.error("E0411", ast.name.span, "a `const fn` cannot use services");
        }
        for n in needs.iter().filter(|_| !is_main) {
            params.push(self.service_ty(*n));
        }
        let f = &mut self.fns[id];
        (f.params, f.ret, f.needs, f.self_kind) = (params, ret, needs, kind);
        f.fails = fails;
        f.refined = refined;
        if f.foreign.is_some() || self.export(id).is_some() {
            self.check_foreign(id);
        }
    }

    fn impl_header(&mut self, i: &'a ImplItem, module: ModId, layer: Option<usize>) {
        if i.is_unsafe {
            self.error("E0410", i.ty.span, "no trait is unsafe, so no `impl` has to be");
        }
        let generics = self.generics(&i.generics, &[]);
        self.no_defaults(&i.generics);
        let mut scope = TyScope::new(module, &generics);
        let ty = self.ty(&i.ty, &mut scope);
        self.preds(&i.generics, 0, &mut scope);
        if let Ty::Adt(id, args) = &ty {
            // What the type asks of its arguments holds for every value of it.
            scope.preds.extend(self.adts[*id].preds.iter().map(|p| p.subst(args)));
        }
        let of_trait = match &i.of_trait {
            Some(t) => match self.bound(&ty, t, &mut scope) {
                Some(p) => {
                    if let Some((n, _)) = p.assoc.first() {
                        let message = format!("set `{n}` inside the `impl`, as `type {n} = ..;`");
                        self.error("E0002", t.span, message);
                    }
                    Some(p.tr)
                }
                None => return,
            },
            None => None,
        };
        let adt = match ty {
            Ty::Adt(adt, _) => adt,
            Ty::Error => return,
            _ if of_trait.is_some() => 0,
            _ if self.is_std(module) => home(&ty).expect("a type that has methods"),
            _ => {
                let d = Diagnostic::error(
                    "E0207",
                    i.ty.span,
                    format!("methods cannot be added to `{}`", self.show(&ty)),
                )
                .help("write a trait, and implement it for this type");
                self.diags.push(d);
                return;
            }
        };
        for (n, g) in generics.iter().enumerate() {
            let is_it = |t: &Ty| matches!(t, Ty::Param(i, _) if *i == n);
            let in_trait = of_trait.iter().flat_map(|t| &t.args).any(|t| t.any(is_it));
            if !ty.any(is_it) && !in_trait {
                let span = i.generics.params[n].name.span;
                let message = format!("`{}` does not appear in `{}`", g.name, self.show(&ty));
                self.error("E0202", span, message);
            }
        }
        // Later members can use these, so they come first.
        let mut assoc = HashMap::new();
        for m in &i.members {
            let ItemKind::TypeAlias(t) = &m.kind else { continue };
            scope.self_ty = Some(&ty);
            let known = of_trait.as_ref().is_some_and(|tr| {
                self.traits[tr.id].ast.members.iter().any(
                    |m| matches!(&m.kind, ItemKind::TypeAlias(a) if a.name.name == t.name.name),
                )
            });
            if !known {
                let message = format!("the trait has no type `{}`", t.name.name);
                self.error("E0208", t.name.span, message);
                continue;
            }
            let out = match &t.ty {
                Some(t) => self.ty(t, &mut scope),
                None => Ty::Error,
            };
            if assoc.insert(t.name.name.clone(), out).is_some() {
                self.error("E0102", t.name.span, format!("`{}` is defined twice", t.name.name));
            }
        }
        if let Some(tr) = &of_trait {
            let full: Vec<Ty> = std::iter::once(ty.clone()).chain(tr.args.clone()).collect();
            let (ast, module) = (self.traits[tr.id].ast, self.traits[tr.id].module);
            let generics = self.traits[tr.id].generics.clone();
            let this = Ty::Param(0, "Self".into());
            for m in &ast.members {
                if let ItemKind::TypeAlias(TypeItem { name, ty: Some(default), .. }) = &m.kind
                    && !assoc.contains_key(&name.name)
                {
                    let mut scope = TyScope::new(module, &generics);
                    scope.self_ty = Some(&this);
                    let args = generics[1..].iter().enumerate().map(|(i, g)| g.param(i + 1));
                    let own = TraitRef { id: tr.id, args: args.collect() };
                    scope.preds.push(Pred { ty: this.clone(), tr: own, assoc: Vec::new() });
                    let t = self.ty(default, &mut scope).subst(&full);
                    assoc.insert(name.name.clone(), t);
                }
            }
        }
        let preds = scope.preds;
        let mut def = ImplDef {
            ty: ty.clone(),
            of_trait,
            generics: generics.len(),
            preds: preds.clone(),
            assoc: assoc.clone(),
            span: header_span(i),
            fns: HashMap::new(),
            consts: HashMap::new(),
        };
        for m in &i.members {
            self.attrs(m);
            let name = match &m.kind {
                ItemKind::Fn(f) => &f.name,
                ItemKind::Const(c) => &c.name,
                ItemKind::TypeAlias(_) if def.of_trait.is_some() => continue,
                _ => {
                    self.error("E0002", m.span, "an `impl` holds functions and constants");
                    continue;
                }
            };
            let near =
                self.impls.get(&adt).into_iter().flatten().filter(|_| def.of_trait.is_none());
            let taken = near.chain([&def]).any(|d| {
                let has = d.fns.contains_key(&name.name) || d.consts.contains_key(&name.name);
                has && overlaps(&d.ty, &ty)
            });
            if taken {
                self.error("E0102", name.span, format!("`{}` is defined twice", name.name));
            }
            match &m.kind {
                ItemKind::Fn(f) => {
                    let vis = if def.of_trait.is_some() { Vis::Public } else { m.vis };
                    let id = self.add_fn(module, f, vis, &generics, Some(ty.clone()));
                    self.fns[id].outer_preds = preds.clone();
                    self.fns[id].assoc = assoc.clone();
                    self.fns[id].layer = layer;
                    if let (TypeKind::Known(adt), None) = (&i.ty.kind, layer) {
                        let adt = *adt;
                        self.fns[id].derived = Some(self.adts[adt].span);
                    }
                    def.fns.insert(name.name.clone(), id);
                }
                ItemKind::Const(c) => {
                    let vis = if def.of_trait.is_some() { Vis::Public } else { m.vis };
                    let id = self.add_const(module, c, vis, Some(ty.clone()));
                    self.consts[id].generics = generics.clone();
                    self.consts[id].preds = preds.clone();
                    self.consts[id].assoc = assoc.clone();
                    def.consts.insert(name.name.clone(), id);
                }
                _ => {}
            }
        }
        if def.of_trait.is_some() {
            self.trait_impls.push(def);
        } else {
            self.impls.entry(adt).or_default().push(def);
        }
    }

    fn const_cycles(&mut self) {
        let mut reach: Vec<HashSet<Dep>> = Vec::new();
        for id in 0..self.consts.len() {
            let mut seen = HashSet::new();
            let mut todo = self.consts[id].uses.clone();
            while let Some(d) = todo.pop() {
                if seen.insert(d) {
                    todo.extend(match d {
                        Dep::Const(c) => &self.consts[c].uses,
                        Dep::Fn(f) => &self.fns[f].uses,
                    });
                }
            }
            // A cycle is reported once, at its first constant.
            let this = Dep::Const(id);
            let known = |first| seen.contains(&Dep::Const(first)) && reach[first].contains(&this);
            if seen.contains(&this) && !(0..id).any(known) {
                let span = self.consts[id].ast.name.span;
                self.error("E0206", span, "this constant's value depends on itself");
            }
            reach.push(seen);
        }
    }

    // Types

    pub fn sized(&mut self, ty: &Ty, span: Span) {
        if matches!(ty, Ty::Str | Ty::Slice(_) | Ty::Dyn(..)) {
            let message = format!("`{}` has no fixed size", self.show(ty));
            let boxed = match ty {
                Ty::Dyn(..) => format!(" or a `Box<{}>`", self.show(ty)),
                _ => String::new(),
            };
            let help = format!("use a reference, `&{}`{boxed}", self.show(ty));
            self.diags.push(Diagnostic::error("E0201", span, message).help(help));
        }
    }

    /// Reads a type where a refined one can stand, and says which ones it goes through.
    pub fn refined_ty(&mut self, t: &Type, scope: &mut TyScope) -> (Ty, Vec<usize>) {
        self.allow = true;
        let ty = self.ty(t, scope);
        self.allow = false;
        (ty, std::mem::take(&mut self.met))
    }

    pub fn ty(&mut self, t: &Type, scope: &mut TyScope) -> Ty {
        self.allow &= matches!(t.kind, TypeKind::Path(_));
        match &t.kind {
            TypeKind::Path(p) => self.path_ty(p, scope),
            TypeKind::Ref(m, t) => Ty::Ref(*m, Box::new(self.ty(t, scope))),
            TypeKind::Slice(t) => {
                let ty = self.sized_ty(t, scope);
                Ty::Slice(Box::new(ty))
            }
            TypeKind::Array(t, n) => {
                let ty = self.sized_ty(t, scope);
                let n = self.length(n, scope.module, scope.generics);
                Ty::Array(Box::new(ty), Box::new(n))
            }
            TypeKind::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| self.sized_ty(t, scope)).collect()),
            TypeKind::Never => Ty::Never,
            TypeKind::Known(id) => {
                let args = scope.generics.iter().enumerate().map(|(i, g)| g.param(i));
                Ty::Adt(*id, args.collect())
            }
            TypeKind::FieldOf(id, variant, i) => {
                self.adts[*id].variants[*variant].fields[*i].ty.clone()
            }
            TypeKind::Infer => match &mut scope.infer {
                Some(f) => f(t.span),
                None => {
                    self.error("E0202", t.span, "write the type here; `_` is only for bodies");
                    Ty::Error
                }
            },
            TypeKind::Ptr(m, t) => Ty::Ptr(*m, Box::new(self.sized_ty(t, scope))),
            TypeKind::Fn(ps, r) => {
                let ps = ps.iter().map(|t| self.sized_ty(t, scope)).collect();
                let r = r.as_ref().map_or(Ty::unit(), |t| self.sized_ty(t, scope));
                Ty::Fn(ps, Box::new(r))
            }
            TypeKind::FnTrait(name, ..) => {
                let d = Diagnostic::error("E0101", t.span, format!("`{}` is a trait", name.name))
                    .help("write `impl` or `dyn` before it, or `fn(..)` for a plain function");
                self.diags.push(d);
                Ty::Error
            }
            TypeKind::Dyn(bounds) => self.dyn_ty(bounds, t.span, scope),
            TypeKind::Impl(bounds) => self.impl_ty(bounds, t.span, scope),
        }
    }

    /// `impl Trait`: another type parameter for a function's parameter, and a hidden type for its
    /// result.
    fn impl_ty(&mut self, bounds: &[Type], span: Span, scope: &mut TyScope) -> Ty {
        if let Some(names) = &mut scope.unnamed {
            let i = scope.generics.len() + names.len();
            let name = &self.map.file(span.file).text[span.lo as usize..span.hi as usize];
            names.push(name.to_string());
            let ty = Ty::Param(i, name.to_string());
            let mut preds = Vec::new();
            self.bounds(&ty, bounds, scope, &mut preds);
            scope.preds.extend(preds);
            return ty;
        }
        let Some(f) = scope.result_of.filter(|f| self.fns[*f].opaque.is_empty()) else {
            let message = "`impl Trait` can only be a parameter, or stand once in a result";
            self.error("E0101", span, message);
            return Ty::Error;
        };
        if self.fns[f].in_trait.is_some() {
            self.error("E0101", span, "a trait's function cannot return `impl Trait`");
            return Ty::Error;
        }
        let args = scope.generics.iter().enumerate().map(|(i, g)| g.param(i));
        let ty = Ty::Opaque(f, args.collect());
        let mut preds = Vec::new();
        self.bounds(&ty, bounds, scope, &mut preds);
        self.fns[f].opaque = preds;
        ty
    }

    /// A type outside of anything generic.
    pub fn plain_ty(&mut self, t: &'a Type, module: ModId) -> Ty {
        self.ty(t, &mut TyScope::new(module, &[]))
    }

    fn sized_ty(&mut self, t: &Type, scope: &mut TyScope) -> Ty {
        let ty = self.ty(t, scope);
        self.sized(&ty, t.span);
        ty
    }

    pub fn length(&mut self, e: &Expr, module: ModId, generics: &[Generic]) -> Ty {
        let n = self.const_num(e, IntTy::Usize, module, generics);
        if let Ty::Num(v) = n
            && v > u32::MAX as i128
        {
            self.error("E0203", e.span, "this is not a usable length");
            return Ty::Error;
        }
        n
    }

    /// The value of a constant that can stand in a pattern.
    pub fn const_lit(&mut self, id: ConstId) -> Option<tir::Lit> {
        let (ast, module) = (self.consts[id].ast, self.consts[id].module);
        if self.consts[id].is_static {
            return None;
        }
        let mut e = ast.value.as_ref()?;
        while let ExprKind::Paren(inner) = &e.kind {
            e = inner;
        }
        Some(match (&e.kind, &self.consts[id].ty) {
            (ExprKind::Lit(Lit { kind: LitKind::Str(s), .. }), _) => tir::Lit::Str(s.clone()),
            (ExprKind::Lit(Lit { kind: LitKind::Char(c), .. }), _) => tir::Lit::Char(*c),
            (ExprKind::Lit(Lit { kind: LitKind::Bool(b), .. }), _) => tir::Lit::Bool(*b),
            (_, Ty::Int(t)) => match self.quiet_value(e, Some(*t), module)? {
                Val::Int(v, _) => tir::Lit::Int(v),
                _ => return None,
            },
            _ => return None,
        })
    }

    fn path_ty(&mut self, p: &Path, scope: &mut TyScope) -> Ty {
        if let [on, name] = &p.segments[..]
            && !p.global
        {
            let generic = scope.generics.iter().rposition(|g| g.name == on.ident.name);
            let base = match generic {
                _ if on.ident.name == "Self" => scope.self_ty.cloned(),
                Some(i) => Some(Ty::Param(i, on.ident.name.clone())),
                None => None,
            };
            if let Some(base) = base {
                return self.assoc_ty(base, &name.ident, scope);
            }
        }
        if let [one] = &p.segments[..]
            && !p.global
        {
            let name = &one.ident.name;
            if name == "Self" {
                if let Some(t) = scope.self_ty {
                    return t.clone();
                }
                self.error("E0101", p.span, "`Self` has a meaning only inside an `impl` or a type");
                return Ty::Error;
            }
            if let Some(i) = scope.generics.iter().rposition(|g| g.name == *name) {
                if !one.args.is_empty() {
                    self.error("E0204", p.span, "a type parameter takes no arguments");
                }
                if scope.generics[i].of.is_some() {
                    self.error("E0201", p.span, format!("`{name}` is a number, not a type"));
                    return Ty::Error;
                }
                return Ty::Param(i, name.clone());
            }
        }
        let names: Vec<&Ident> = p.segments.iter().map(|s| &s.ident).collect();
        match self.resolve(scope.module, p, Ns::Type) {
            Ok((def, n)) if n == names.len() => {
                let args = &p.segments[n - 1].args;
                self.def_ty(def, args, p.span, scope).unwrap_or_else(|| {
                    if def != Def::Error {
                        let name = &names[n - 1].name;
                        self.error("E0101", p.span, format!("`{name}` is not a type"));
                    }
                    Ty::Error
                })
            }
            Ok((_, n)) => {
                self.path_error(&PathError::Missing(n), &names);
                Ty::Error
            }
            Err(e) => {
                self.path_error(&e, &names);
                Ty::Error
            }
        }
    }

    /// What stands for a parameter: a type, or a number if `of` is set.
    pub fn generic_arg(&mut self, a: &GenericArg, of: Option<IntTy>, scope: &mut TyScope) -> Ty {
        match (a, of) {
            (GenericArg::Type(t) | GenericArg::Assoc(_, t), None) => self.ty(t, scope),
            (GenericArg::Type(t) | GenericArg::Assoc(_, t), Some(of)) => match &t.kind {
                TypeKind::Infer => self.ty(t, scope),
                TypeKind::Path(p) => {
                    let e = Expr { kind: ExprKind::Path(p.clone()), span: t.span };
                    self.const_num(&e, of, scope.module, scope.generics)
                }
                _ => {
                    self.error("E0201", t.span, "a number belongs here, not a type");
                    Ty::Error
                }
            },
            (GenericArg::Value(e), Some(of)) => self.const_num(e, of, scope.module, scope.generics),
            (GenericArg::Value(e), None) => {
                self.error("E0201", e.span, "a type belongs here, not a number");
                Ty::Error
            }
        }
    }

    /// `None` if this is not a type.
    pub fn def_ty(
        &mut self,
        def: Def,
        args: &[GenericArg],
        span: Span,
        scope: &mut TyScope,
    ) -> Option<Ty> {
        let allow = std::mem::take(&mut self.allow);
        let kinds: Vec<Option<IntTy>> = match def {
            Def::Vec | Def::Box | Def::Range | Def::Items => vec![None],
            Def::Adt(id) => self.adts[id].generics.iter().map(|g| g.of).collect(),
            Def::Alias(id) => {
                self.names_only(&self.aliases[id].ast.generics).iter().map(|g| g.of).collect()
            }
            _ => Vec::new(),
        };
        let wanted = kinds.len();
        let mut tys = Vec::new();
        for a in args {
            if let GenericArg::Assoc(n, _) = a {
                self.error("E0204", n.span, "only a trait takes named types");
                continue;
            }
            let ty = self.generic_arg(a, kinds.get(tys.len()).copied().flatten(), scope);
            // What a box holds can have any size.
            let any_size = match def {
                Def::Box => true,
                Def::Adt(id) => self.adts[id].generics.get(tys.len()).is_some_and(|g| g.r#unsized),
                _ => false,
            };
            if let GenericArg::Type(t) = a
                && !any_size
            {
                self.sized(&ty, t.span);
            }
            tys.push(ty);
        }
        if tys.is_empty()
            && let Some(f) = &mut scope.infer
        {
            tys = (0..wanted).map(|_| f(span)).collect();
        }
        if tys.len() != wanted {
            let s = if wanted == 1 { "" } else { "s" };
            let message = format!("expected {wanted} type argument{s}, found {}", tys.len());
            self.error("E0204", span, message);
            tys.resize(wanted, Ty::Error);
        }
        Some(match def {
            Def::Int(t) => Ty::Int(t),
            Def::Float(b) => Ty::Float(b),
            Def::Bool => Ty::Bool,
            Def::Char => Ty::Char,
            Def::Str => Ty::Str,
            Def::String => Ty::String,
            Def::Vec => Ty::Vec(Box::new(tys.remove(0))),
            Def::Range => Ty::Range(Box::new(tys.remove(0))),
            Def::Box => Ty::Box(Box::new(tys.remove(0))),
            Def::Items => Ty::Iter(Box::new(tys.remove(0))),
            Def::Adt(id) => Ty::Adt(id, tys),
            Def::Alias(id) => {
                let alias = &mut self.aliases[id];
                if std::mem::replace(&mut alias.busy, true) {
                    self.error("E0206", span, "this type alias refers to itself");
                    return Some(Ty::Error);
                }
                let (ast, module) = (alias.ast, alias.module);
                if ast.refinement.is_some() && !allow {
                    let name = &ast.name.name;
                    let message =
                        format!("the refined type `{name}` cannot be a part of another type");
                    let d = Diagnostic::error("E0205", span, message).help(
                        "it can be the whole type of a parameter, result, struct field or `let`",
                    );
                    self.diags.push(d);
                }
                self.allow = allow;
                let generics = self.names_only(&ast.generics);
                let mut inner = TyScope::new(module, &generics);
                let ty = ast.ty.as_ref().map_or(Ty::Error, |t| self.ty(t, &mut inner));
                self.aliases[id].busy = false;
                if ast.refinement.is_some() && allow {
                    self.met.push(id);
                }
                ty.subst(&tys)
            }
            _ => return None,
        })
    }

    pub fn show(&self, ty: &Ty) -> String {
        let list = |ts: &[Ty]| ts.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(", ");
        match ty {
            Ty::Int(t) => t.name().into(),
            Ty::Float(b) => format!("f{b}"),
            Ty::Bool => "bool".into(),
            Ty::Char => "char".into(),
            Ty::Str => "str".into(),
            Ty::String => "String".into(),
            Ty::Never => "!".into(),
            Ty::Tuple(ts) if ts.len() == 1 => format!("({},)", self.show(&ts[0])),
            Ty::Tuple(ts) => format!("({})", list(ts)),
            Ty::Array(t, n) => format!("[{}; {}]", self.show(t), self.show(n)),
            Ty::Num(n) => n.to_string(),
            Ty::Slice(t) => format!("[{}]", self.show(t)),
            Ty::Vec(t) => format!("Vec<{}>", self.show(t)),
            Ty::Box(t) => format!("Box<{}>", self.show(t)),
            Ty::Range(t) => format!("Range<{}>", self.show(t)),
            Ty::Iter(t) => format!("Items<{}>", self.show(t)),
            Ty::Ref(true, t) => format!("&mut {}", self.show(t)),
            Ty::Ref(false, t) => format!("&{}", self.show(t)),
            Ty::Ptr(true, t) => format!("*mut {}", self.show(t)),
            Ty::Ptr(false, t) => format!("*const {}", self.show(t)),
            Ty::Adt(id, ts) if ts.is_empty() => self.adts[*id].name.clone(),
            Ty::Adt(crate::builtins::TRIED, _) => {
                let (good, row) = crate::fail::parts(ty).unwrap();
                format!("{} fails {{ {} }}", self.show(&good), list(&row))
            }
            Ty::Adt(id, ts) => format!("{}<{}>", self.adts[*id].name, list(ts)),
            Ty::Param(_, n) => n.clone(),
            Ty::Fn(ps, r) if r.is_unit() => format!("fn({})", list(ps)),
            Ty::Fn(ps, r) => format!("fn({}) -> {}", list(ps), self.show(r)),
            Ty::Closure(..) => "closure".into(),
            Ty::Opaque(f, _) => {
                let bounds: Vec<String> =
                    self.fns[*f].opaque.iter().map(|p| self.show_bound(p)).collect();
                format!("impl {}", bounds.join(" + "))
            }
            Ty::Dyn(tr, assoc) => {
                let p = Pred { ty: Ty::Error, tr: tr.clone(), assoc: assoc.clone() };
                format!("dyn {}", self.show_bound(&p))
            }
            Ty::Assoc(t, _, n) => format!("{}::{n}", self.show(t)),
            Ty::Infer(_) | Ty::Error => "_".into(),
        }
    }
}

fn shape(f: &Fields) -> Shape {
    match f {
        Fields::Unit => Shape::Unit,
        Fields::Tuple(_) => Shape::Tuple,
        Fields::Named(_) => Shape::Named,
    }
}

/// Whether some type matches both `impl` headers.
pub fn overlaps(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Param(..), _) | (_, Ty::Param(..)) => true,
        (Ty::Adt(x, xs), Ty::Adt(y, ys)) => {
            x == y && xs.iter().zip(ys).all(|(a, b)| overlaps(a, b))
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(a, b)| overlaps(a, b))
        }
        (Ty::Vec(a), Ty::Vec(b)) | (Ty::Box(a), Ty::Box(b)) | (Ty::Slice(a), Ty::Slice(b)) => {
            overlaps(a, b)
        }
        (Ty::Ref(m, a), Ty::Ref(n, b)) => m == n && overlaps(a, b),
        (Ty::Array(a, n), Ty::Array(b, m)) => overlaps(n, m) && overlaps(a, b),
        _ => a == b,
    }
}

/// The parameters of two unrelated headers get different numbers.
fn apart(t: &Ty, side: usize) -> Ty {
    t.map(&mut |t| match t {
        Ty::Param(i, name) => Some(Ty::Param(i * 2 + side, name.clone())),
        _ => None,
    })
}

/// What the parameters have to be for each pair to be the same type, or `None` if that cannot be:
/// one parameter would have to be two things, as `T` in `From<T> for T` next to
/// `From<char> for String`, or hold itself.
pub fn meeting(all: &[(&Ty, &Ty)]) -> Option<HashMap<usize, Ty>> {
    let mut known = HashMap::new();
    all.iter().all(|(a, b)| fits(&apart(a, 0), &apart(b, 1), &mut known)).then_some(known)
}

/// A type of the header on that side, where both are the same. What is still open can be anything.
pub fn met(t: &Ty, side: usize, known: &HashMap<usize, Ty>) -> Ty {
    filled(&apart(t, side), known).map(&mut |t| match t {
        Ty::Param(i, _) => Some(Ty::Infer(*i)),
        _ => None,
    })
}

/// Puts what is known about parameters in their place.
fn filled(t: &Ty, known: &HashMap<usize, Ty>) -> Ty {
    t.map(&mut |t| match t {
        Ty::Param(i, _) => known.get(i).map(|t| filled(t, known)),
        _ => None,
    })
}

/// Whether two types can be the same one, and what that says about their parameters.
fn fits(a: &Ty, b: &Ty, known: &mut HashMap<usize, Ty>) -> bool {
    let (a, b) = (filled(a, known), filled(b, known));
    match (&a, &b) {
        (Ty::Param(i, _), Ty::Param(j, _)) if i == j => true,
        (Ty::Param(i, _), t) | (t, Ty::Param(i, _)) => {
            let itself = t.any(|t| matches!(t, Ty::Param(j, _) if i == j));
            if !itself {
                known.insert(*i, t.clone());
            }
            !itself
        }
        (Ty::Adt(_, xs), Ty::Adt(_, ys)) | (Ty::Tuple(xs), Ty::Tuple(ys)) => {
            overlaps(&a, &b) && xs.iter().zip(ys).all(|(a, b)| fits(a, b, known))
        }
        (Ty::Vec(x), Ty::Vec(y))
        | (Ty::Box(x), Ty::Box(y))
        | (Ty::Slice(x), Ty::Slice(y))
        | (Ty::Ref(_, x), Ty::Ref(_, y)) => overlaps(&a, &b) && fits(x, y, known),
        (Ty::Array(x, n), Ty::Array(y, m)) => fits(x, y, known) && fits(n, m, known),
        _ => overlaps(&a, &b),
    }
}
