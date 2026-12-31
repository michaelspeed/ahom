//! What could stand at a place in a program, for an editor.
//!
//! The editor's server puts a name that contains `MARK` there. When the checker looks that name
//! up, it lists what it would have accepted.

use crate::body::Body;
use crate::defs::{Checker, Def, ModId, Ns, PRELUDE};
use crate::tir::Expr;
use crate::ty::{AdtId, Ty, home};
use ahom_syntax::Span;
use std::collections::BTreeSet;

pub const MARK: &str = "ahomLooksHere";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Kind {
    Variable,
    Field,
    Method,
    Function,
    Type,
    Trait,
    Variant,
    Constant,
    Module,
    Service,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Choice {
    pub name: String,
    pub kind: Kind,
    /// Its type, if it has one.
    pub detail: String,
    /// Where it is declared.
    pub at: Option<(u32, u32, u32)>,
}

pub fn marked(name: &str) -> bool {
    name.contains(MARK)
}

fn choice(name: &str, kind: Kind, detail: String, at: Span) -> Choice {
    let at = (at != Span::default()).then_some((at.file.0, at.lo, at.hi));
    Choice { name: name.into(), kind, detail, at }
}

/// Whether a name is a type that needs no declaration.
pub fn is_builtin_type(name: &str) -> bool {
    BUILTIN.contains(&name) && !name.contains("print") && Checker::builtin(name, Ns::Type).is_some()
}

/// What kind of thing a definition is.
pub fn kind_of(def: Def) -> Kind {
    match def {
        Def::Mod(_) => Kind::Module,
        Def::Trait(_) => Kind::Trait,
        Def::Service(_) | Def::Layer(_) => Kind::Service,
        Def::Variant(..) => Kind::Variant,
        Def::Fn(_) | Def::Builtin(_) => Kind::Function,
        Def::Const(_) => Kind::Constant,
        _ => Kind::Type,
    }
}

/// The one that someone most likely meant by a name that does not exist.
pub fn similar<'n>(name: &str, all: impl IntoIterator<Item = &'n str>) -> Option<&'n str> {
    let most = (name.chars().count() / 3).max(1);
    let near = all.into_iter().filter(|n| *n != name && !marked(n)).map(|n| (distance(name, n), n));
    near.filter(|(d, n)| *d <= most && *d < n.chars().count()).min().map(|(_, n)| n)
}

/// How many letters have to be added, removed, changed or swapped with the next one.
fn distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let mut rows = vec![(0..=b.len()).collect::<Vec<usize>>()];
    for i in 1..=a.len() {
        let mut row = vec![i];
        for j in 1..=b.len() {
            let same = usize::from(a[i - 1] != b[j - 1]);
            let mut d = (rows[i - 1][j - 1] + same).min(rows[i - 1][j] + 1).min(row[j - 1] + 1);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                d = d.min(rows[i - 2][j - 2] + 1);
            }
            row.push(d);
        }
        rows.push(row);
    }
    rows[a.len()][b.len()]
}

/// The modules of `std` that have something public with this name.
pub fn in_std(name: &str) -> impl Iterator<Item = &'static str> {
    let has = move |text: &str| {
        text.lines().filter_map(|l| l.strip_prefix("pub ")).any(|l| {
            let mut words = l.split(|c: char| !c.is_alphanumeric() && c != '_');
            let kinds = ["fn", "struct", "enum", "trait", "type", "const", "service"];
            words.by_ref().take(3).any(|w| kinds.contains(&w)) && words.next() == Some(name)
        })
    };
    crate::STD.iter().filter(move |(_, text)| has(text)).map(|s| s.0)
}

impl Checker<'_> {
    /// What to write to get at a name that is not in scope, or the name that was meant.
    pub fn suggest(&self, name: &str, more: &[&str]) -> Option<String> {
        if marked(name) {
            return None;
        }
        let mut found: Vec<String> = in_std(name).map(|m| format!("std::{m}::{name}")).collect();
        found.extend(self.own_paths(name).into_iter().map(|p| format!("crate::{p}")));
        if !found.is_empty() {
            let all: Vec<String> = found.iter().map(|f| format!("`use {f};`")).collect();
            return Some(format!("write {}", all.join(" or ")));
        }
        let own = self.names_in(crate::defs::ROOT, crate::defs::ROOT);
        let known = self.names_in(PRELUDE, PRELUDE);
        let names = own.iter().chain(&known).map(|n| n.0.as_str());
        let names = names.chain(BUILTIN.iter().copied()).chain(more.iter().copied());
        similar(name, names).map(|n| format!("did you mean `{n}`?"))
    }

    /// Only the first place that finds something counts: a name can be looked up in several ways.
    fn found(&self, new: Vec<Choice>) {
        let Some(n) = &self.notes else { return };
        let mut n = n.borrow_mut();
        if n.choices.is_empty() {
            n.choices = new;
            n.choices.sort();
            n.choices.dedup_by(|a, b| a.name == b.name && a.kind == b.kind);
        }
    }

    fn fn_choice(&self, id: usize, kind: Kind) -> Choice {
        let f = &self.fns[id];
        let skip = usize::from(f.self_kind.is_some());
        let params: Vec<String> = f.params.iter().skip(skip).map(|t| self.show(t)).collect();
        let ret = if f.fails.is_empty() { f.ret.clone() } else { self.value_of(&f.ret) };
        let ret = if ret.is_unit() { String::new() } else { format!(" -> {}", self.show(&ret)) };
        choice(&f.name, kind, format!("fn({}){ret}", params.join(", ")), f.ast.name.span)
    }

    fn value_of(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Adt(_, args) => args[0].clone(),
            _ => ty.clone(),
        }
    }

    fn def_choice(&self, name: &str, def: Def) -> Option<Choice> {
        let at = match def {
            Def::Fn(id) => {
                let mut c = self.fn_choice(id, Kind::Function);
                c.name = name.into();
                return Some(c);
            }
            Def::Error => return None,
            _ => self.declared_at(def).unwrap_or_default(),
        };
        Some(choice(name, kind_of(def), String::new(), at))
    }

    /// The names in a module, as seen from another one.
    fn in_module(&self, m: ModId, from: ModId, out: &mut Vec<Choice>, seen: &mut Vec<ModId>) {
        if seen.contains(&m) {
            return;
        }
        seen.push(m);
        for (name, def) in self.names_in(m, from) {
            out.extend(self.def_choice(&name, def));
        }
        for def in self.globs_in(m, from) {
            match def {
                Def::Mod(inner) => self.in_module(inner, m, out, seen),
                Def::Adt(id) => self.variants(id, out),
                _ => {}
            }
        }
    }

    fn variants(&self, id: AdtId, out: &mut Vec<Choice>) {
        if self.adts[id].is_enum {
            for (i, v) in self.adts[id].variants.iter().enumerate() {
                out.extend(self.def_choice(&v.name, Def::Variant(id, i)));
            }
        }
    }

    /// Functions and constants that are used with the type's name in front.
    fn on_type(&self, id: AdtId, from: ModId, out: &mut Vec<Choice>) {
        self.variants(id, out);
        for i in self.impls.get(&id).into_iter().flatten() {
            for f in i.fns.values().filter(|f| self.can_see(self.fns[**f].visible, from)) {
                out.push(self.fn_choice(*f, Kind::Function));
            }
            for c in i.consts.iter().filter(|c| self.can_see(self.consts[*c.1].visible, from)) {
                out.extend(self.def_choice(c.0, Def::Const(*c.1)));
            }
        }
    }

    fn after(&self, def: Def, from: ModId, out: &mut Vec<Choice>) {
        let builtin = |names: &[&str], out: &mut Vec<Choice>| {
            out.extend(
                names.iter().map(|n| choice(n, Kind::Function, String::new(), Span::default())),
            );
        };
        match def {
            Def::Mod(m) => self.in_module(m, from, out, &mut Vec::new()),
            Def::Adt(id) => self.on_type(id, from, out),
            Def::Trait(id) => {
                out.extend(
                    self.traits[id].fns.values().map(|f| self.fn_choice(*f, Kind::Function)),
                );
            }
            Def::Service(id) => {
                let s = &self.services[id];
                let fns = self.traits[s.of].fns.values();
                out.extend(fns.map(|f| self.fn_choice(*f, Kind::Function)));
                for (name, l) in &s.layers {
                    out.extend(self.def_choice(name, Def::Layer(*l)));
                }
            }
            Def::Int(_) => builtin(&["MAX", "MIN"], out),
            Def::String | Def::Box => builtin(&["new"], out),
            Def::Vec => builtin(&["new", "from"], out),
            _ => {}
        }
    }

    /// Lists what the last name of a path could be.
    pub fn choose(&self, m: ModId, path: &[&str], mut out: Vec<Choice>) {
        let Some((_, before)) = path.split_last() else { return };
        if before.is_empty() {
            let mut scope = Some(m);
            while let Some(s) = scope {
                self.in_module(s, m, &mut out, &mut Vec::new());
                scope = self.around(s);
            }
            self.in_module(PRELUDE, PRELUDE, &mut out, &mut Vec::new());
            for name in BUILTIN {
                let def = Self::builtin(name, Ns::Value).or_else(|| Self::builtin(name, Ns::Type));
                out.extend(def.and_then(|d| self.def_choice(name, d)));
            }
        } else if let Some(def) = self.known_def(m, before) {
            self.after(def, m, &mut out);
        }
        self.found(out);
    }
}

const BUILTIN: &[&str] = &[
    "print", "println", "panic", "assert", "forall", "exists", "replace", "size_of", "i8", "i16",
    "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize", "f32", "f64",
    "bool", "char", "str", "String", "Vec", "Box", "Range",
];

/// The methods that `builtin_method` knows for a type.
fn builtin_methods(ty: &Ty) -> Vec<&'static str> {
    let mut out: Vec<&str> = match ty {
        Ty::Int(t) => {
            let mut out = vec![
                "wrapping_add",
                "wrapping_sub",
                "wrapping_mul",
                "checked_add",
                "checked_sub",
                "checked_mul",
                "checked_div",
                "checked_rem",
                "pow",
                "min",
                "max",
            ];
            out.extend(t.signed().then_some("abs"));
            out
        }
        Ty::Float(_) => vec!["abs", "min", "max", "sqrt", "floor", "ceil", "round", "is_nan"],
        Ty::Char => vec!["is_alphabetic", "is_numeric", "is_whitespace"],
        Ty::Str | Ty::String => vec![
            "len",
            "is_empty",
            "chars",
            "bytes",
            "lines",
            "split_whitespace",
            "contains",
            "starts_with",
            "ends_with",
            "trim",
            "find",
            "as_ptr",
        ],
        Ty::Vec(_) | Ty::Array(..) | Ty::Slice(_) => vec![
            "len",
            "is_empty",
            "iter",
            "iter_mut",
            "contains",
            "first",
            "last",
            "get",
            "swap",
            "sort",
            "reverse",
            "to_vec",
            "as_ptr",
            "as_mut_ptr",
        ],
        Ty::Ptr(..) => vec!["is_null", "add", "offset", "read"],
        Ty::Iter(_) => vec!["rev"],
        _ => Vec::new(),
    };
    match ty {
        Ty::String => out.extend(["push", "push_str", "clear", "as_str"]),
        Ty::Vec(_) => out.extend([
            "push",
            "pop",
            "insert",
            "remove",
            "truncate",
            "reserve",
            "clear",
            "into_iter",
        ]),
        Ty::Str => out.push("to_string"),
        Ty::Ptr(true, _) => out.push("write"),
        _ => {}
    }
    out
}

impl Body<'_, '_> {
    /// Lists what the last name of a path could be, with the variables around it.
    pub fn choose_name(&mut self, path: &[&str]) {
        let mut out = Vec::new();
        if path.len() == 1 {
            let mut seen = BTreeSet::new();
            for (name, id) in self.scopes.iter().rev().flat_map(|s| s.iter().rev()) {
                if seen.insert(name.clone()) {
                    let ty = self.full(&self.locals[*id].ty);
                    out.push(choice(
                        name,
                        Kind::Variable,
                        self.ck.show(&ty),
                        self.locals[*id].span,
                    ));
                }
            }
        } else if path.len() == 2 && path[0] == "Self" {
            if let Some(Ty::Adt(id, _)) = self.self_ty {
                self.ck.on_type(id, self.module, &mut out);
            }
            return self.ck.found(out);
        }
        self.ck.choose(self.module, path, out);
    }

    /// Lists the fields and methods that a value has.
    pub fn choose_member(&mut self, base: &Expr) {
        let out = self.members(base);
        self.ck.found(out);
    }

    pub fn members(&mut self, base: &Expr) -> Vec<Choice> {
        let mut out = Vec::new();
        let mut ty = self.full(&base.ty);
        loop {
            if let Ty::Adt(id, args) = &ty {
                let adt = &self.ck.adts[*id];
                if !adt.is_enum {
                    for f in &adt.variants[0].fields {
                        if self.ck.can_see(f.visible, self.module) {
                            let t = self.ck.show(&f.ty.subst(args));
                            out.push(choice(&f.name, Kind::Field, t, f.name_span));
                        }
                    }
                }
            }
            // Lists have the methods of slices as well, and a `String` those of `str`.
            let view = match &ty {
                Ty::Vec(t) | Ty::Array(t, _) => Some(Ty::Slice(t.clone())),
                Ty::String => Some(Ty::Str),
                _ => None,
            };
            for ty in [Some(&ty), view.as_ref()].into_iter().flatten() {
                let all = home(ty).and_then(|h| self.ck.impls.get(&h)).into_iter().flatten();
                let all = all.filter(|i| !matches!(i.ty, Ty::Int(_)) || i.ty == *ty);
                for f in all.flat_map(|i| i.fns.values()) {
                    let def = &self.ck.fns[*f];
                    if def.self_kind.is_some() && self.ck.can_see(def.visible, self.module) {
                        out.push(self.ck.fn_choice(*f, Kind::Method));
                    }
                }
            }
            if let Ty::Tuple(ts) = &ty {
                for (i, t) in ts.iter().enumerate() {
                    let t = self.ck.show(t);
                    out.push(choice(&i.to_string(), Kind::Field, t, Span::default()));
                }
            }
            for name in builtin_methods(&ty) {
                out.push(choice(name, Kind::Method, String::new(), Span::default()));
            }
            let names: BTreeSet<String> =
                self.ck.traits.iter().flat_map(|t| t.fns.keys().cloned()).collect();
            for name in names {
                for tr in self.find_trait(&ty, &name, true, base.span) {
                    let f = self.ck.traits[tr.id].fns[&name];
                    out.push(self.ck.fn_choice(f, Kind::Method));
                }
            }
            ty = match ty {
                Ty::Ref(_, t) | Ty::Box(t) => self.full(&t),
                _ => break,
            };
        }
        out
    }

    pub fn choose_field(&mut self, adt: AdtId, variant: usize) {
        let fields = &self.ck.adts[adt].variants[variant].fields;
        let out = fields
            .iter()
            .filter(|f| self.ck.can_see(f.visible, self.module))
            .map(|f| choice(&f.name, Kind::Field, self.ck.show(&f.ty), f.name_span));
        self.ck.found(out.collect());
    }
}
