//! What a package offers to others: each public item with its facts, for `ahom api` and `ahom doc`.

use crate::defs::{Checker, Def, ModId, PRELUDE, ROOT};
use crate::ty::{AdtId, Ty};
use ahom_syntax::Span;
use ahom_syntax::ast::{
    AttrArgs, Clause, ClauseKind, Fields, FnItem, Item, ItemKind, ServiceItem, Vis,
};
use std::collections::{BTreeMap, HashMap, VecDeque};

/// Something public.
#[derive(Clone, PartialEq, Debug)]
pub struct Entry {
    /// `fn`, `struct` and so on, with words such as `unsafe` in front.
    pub kind: String,
    /// The way to it from the root of the package. For an `impl`, all of what it says.
    pub path: String,
    /// What follows the name, such as parameters.
    pub rest: String,
    pub facts: Vec<String>,
    pub docs: String,
}

impl Entry {
    pub fn head(&self) -> String {
        format!("{} {}{}", self.kind, self.path, self.rest)
    }
}

/// Puts source text on one line, in one way, wherever its lines ended.
fn one_line(text: &str) -> String {
    let lines = text.lines().map(|l| l.split("//").next().unwrap_or(""));
    let words: Vec<&str> = lines.flat_map(str::split_whitespace).collect();
    let mut out = words.join(" ");
    for (from, to) in [("( ", "("), (", )", ")"), ("[ ", "["), (", ]", "]"), (", >", ">")] {
        out = out.replace(from, to);
    }
    out.trim_end_matches([' ', ';', ',']).to_string()
}

struct Walk<'c, 'a> {
    ck: &'c Checker<'a>,
    out: Vec<Entry>,
    /// The first path of each item.
    seen: HashMap<Span, String>,
    adts: BTreeMap<AdtId, String>,
    root: ModId,
}

impl Checker<'_> {
    /// Everything public in the program's own package, or with `std` in the standard library.
    pub fn public(&self, std: bool) -> Vec<Entry> {
        let mut root = ROOT;
        if std && let Some(Def::Mod(m)) = self.known_def(PRELUDE, &["std"]) {
            root = m;
        }
        let mut w =
            Walk { ck: self, out: Vec::new(), seen: HashMap::new(), adts: BTreeMap::new(), root };
        w.modules();
        w.impls();
        w.out
    }

    /// The text in front of a file that tells what it is for.
    fn module_docs(&self, m: ModId) -> String {
        let Some(at) = self.file_of(m) else { return String::new() };
        let lines = self.map.file(at).text.lines();
        let docs =
            lines.map_while(|l| l.strip_prefix("//!")).map(|l| l.strip_prefix(' ').unwrap_or(l));
        docs.collect::<Vec<_>>().join("\n")
    }
}

impl<'a> Walk<'_, 'a> {
    /// Modules that are closer to the root come first, and give items their names.
    fn modules(&mut self) {
        let mut todo = VecDeque::from([(self.root, String::new())]);
        let mut visited = vec![self.root];
        while let Some((m, path)) = todo.pop_front() {
            let docs = self.ck.module_docs(m);
            self.out.push(entry("mod", if path.is_empty() { "crate" } else { &path }, "", docs));
            for (name, def) in self.ck.exports(m) {
                let path = if path.is_empty() { name } else { format!("{path}::{name}") };
                if let Def::Mod(inner) = def {
                    if !visited.contains(&inner) {
                        visited.push(inner);
                        todo.push_back((inner, path));
                    }
                    continue;
                }
                self.def(path, def);
            }
        }
    }

    fn def(&mut self, path: String, def: Def) {
        let Some(at) = self.ck.declared_at(def) else { return };
        if let Some(first) = self.seen.get(&at) {
            if *first != path {
                let rest = format!(" = {first}");
                self.out.push(entry("use", &path, &rest, String::new()));
            }
            return;
        }
        self.seen.insert(at, path.clone());
        let docs = self.ck.map.file(at.file).docs(at.lo as usize);
        let ck = self.ck;
        match def {
            Def::Fn(id) => self.function("", path, ck.fns[id].ast, docs),
            Def::Const(id) => {
                let c = &ck.consts[id];
                let kind = if c.is_static { "static" } else { "const" };
                let rest = format!(": {}", one_line(&ck.source(c.ast.ty.span)));
                self.out.push(entry(kind, &path, &rest, docs));
            }
            Def::Alias(id) => {
                let a = ck.aliases[id].ast;
                let ty = a.ty.as_ref().expect("an alias has a type");
                let end = a.refinement.as_ref().map_or(ty.span, |r| r.span);
                let rest = self.between(a.name.span, end.hi);
                self.out.push(entry("type", &path, &rest, docs));
            }
            Def::Trait(id) => {
                let t = ck.traits[id].ast;
                let end = t.members.first().map_or(t.name.span.hi, |m| m.span.lo);
                let rest = self.until_brace(t.name.span, end);
                let mut e = entry("trait", &path, &rest, docs);
                for m in &t.members {
                    let text = match &m.kind {
                        ItemKind::Fn(f) => {
                            let given = if f.body.is_some() { "provided " } else { "" };
                            let kind = self.fn_kind("", f);
                            let mut text =
                                format!("{given}{kind} {}{}", f.name.name, self.signature(f));
                            for fact in f.clauses.iter().flat_map(|c| self.clause(c)) {
                                text += &format!(" {fact}");
                            }
                            text
                        }
                        ItemKind::Const(c) => {
                            let given = if c.value.is_some() { "provided " } else { "" };
                            let ty = one_line(&ck.source(c.ty.span));
                            format!("{given}const {}: {ty}", c.name.name)
                        }
                        _ => one_line(&ck.source(m.span)),
                    };
                    e.facts.push(text);
                }
                self.out.push(e);
            }
            Def::Adt(id) => {
                self.adts.insert(id, path.clone());
                self.adt(id, path, docs);
            }
            Def::Service(id) => {
                let s = ck.service_item(id);
                self.service(s, path.clone(), docs);
                for (name, l) in &ck.services[id].layers {
                    let l = &ck.layers[*l];
                    if l.visible.is_none() {
                        let docs =
                            ck.map.file(l.ast.path.span.file).docs(l.ast.path.span.lo as usize);
                        let params = l.ast.params.iter().flatten();
                        let params: Vec<_> = params
                            .map(|p| {
                                one_line(&ck.source(p.span)).trim_start_matches("mut ").to_string()
                            })
                            .collect();
                        let rest = if l.ast.params.is_some() {
                            format!("({})", params.join(", "))
                        } else {
                            String::new()
                        };
                        let mut e = entry("layer", &format!("{path}::{name}"), &rest, docs);
                        e.facts = l.ast.clauses.iter().flat_map(|c| self.clause(c)).collect();
                        self.out.push(e);
                    }
                }
            }
            // A variant that is imported on its own.
            Def::Variant(id, v) => {
                let a = &ck.adts[id];
                let rest = format!(" = {}::{}", a.name, a.variants[v].name);
                self.out.push(entry("use", &path, &rest, String::new()));
            }
            _ => {}
        }
    }

    fn adt(&mut self, id: AdtId, path: String, docs: String) {
        let ck = self.ck;
        let a = &ck.adts[id];
        let item: &Item = a.item();
        let mut facts = Vec::new();
        for attr in item.attrs.iter().filter(|x| x.path.segments[0].ident.name == "derive") {
            let AttrArgs::List(args) = &attr.args else { continue };
            for p in args.iter().filter_map(|x| x.path.as_ref()) {
                facts.push(format!("derive {}", one_line(&ck.source(p.span))));
            }
        }
        match &item.kind {
            ItemKind::Struct(s) => {
                let list = match &s.fields {
                    Fields::Unit => &[][..],
                    Fields::Tuple(f) | Fields::Named(f) => f,
                };
                for f in list.iter().filter(|f| f.vis == Vis::Public) {
                    facts.push(format!(
                        "field {}: {}",
                        f.name.name,
                        one_line(&ck.source(f.ty.span))
                    ));
                }
                if list.iter().any(|f| f.vis != Vis::Public) {
                    facts.push("private fields".into());
                }
                for i in &s.invariants {
                    facts.push(format!("invariant {}", one_line(&ck.source(i.span))));
                }
                let kind = if s.linear { "linear struct" } else { "struct" };
                let shape = if matches!(s.fields, Fields::Tuple(_)) { " of a tuple" } else { "" };
                let rest = self.generics(s.name.span, &s.generics) + shape;
                self.out.push(Entry { facts, ..entry(kind, &path, &rest, docs) });
            }
            ItemKind::Enum(e) => {
                for v in &e.variants {
                    facts.push(format!("variant {}", one_line(&ck.source(v.span))));
                }
                let rest = self.generics(e.name.span, &e.generics);
                self.out.push(Entry { facts, ..entry("enum", &path, &rest, docs) });
            }
            _ => {}
        }
        for i in ck.impls.get(&id).into_iter().flatten() {
            let bounds: Vec<String> = i
                .preds
                .iter()
                .map(|p| format!("where {}: {}", ck.show(&p.ty), ck.show_bound(p)))
                .collect();
            // A type of its own, such as `Bytes<u8>`, narrows what the function is for.
            let of = match &i.ty {
                Ty::Adt(_, args) if args.iter().any(|t| !matches!(t, Ty::Param(..))) => {
                    vec![format!("for {}", ck.show(&i.ty))]
                }
                _ => Vec::new(),
            };
            let mut fns: Vec<_> = i.fns.values().map(|f| &ck.fns[*f]).collect();
            fns.sort_by_key(|f| (f.span.file.0, f.span.lo));
            for f in fns.iter().filter(|f| f.visible.is_none() && f.derived.is_none()) {
                let docs = ck.map.file(f.span.file).docs(f.span.lo as usize);
                self.function("", format!("{path}::{}", f.name), f.ast, docs);
                let facts = &mut self.out.last_mut().expect("it was just added").facts;
                facts.extend(of.iter().chain(&bounds).cloned());
            }
            let mut consts: Vec<_> = i.consts.values().map(|c| &ck.consts[*c]).collect();
            consts.sort_by_key(|c| (c.ast.name.span.file.0, c.ast.name.span.lo));
            for c in consts.iter().filter(|c| c.visible.is_none()) {
                let at = c.ast.name.span;
                let docs = ck.map.file(at.file).docs(at.lo as usize);
                let rest = format!(": {}", one_line(&ck.source(c.ast.ty.span)));
                self.out.push(entry("const", &format!("{path}::{}", c.ast.name.name), &rest, docs));
            }
        }
    }

    /// Implementations of traits for the public types.
    fn impls(&mut self) {
        let ck = self.ck;
        for i in &ck.trait_impls {
            let Ty::Adt(id, _) = &i.ty else { continue };
            let Some(tr) = i.of_trait.as_ref() else { continue };
            // What comes from `derive` is there already.
            let derived = i.fns.values().any(|f| ck.fns[*f].derived.is_some());
            let mine = self.adts.contains_key(id) && !derived;
            let tr_def = &ck.traits[tr.id];
            let known = self.seen.contains_key(&tr_def.ast.name.span) || ck.is_std(tr_def.module);
            if !mine || !known {
                continue;
            }
            let mut what = format!("{} for {}", ck.show_trait(tr), ck.show(&i.ty));
            for (n, p) in i.preds.iter().enumerate() {
                what += if n == 0 { " where " } else { ", " };
                what += &format!("{}: {}", ck.show(&p.ty), ck.show_bound(p));
            }
            self.out.push(entry("impl", &what, "", String::new()));
        }
    }

    fn service(&mut self, s: &ServiceItem, path: String, docs: String) {
        let mut e = entry("service", &path, "", docs);
        for m in &s.fns {
            let ItemKind::Fn(f) = &m.kind else { continue };
            let mut text = format!("fn {}{}", f.name.name, self.signature(f));
            for fact in f.clauses.iter().flat_map(|c| self.clause(c)) {
                text += &format!(" {fact}");
            }
            e.facts.push(text);
        }
        self.out.push(e);
    }

    fn fn_kind(&self, before: &str, f: &FnItem) -> String {
        let is_const = if f.is_const { "const " } else { "" };
        let is_unsafe = if f.is_unsafe { "unsafe " } else { "" };
        format!("{before}{is_const}{is_unsafe}fn")
    }

    fn function(&mut self, before: &str, path: String, f: &FnItem, docs: String) {
        let mut e = entry(&self.fn_kind(before, f), &path, &self.signature(f), docs);
        e.facts = f.clauses.iter().flat_map(|c| self.clause(c)).collect();
        self.out.push(e);
    }

    /// The type parameters, the parameters, the result, and what follows it before the contract.
    fn signature(&self, f: &FnItem) -> String {
        let text = &self.ck.map.file(f.name.span.file).text;
        let end = match (f.clauses.first(), &f.body) {
            (Some(c), _) => c.span.lo as usize,
            (None, Some(b)) => b.span.lo as usize,
            (None, None) => {
                // The `;` after everything that has a place in the tree.
                let from = f.ret.as_ref().map(|t| t.span.hi);
                let from = from.or(f.params.iter().map(|p| p.span.hi).max());
                let from = from.unwrap_or(f.name.span.hi).max(f.name.span.hi) as usize;
                text[from..].find(';').map_or(text.len(), |i| from + i)
            }
        };
        self.between(f.name.span, end as u32)
    }

    fn between(&self, name: Span, end: u32) -> String {
        // Whether a parameter can change inside of the function is not about its callers.
        let text = one_line(&self.raw(name, end))
            .replace("< ", "<")
            .replace("(mut ", "(")
            .replace(", mut ", ", ");
        // A name and what follows it only have a space between them if there was one.
        if self.raw(name, end).starts_with([' ', '\n']) { format!(" {text}") } else { text }
    }

    fn raw(&self, name: Span, end: u32) -> String {
        let text = &self.ck.map.file(name.file).text;
        text[name.hi as usize..(end as usize).max(name.hi as usize)].to_string()
    }

    fn until_brace(&self, name: Span, end: u32) -> String {
        let text = &self.ck.map.file(name.file).text;
        let stop = text[name.hi as usize..].find('{').map_or(end, |i| name.hi + i as u32);
        self.between(name, stop)
    }

    fn generics(&self, name: Span, g: &ahom_syntax::ast::Generics) -> String {
        if g.params.is_empty() && g.wheres.is_empty() {
            return String::new();
        }
        let text = &self.ck.map.file(name.file).text[name.hi as usize..];
        // Constant parameters cannot hold these outside of a pair of `<` and `>`.
        let end = text.find(['{', '(', ';']).unwrap_or(text.len());
        self.between(name, name.hi + end as u32)
    }

    fn clause(&self, c: &Clause) -> Vec<String> {
        let ck = self.ck;
        let each = |word: &str, ts: &[ahom_syntax::ast::Type]| -> Vec<String> {
            ts.iter().map(|t| format!("{word} {}", one_line(&ck.source(t.span)))).collect()
        };
        match &c.kind {
            ClauseKind::Needs(ts) => each("needs", ts),
            ClauseKind::Fails(ts) => each("fails", ts),
            // Neither changes what a caller can do.
            ClauseKind::Example(_) | ClauseKind::Decreases(_) => Vec::new(),
            _ => vec![one_line(&ck.source(c.span))],
        }
    }
}

fn entry(kind: &str, path: &str, rest: &str, docs: String) -> Entry {
    Entry { kind: kind.into(), path: path.into(), rest: rest.into(), facts: Vec::new(), docs }
}

// Files with the public API

pub const FILE: &str = "api.txt";

pub fn write(name: &str, version: &str, entries: &[Entry]) -> String {
    let mut out = format!(
        "# What `{name}` offers. `ahom api` writes this, and `ahom api check` compares it.\n\
         version {version}\n"
    );
    let mut blocks: Vec<String> = entries
        .iter()
        .map(|e| {
            let mut text = e.head() + "\n";
            for f in &e.facts {
                text += &format!("    {f}\n");
            }
            text
        })
        .collect();
    blocks.sort();
    out += &blocks.concat();
    out
}

/// What differs between two of these files.
#[derive(Default, Debug, PartialEq)]
pub struct Change {
    /// What can stop the code of others from working.
    pub breaks: Vec<String>,
    pub adds: Vec<String>,
}

/// Each item by its kind and path, with its head and facts.
type Items = BTreeMap<String, (String, Vec<String>)>;

pub fn parse(text: &str) -> (String, Items) {
    let mut version = String::new();
    let mut items = Items::new();
    let mut last = String::new();
    for line in text.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()) {
        if let Some(v) = line.strip_prefix("version ") {
            version = v.into();
        } else if let Some(fact) = line.strip_prefix("    ") {
            if let Some(i) = items.get_mut(&last) {
                i.1.push(fact.into());
            }
        } else {
            last = key(line);
            items.insert(last.clone(), (line.into(), Vec::new()));
        }
    }
    (version, items)
}

fn key(head: &str) -> String {
    if head.starts_with("impl ") {
        return head.into();
    }
    const KINDS: [&str; 12] = [
        "fn", "struct", "enum", "trait", "type", "const", "static", "mod", "use", "service",
        "layer", "unsafe",
    ];
    let words: Vec<&str> = head.split(' ').collect();
    // `const fn f` is a function, and `const N` is not.
    let at = words.iter().position(|w| !KINDS.contains(w) && *w != "linear").unwrap_or(0);
    let path = words[at..].join(" ");
    let end = path.find(|c: char| !c.is_alphanumeric() && c != '_' && c != ':');
    let path = path[..end.unwrap_or(path.len())].trim_end_matches(':');
    let values = ["fn", "const", "static"];
    // Types and values have separate names.
    let space = if values.contains(&words[at.max(1) - 1]) { "value" } else { "type" };
    format!("{space} {path}")
}

pub fn compare(old: &Items, new: &Items) -> Change {
    let mut c = Change::default();
    for (key, (head, facts)) in old {
        let Some((now, new_facts)) = new.get(key) else {
            c.breaks.push(format!("removed: {head}"));
            continue;
        };
        // An item that moved can still be found where it was.
        if head != now {
            if !now.starts_with("use ") {
                c.breaks.push(format!("changed: {head}\n     now: {now}"));
            }
            continue;
        }
        let private = |facts: &[String]| facts.iter().any(|f| f == "private fields");
        for f in facts.iter().filter(|f| !new_facts.contains(f)) {
            let provided = format!("provided {f}");
            let fine = f.starts_with("requires ")
                || f.starts_with("needs ")
                || f.starts_with("where ")
                || new_facts.contains(&provided);
            let list = if fine { &mut c.adds } else { &mut c.breaks };
            list.push(format!("removed from {head}: {f}"));
        }
        for f in new_facts.iter().filter(|f| !facts.contains(f)) {
            let was = f.strip_prefix("provided ").is_some_and(|f| facts.iter().any(|o| o == f));
            if was {
                continue;
            }
            let fine = ["ensures ", "derive ", "provided ", "modifies "]
                .iter()
                .any(|w| f.starts_with(w))
                // Nobody else can make a value, so more of it can be seen or relied on.
                || private(facts) && (f.starts_with("field ") || f.starts_with("invariant "));
            let list = if fine { &mut c.adds } else { &mut c.breaks };
            list.push(format!("added to {head}: {f}"));
        }
    }
    for (key, (head, _)) in new {
        if !old.contains_key(key) {
            c.adds.push(format!("added: {head}"));
        }
    }
    c
}

/// Whether a version may break what an older one offered. Before 1.0, the second number counts.
pub fn may_break(old: &str, new: &str) -> bool {
    let parts = |v: &str| {
        let mut n = v.split(['.', '-']).map(|n| n.parse::<u64>().unwrap_or(0));
        [n.next().unwrap_or(0), n.next().unwrap_or(0), n.next().unwrap_or(0)]
    };
    let (old, new) = (parts(old), parts(new));
    match old {
        [0, 0, _] => new > old,
        [0, minor, _] => (new[0], new[1]) > (0, minor),
        [major, ..] => new[0] > major,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn changes(old: &str, new: &str) -> (usize, usize) {
        let c = compare(&parse(old).1, &parse(new).1);
        (c.breaks.len(), c.adds.len())
    }

    #[test]
    fn breaks_are_told_from_additions() {
        assert_eq!(changes("fn a(x: i32)\n", "fn a(x: i32)\nfn b()\n"), (0, 1));
        assert_eq!(changes("fn a(x: i32)\n", "fn a(x: i64)\n"), (1, 0));
        assert_eq!(changes("fn a()\n", ""), (1, 0));
        assert_eq!(changes("fn a()\n", "fn a()\n    requires b\n"), (1, 0));
        assert_eq!(changes("fn a()\n    requires b\n", "fn a()\n"), (0, 1));
        assert_eq!(changes("fn a()\n    ensures b\n", "fn a()\n"), (1, 0));
        assert_eq!(changes("fn a()\n", "fn a()\n    needs Files\n"), (1, 0));
        assert_eq!(
            changes("enum A\n    variant B\n", "enum A\n    variant B\n    variant C\n"),
            (1, 0)
        );
        let open = "struct A\n    field b: i32\n";
        let closed = "struct A\n    field b: i32\n    private fields\n";
        assert_eq!(changes(open, closed), (1, 0));
        assert_eq!(changes("struct A\n    private fields\n", closed), (0, 1));
        let t = |text: &str| format!("trait T\n    {text}\n");
        assert_eq!(changes(&t("fn a(&self)"), &t("provided fn a(&self)")), (0, 1));
        assert_eq!(changes(&t("provided fn a(&self)"), &t("fn a(&self)")), (2, 0));
        // A type and its constructor function are two things.
        assert_eq!(changes("struct A\nfn A()\n", "struct A\n"), (1, 0));
        assert_eq!(changes("fn a()\n", "const fn a()\n"), (1, 0));
    }

    #[test]
    fn versions_say_what_may_break() {
        assert!(may_break("1.4.2", "2.0.0") && !may_break("1.4.2", "1.5.0"));
        assert!(may_break("0.1.0", "0.2.0") && !may_break("0.1.0", "0.1.9"));
        assert!(may_break("0.3.0", "1.0.0") && may_break("0.0.1", "0.0.2"));
    }
}
