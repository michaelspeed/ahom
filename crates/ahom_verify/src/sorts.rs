//! What types look like to the solver.
//!
//! Integers are whole numbers without limits, and the code checks that they fit. A list is an array
//! without limits together with a length. Structs and enums are the solver's own data types. Text
//! is a sort of its own: only its length and what was joined are known.

use crate::exec::{Exec, Res, stop};
use crate::smt::{Term, t};
use ahom_check::ty::{AdtId, Ty};
use ahom_syntax::Span;
use std::collections::HashSet;

struct Data {
    name: String,
    /// Constructors with their fields.
    cases: Vec<(String, Vec<(String, String)>)>,
}

const TEXT: &str = "\
(declare-sort Text 0)
(declare-fun size (Text) Int)
(declare-fun cat (Text Text) Text)
(assert (forall ((a Text)) (! (<= 0 (size a) 9223372036854775807) :pattern ((size a)))))
(assert (forall ((a Text) (b Text)) (! (= (size (cat a b)) (+ (size a) (size b))) \
:pattern ((cat a b)))))";

impl Exec<'_> {
    /// Whether the solver can hold values of a type.
    pub fn plain(&self, ty: &Ty) -> bool {
        self.plain_in(ty, &mut HashSet::new())
    }

    fn plain_in(&self, ty: &Ty, seen: &mut HashSet<AdtId>) -> bool {
        match ty {
            Ty::Ref(true, _) | Ty::Closure(..) => false,
            Ty::Ref(_, t) | Ty::Box(t) | Ty::Vec(t) | Ty::Slice(t) | Ty::Array(t, _) => {
                self.plain_in(t, seen)
            }
            Ty::Range(t) | Ty::Iter(t) => self.plain_in(t, seen),
            Ty::Tuple(ts) => ts.iter().all(|t| self.plain_in(t, seen)),
            Ty::Adt(id, _) => {
                !seen.insert(*id)
                    || self.program.adts[*id]
                        .variants
                        .iter()
                        .flat_map(|v| &v.fields)
                        .all(|f| self.plain_in(&f.1, seen))
            }
            _ => true,
        }
    }

    /// Whether a value of `ty` can hold one of the struct or enum `of`.
    pub fn holds(&self, ty: &Ty, of: AdtId) -> bool {
        self.reaches(ty, of, false, &mut HashSet::new())
    }

    fn reaches(&self, ty: &Ty, of: AdtId, by_list: bool, seen: &mut HashSet<AdtId>) -> bool {
        match ty {
            Ty::Ref(_, t) | Ty::Box(t) => self.reaches(t, of, by_list, seen),
            Ty::Vec(t) | Ty::Slice(t) | Ty::Array(t, _) => {
                // Now any way there will do.
                if by_list {
                    self.reaches(t, of, false, &mut HashSet::new())
                } else {
                    self.reaches(t, of, false, seen)
                }
            }
            Ty::Tuple(ts) => ts.iter().any(|t| self.reaches(t, of, by_list, seen)),
            Ty::Adt(id, _) => {
                *id == of && !by_list
                    || seen.insert(*id)
                        && self.program.adts[*id]
                            .variants
                            .iter()
                            .flat_map(|v| &v.fields)
                            .any(|f| self.reaches(&f.1, of, by_list, seen))
            }
            _ => false,
        }
    }

    /// Whether the solver only knows that a type exists. This goes for enums without variants, and
    /// for types with lists of themselves inside.
    pub fn closed(&mut self, id: AdtId) -> bool {
        if let Some(c) = self.closed.get(&id) {
            return *c;
        }
        let vs = &self.program.adts[id].variants;
        let c = vs.is_empty()
            || vs
                .iter()
                .flat_map(|v| &v.fields)
                .any(|f| self.reaches(&f.1, id, true, &mut HashSet::new()));
        self.closed.insert(id, c);
        c
    }

    /// The solver's name of a type, which it knows from now on.
    pub fn sort(&mut self, ty: &Ty, span: Span) -> Res<String> {
        let mut new = Vec::new();
        let name = self.sort_in(ty, span, &mut new)?;
        if !new.is_empty() {
            let names: Vec<String> = new.iter().map(|d: &Data| format!("({} 0)", d.name)).collect();
            let bodies = new.iter().map(|d| {
                let cases = d.cases.iter().map(|(c, fs)| {
                    let fs: String = fs.iter().map(|(f, s)| format!(" ({f} {s})")).collect();
                    format!("({c}{fs})")
                });
                format!("({})", cases.collect::<Vec<_>>().join(" "))
            });
            let bodies = bodies.collect::<Vec<_>>().join(" ");
            self.send(&format!("(declare-datatypes ({}) ({bodies}))", names.join(" ")));
        }
        Ok(name)
    }

    fn sort_in(&mut self, ty: &Ty, span: Span, new: &mut Vec<Data>) -> Res<String> {
        Ok(match ty {
            Ty::Int(_) | Ty::Char => "Int".into(),
            Ty::Bool => "Bool".into(),
            Ty::Float(32) => "(_ FloatingPoint 8 24)".into(),
            Ty::Float(_) => "(_ FloatingPoint 11 53)".into(),
            Ty::Str | Ty::String => {
                if self.declare("Text") {
                    self.send(TEXT);
                }
                "Text".into()
            }
            Ty::Ref(false, t) | Ty::Box(t) => self.sort_in(t, span, new)?,
            Ty::Ref(true, _) => return stop(span, "a `&mut` reference inside of another value"),
            Ty::Closure(..) => return stop(span, "a closure inside of another value"),
            Ty::Vec(t) | Ty::Slice(t) | Ty::Array(t, _) => {
                // The items are named first, as the list is named after them.
                let of = self.sort_in(t, span, new)?;
                let name = self.name_of("Seq", of.clone());
                if self.declare(&name) {
                    let fields = vec![
                        (format!("{name}_items"), format!("(Array Int {of})")),
                        (format!("{name}_len"), "Int".into()),
                    ];
                    new.push(Data {
                        cases: vec![(format!("mk{name}"), fields)],
                        name: name.clone(),
                    });
                }
                name
            }
            Ty::Never => self.sort_in(&Ty::unit(), span, new)?,
            Ty::Tuple(ts) => {
                let ts = ts.iter().map(|t| self.sort_in(t, span, new)).collect::<Res<Vec<_>>>()?;
                let name = self.name_of("Tup", ts.join(" "));
                if self.declare(&name) {
                    let fields =
                        ts.into_iter().enumerate().map(|(i, t)| (format!("{name}_{i}"), t));
                    let cases = vec![(format!("mk{name}"), fields.collect())];
                    new.push(Data { cases, name: name.clone() });
                }
                name
            }
            Ty::Adt(id, _) if !self.closed(*id) => {
                let name = format!("A{id}");
                if self.declare(&name) {
                    let program = self.program;
                    let at = new.len();
                    new.push(Data { name: name.clone(), cases: Vec::new() });
                    let mut cases = Vec::new();
                    for (v, variant) in program.adts[*id].variants.iter().enumerate() {
                        let mut fields = Vec::new();
                        for (i, (_, t)) in variant.fields.iter().enumerate() {
                            fields.push((format!("{name}_{v}_{i}"), self.sort_in(t, span, new)?));
                        }
                        cases.push((format!("mk{name}_{v}"), fields));
                    }
                    new[at].cases = cases;
                }
                name
            }
            _ => {
                let name = self.name_of("Other", format!("{ty:?}"));
                if self.declare(&name) {
                    self.send(&format!("(declare-sort {name} 0)"));
                }
                name
            }
        })
    }

    /// A short name for a long one.
    fn name_of(&mut self, kind: &str, of: String) -> String {
        let n = self.names.len();
        format!("{kind}{}", self.names.entry(format!("{kind} {of}")).or_insert(n))
    }

    fn open_up(&mut self, ty: &Ty, span: Span) -> Res<()> {
        match ty {
            Ty::Adt(id, _) if self.closed(*id) => stop(span, "a type with lists of itself inside"),
            _ => Ok(()),
        }
    }

    /// What makes a value of a type out of its parts.
    pub fn make(&mut self, ty: &Ty, variant: usize, parts: &[Term], span: Span) -> Res<Term> {
        self.open_up(ty, span)?;
        let sort = self.sort(ty, span)?;
        let name = match ty {
            Ty::Adt(..) => format!("mk{sort}_{variant}"),
            _ => format!("mk{sort}"),
        };
        Ok(if parts.is_empty() { t(name) } else { t(format!("({name} {})", parts.join(" "))) })
    }

    /// One part of a value.
    pub fn part(&mut self, of: &str, ty: &Ty, variant: usize, i: usize, span: Span) -> Res<Term> {
        self.open_up(ty, span)?;
        let sort = self.sort(ty, span)?;
        Ok(match ty {
            Ty::Adt(..) => t(format!("({sort}_{variant}_{i} {of})")),
            _ => t(format!("({sort}_{i} {of})")),
        })
    }
}
