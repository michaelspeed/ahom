//! What an editor wants to know about a program: the type of each expression, and where each name
//! is declared.

use crate::choices::{Choice, Kind, kind_of};
use crate::defs::{Checker, Def};
use crate::ty::Ty;
use ahom_syntax::Span;
use std::cell::RefCell;

#[derive(Default)]
pub struct Notes {
    pub types: Vec<(Span, String)>,
    /// A name, and where it is declared.
    pub links: Vec<(Span, Span)>,
    /// Where names are declared, whether anything uses them or not.
    pub declared: Vec<Span>,
    /// What kind of thing a name stands for.
    pub kinds: Vec<(Span, Kind)>,
    /// What could stand at the marked place.
    pub choices: Vec<Choice>,
}

/// Nothing is collected while this is `None`.
pub type Collector = Option<RefCell<Notes>>;

impl Checker<'_> {
    pub fn note_type(&self, span: Span, ty: &Ty) {
        if let Some(n) = &self.notes
            && *ty != Ty::Error
        {
            let text = self.show(ty);
            n.borrow_mut().types.push((span, text));
        }
    }

    pub fn note_link(&self, from: Span, to: Span, kind: Kind) {
        if let Some(n) = &self.notes
            && to != Span::default()
            && from.hi > from.lo
        {
            let mut n = n.borrow_mut();
            n.links.push((from, to));
            n.kinds.push((from, kind));
            n.kinds.push((to, kind));
        }
    }

    pub fn note_def(&self, from: Span, def: Def) {
        if self.notes.is_none() {
            return;
        }
        if let Some(to) = self.declared_at(def) {
            self.note_link(from, to, kind_of(def));
        } else if !matches!(def, Def::Error)
            && let Some(n) = &self.notes
        {
            n.borrow_mut().kinds.push((from, kind_of(def)));
        }
    }

    pub fn note_declared(&self, at: Span, kind: Kind) {
        if let Some(n) = &self.notes
            && at != Span::default()
        {
            let mut n = n.borrow_mut();
            n.declared.push(at);
            n.kinds.push((at, kind));
        }
    }

    /// Every item and field that the program declares.
    pub fn note_items(&self) {
        if self.notes.is_none() {
            return;
        }
        let note = |def| {
            if let Some(at) = self.declared_at(def) {
                self.note_declared(at, kind_of(def));
            }
        };
        for (i, f) in self.fns.iter().enumerate() {
            // What was derived has no name of its own in the source.
            if f.derived.is_some() {
                continue;
            }
            // A function of a layer has its name from the service.
            let service = f.layer.and_then(|l| self.layers[l].service);
            match service.and_then(|s| self.traits[self.services[s].of].fns.get(f.name.as_str())) {
                Some(of) => self.note_def(f.ast.name.span, Def::Fn(*of)),
                None => note(Def::Fn(i)),
            }
        }
        (0..self.layers.len()).for_each(|i| note(Def::Layer(i)));
        (0..self.consts.len()).for_each(|i| note(Def::Const(i)));
        (0..self.traits.len()).for_each(|i| note(Def::Trait(i)));
        (0..self.aliases.len()).for_each(|i| note(Def::Alias(i)));
        for (i, a) in self.adts.iter().enumerate() {
            // The struct behind a layer is not in the source.
            if self.layers.iter().any(|l| l.adt == i) {
                continue;
            }
            note(Def::Adt(i));
            for (j, v) in a.variants.iter().enumerate() {
                if a.is_enum {
                    note(Def::Variant(i, j));
                }
                v.fields.iter().for_each(|f| self.note_declared(f.name_span, Kind::Field));
            }
        }
    }

    pub fn declared_at(&self, def: Def) -> Option<Span> {
        Some(match def {
            Def::Adt(id) => self.adts[id].span,
            Def::Alias(id) => self.aliases[id].ast.name.span,
            Def::Trait(id) => self.traits[id].ast.name.span,
            Def::Service(id) => self.services[id].span,
            Def::Layer(id) => self.layers[id].ast.path.segments.last()?.ident.span,
            Def::Fn(id) => self.fns[id].ast.name.span,
            Def::Const(id) => self.consts[id].ast.name.span,
            Def::Variant(id, v) => self.variant_span(id, v),
            _ => return None,
        })
    }
}
