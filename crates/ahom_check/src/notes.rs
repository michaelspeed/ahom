//! What an editor wants to know about a program: the type of each expression, and where each name
//! is declared.

use crate::defs::{Checker, Def};
use crate::ty::Ty;
use ahom_syntax::Span;
use std::cell::RefCell;

#[derive(Default)]
pub struct Notes {
    pub types: Vec<(Span, String)>,
    /// A name, and where it is declared.
    pub links: Vec<(Span, Span)>,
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

    pub fn note_link(&self, from: Span, to: Span) {
        if let Some(n) = &self.notes
            && to != Span::default()
            && from.hi > from.lo
        {
            n.borrow_mut().links.push((from, to));
        }
    }

    pub fn note_def(&self, from: Span, def: Def) {
        if self.notes.is_none() {
            return;
        }
        let to = match def {
            Def::Adt(id) => self.adts[id].span,
            Def::Alias(id) => self.aliases[id].ast.name.span,
            Def::Trait(id) => self.traits[id].ast.name.span,
            Def::Service(id) => self.services[id].span,
            Def::Layer(id) => self.layers[id].ast.path.span,
            Def::Fn(id) => self.fns[id].ast.name.span,
            Def::Const(id) => self.consts[id].ast.name.span,
            Def::Variant(id, v) => self.variant_span(id, v),
            _ => return,
        };
        self.note_link(from, to);
    }
}
