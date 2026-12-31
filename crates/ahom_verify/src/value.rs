//! Values that are only known by their properties.

use crate::smt::Term;
use ahom_check::tir::{FnId, LocalId};
use ahom_check::ty::Ty;
use std::rc::Rc;

pub type SlotId = usize;

/// A value. Whatever the solver can talk about is a term. The rest keeps the parts that are known.
#[derive(Clone, PartialEq, Debug)]
pub enum Val {
    T(Term, Ty),
    /// A `&mut`. A `&` is the value behind it, because nothing changes while it exists.
    Ref(Place),
    Tuple(Vec<Val>),
    /// A struct or enum, with its variant.
    Adt(Ty, usize, Vec<Val>),
    /// One of several variants of an enum, each with its condition and its fields.
    Either(Ty, Vec<(Term, usize, Vec<Val>)>),
    /// The end does not belong to it.
    Range(Option<Term>, Option<Term>, Ty),
    /// What is left of a list to walk, from the first position to the second.
    Iter(Src, Term, Term),
    Closure(usize, Rc<Vec<Kept>>),
    Fn(FnId),
    /// A `dyn Trait` that is known, with its table.
    Dyn(Box<Val>, usize),
    /// A function or closure from outside.
    Foreign,
    /// Nothing can be said about it. Holds the reason.
    Unknown(&'static str),
}

#[derive(Clone, PartialEq, Debug)]
pub enum Src {
    /// The solver's array with the items, and their type.
    Items(Term, Ty),
    /// References to the items of a list.
    Mut(Place),
}

/// A captured variable.
#[derive(Clone, PartialEq, Debug)]
pub struct Kept {
    pub local: LocalId,
    pub slot: SlotId,
    pub changes: bool,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Place {
    pub slot: SlotId,
    pub path: Vec<Step>,
    pub ty: Ty,
}

#[derive(Clone, PartialEq, Debug)]
pub enum Step {
    /// A field of a struct, a variant or a tuple of the given type.
    Field(Ty, usize, usize),
    Index(Term),
    /// Some items of a list: the first, and how many.
    Part(Term, Term),
    /// The value of a `dyn Trait`.
    Inner,
    /// The start of a range, or the position of an iterator.
    Start,
    /// The end of a range.
    End,
}

impl Place {
    pub fn then(&self, step: Step, ty: Ty) -> Place {
        let mut path = self.path.clone();
        path.push(step);
        Place { slot: self.slot, path, ty }
    }
}

/// What the variables hold at some point of the program.
#[derive(Clone)]
pub struct State {
    pub slots: Vec<Option<Rc<Val>>>,
    /// What has to be true to get here.
    pub path: Term,
    /// Nothing gets here.
    pub dead: bool,
    /// The number of the last turn whose `invariant`s it passed.
    pub turn: usize,
}

/// The variables of a call, by the slots that hold them.
pub type Frame = Vec<Option<SlotId>>;

/// Something that a loop changes: a part of a slot, or only the items of a list there.
#[derive(Clone, PartialEq, Debug)]
pub struct Write {
    pub slot: SlotId,
    pub path: Vec<Step>,
    pub items: bool,
}

/// The type of the items of a list.
pub fn item(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Vec(t) | Ty::Slice(t) | Ty::Array(t, _) => Some(t),
        Ty::Ref(_, t) | Ty::Box(t) => item(t),
        _ => None,
    }
}

/// The type behind references and boxes that values do not show.
pub fn bare(ty: &Ty) -> &Ty {
    match ty {
        Ty::Ref(_, t) | Ty::Box(t) => bare(t),
        t => t,
    }
}
