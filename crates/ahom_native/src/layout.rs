//! How values are laid out in memory. `rt.rs` relies on the same rules.

use ahom_check::tir::{Adt, Bind, Capture, Program};
use ahom_check::ty::{Cap, Ty};
use cranelift_codegen::ir::{Type, types};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Debug, Default)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    /// Whether something has to happen when a value ends.
    pub drops: bool,
    /// Whether a copy of the bits is what `clone` gives.
    pub plain: bool,
    /// Where the fields of each variant are.
    pub fields: Vec<Vec<u64>>,
    /// Where a value with a destructor says that it is there. After a move this is zero.
    pub alive: Option<u64>,
}

pub struct Layouts<'p> {
    adts: &'p [Adt],
    pub captures: HashMap<usize, Vec<Capture>>,
    known: RefCell<HashMap<Ty, Rc<Layout>>>,
}

/// The type of a register that holds such a value, or `None` if it lives in memory.
pub fn reg(ty: &Ty) -> Option<Type> {
    Some(match ty {
        Ty::Int(t) if t.bits() < 128 => Type::int(t.bits() as u16).unwrap(),
        Ty::Float(32) => types::F32,
        Ty::Float(_) => types::F64,
        Ty::Bool => types::I8,
        Ty::Char => types::I32,
        Ty::Ref(_, to) if !is_unsized(to) => types::I64,
        Ty::Fn(..) | Ty::Ptr(..) => types::I64,
        _ => return None,
    })
}

/// Whether a function that returns this gives nothing back.
pub fn is_nothing(ty: &Ty) -> bool {
    ty.is_unit() || *ty == Ty::Never
}

pub fn is_unsized(ty: &Ty) -> bool {
    matches!(ty, Ty::Str | Ty::Slice(_) | Ty::Dyn(..))
}

pub fn up(at: u64, align: u64) -> u64 {
    at.div_ceil(align) * align
}

/// The type of a captured variable inside of a closure.
pub fn captured(c: &Capture) -> Ty {
    match c.how {
        Bind::Ref(m) => Ty::Ref(m, Box::new(c.ty.clone())),
        _ => c.ty.clone(),
    }
}

impl<'p> Layouts<'p> {
    pub fn new(program: &'p Program, captures: HashMap<usize, Vec<Capture>>) -> Layouts<'p> {
        Layouts { adts: &program.adts, captures, known: Default::default() }
    }

    pub fn of(&self, ty: &Ty) -> Rc<Layout> {
        if let Some(l) = self.known.borrow().get(ty) {
            return l.clone();
        }
        let l = Rc::new(self.work_out(ty));
        self.known.borrow_mut().insert(ty.clone(), l.clone());
        l
    }

    fn work_out(&self, ty: &Ty) -> Layout {
        let simple = |size, align| Layout { size, align, plain: true, ..Layout::default() };
        let owner = |size| Layout { size, align: 8, drops: true, ..Layout::default() };
        if let Some(r) = reg(ty) {
            return simple(r.bytes() as u64, r.bytes() as u64);
        }
        match ty {
            Ty::Int(_) => simple(16, 16),
            Ty::String | Ty::Vec(_) => owner(24),
            Ty::Ref(..) => simple(16, 8),
            Ty::Box(to) => owner(if is_unsized(to) { 16 } else { 8 }),
            Ty::Iter(_) => owner(48),
            Ty::Range(of) => {
                let of = self.of(of);
                simple(up(2 * of.size + 3, of.align), of.align)
            }
            Ty::Array(of, n) => {
                let of = self.of(of);
                let size = of.size.saturating_mul(n.len().unwrap());
                Layout {
                    size,
                    align: of.align,
                    drops: of.drops,
                    plain: of.plain,
                    ..Layout::default()
                }
            }
            Ty::Tuple(tys) => self.variants(std::slice::from_ref(tys), false),
            Ty::Adt(id, _) => {
                let adt = &self.adts[*id];
                let variants: Vec<Vec<Ty>> = adt
                    .variants
                    .iter()
                    .map(|v| v.fields.iter().map(|f| f.1.clone()).collect())
                    .collect();
                let mut l = self.variants(&variants, adt.is_enum);
                l.plain &= adt.glue[Cap::Clone as usize].is_none();
                if adt.destructor.is_some() {
                    l.alive = Some(l.size);
                    l.size = up(l.size + 1, l.align);
                    (l.drops, l.plain) = (true, false);
                }
                l
            }
            Ty::Closure(id, _) => {
                let tys = self.captures.get(id).map_or(&[][..], |c| c).iter().map(captured);
                self.variants(&[tys.collect()], false)
            }
            _ => simple(0, 1),
        }
    }

    /// An enum starts with the number of its variant.
    fn variants(&self, variants: &[Vec<Ty>], tag: bool) -> Layout {
        let first = if tag { 4 } else { 0 };
        let mut out = Layout { size: first, align: first.max(1), plain: true, ..Layout::default() };
        for tys in variants {
            let mut at = first;
            let mut fields = Vec::new();
            for t in tys {
                let l = self.of(t);
                at = up(at, l.align);
                fields.push(at);
                at = at.saturating_add(l.size);
                out.align = out.align.max(l.align);
                out.drops |= l.drops;
                out.plain &= l.plain;
            }
            out.size = out.size.max(at);
            out.fields.push(fields);
        }
        out.size = up(out.size, out.align);
        out
    }
}
