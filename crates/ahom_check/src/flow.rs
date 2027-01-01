//! Follows every way through a function, to check moves and borrows.
//!
//! The typed tree is turned into blocks of simple acts on places: copying, moving, borrowing and
//! so on. `moves.rs` finds values that are used after they were moved away, and `borrow.rs` finds
//! acts that disturb something while it is borrowed.

use crate::defs::Checker;
use crate::region::{Region, Regs, Shared, Slot};
use crate::tir::{
    self, Arm, BinOp, Bind, Capture, ClosureCode, Expr, ExprKind, FnId, LocalId, LoopId, Pat,
    PatKind, Stmt,
};
use crate::ty::{Cap, Ty};
use ahom_syntax::ast::UnOp;
use ahom_syntax::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Steps from a place to a part of it. All others are fields.
pub const NO_VALUE: &str = "this has no value to use here";

pub const UNBOX: usize = usize::MAX;
pub const DEREF: usize = usize::MAX - 1;
pub const INDEX: usize = usize::MAX - 2;

/// Variables from here on hold values that have no name in the source.
pub const UNNAMED: LocalId = 1 << 32;

/// The field of a variant, as a step. For structs it is the position of the field.
fn field(variant: usize, i: usize) -> usize {
    variant << 16 | i
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind {
    Copy,
    /// Holds whether the value could be cloned instead.
    Move(bool),
    /// Needs only the part itself, not everything in it.
    Look,
    Write,
    /// A new variable without a value.
    Declare,
    /// Holds the position in `Flow::loans`.
    Borrow(usize),
    /// The variable ends here.
    End,
    /// Something computed before is still needed.
    Hold,
    /// Code of the program runs because the value ends, unless it was moved away.
    Drop,
    /// A pattern took a linear value apart.
    Spent,
    /// The variable only looks at a linear value, while a guard decides.
    Peek,
}

#[derive(Clone, Debug)]
pub struct Act {
    pub kind: Kind,
    pub root: LocalId,
    pub path: Vec<usize>,
    /// How many steps lead to a part that can be moved on its own.
    pub exact: usize,
    pub span: Span,
}

#[derive(Default)]
pub struct Block {
    pub acts: Vec<Act>,
    pub next: Vec<usize>,
}

pub struct Loan {
    pub root: LocalId,
    pub path: Vec<usize>,
    pub mutable: bool,
    pub region: Region,
    pub span: Span,
}

#[derive(Clone)]
pub struct Place {
    pub root: LocalId,
    pub path: Vec<usize>,
    exact: usize,
    /// The references on the way to it: whether each is a `&mut`, and its region.
    through: Vec<(bool, Region)>,
    regs: Regs,
}

struct Loop {
    id: LoopId,
    /// Where `continue` and `break` lead.
    next: usize,
    end: usize,
    scopes: usize,
    regs: Regs,
    ty: Ty,
}

pub struct Flow<'c, 'a> {
    /// Whether the regions being made belong to the result of a call.
    pub gives: bool,
    pub ck: &'c Checker<'a>,
    pub shared: &'c Shared,
    pub blocks: Vec<Block>,
    at: usize,
    loops: Vec<Loop>,
    /// The variables that end with each block of the source around the current point.
    scopes: Vec<Vec<LocalId>>,
    /// Variables that only take one value.
    pub fixed: BTreeSet<LocalId>,
    pub diags: Vec<Diagnostic>,

    pub regions: usize,
    /// What is borrowed for the first is also needed for the second.
    pub links: Vec<(Region, Region, Span)>,
    pub loans: Vec<Loan>,
    pub vars: HashMap<LocalId, Regs>,
    /// Where closures borrow.
    pub captured_at: Vec<Span>,
    /// Those that hold references, and whose end runs code of the program.
    pub droppers: HashSet<LocalId>,
    /// Names of patterns whose guards are being looked at.
    guarded: Vec<LocalId>,
    /// The ones that hold linear values, and where they are declared.
    pub linear: BTreeMap<LocalId, Span>,
    /// How variables from outside a closure are reached.
    outer: HashMap<LocalId, Vec<(bool, Region)>>,
    /// Regions that go on after the end of the body, and which may be linked to which.
    pub universals: Vec<Region>,
    pub allowed: Vec<(Region, Region)>,
    /// The ones of the result, and the one that stands for all type parameters.
    pub results: Vec<Region>,
    pub general: Option<Region>,
    /// In a closure, what belongs to the type parameters of the function around it. That lives
    /// longer than anything the closure knows of.
    pub around: Option<Region>,
    /// How many bounds of an `impl` are being followed.
    pub depth: usize,
    /// Where a function keeps a reference that ends with the call.
    pub short: Vec<Span>,
    ret: (Regs, Ty),
    unnamed: LocalId,
    /// For new links.
    pub span: Span,
}

/// Checks the body of a function, and of every closure in it.
pub fn check_fn(
    ck: &Checker,
    shared: &Shared,
    id: FnId,
    f: &mut tir::Fn,
    out: &mut Vec<Diagnostic>,
) {
    let mut flow = Flow::new(ck, shared);
    let tys: Vec<Ty> = f.params.iter().map(|p| p.ty.clone()).collect();
    let ret = ck.normalize(&ck.fns[id].ret);
    flow.span = ck.fns[id].span;
    let (params, result) = flow.header(id, &tys, &ret);
    // A trait's function without a body.
    if matches!(f.body.expr.kind, ExprKind::Error) {
        out.append(&mut flow.diags);
        return;
    }
    for (local, e) in &mut f.olds {
        let regs = flow.value(e);
        flow.named(*local, &e.ty, &regs, e.span);
    }
    flow.ret = (result, ret);
    flow.body(&mut f.params, params, &mut f.body.expr);
    flow.finish(BTreeSet::new(), out);
}

pub fn check_body(ck: &Checker, shared: &Shared, e: &mut Expr, out: &mut Vec<Diagnostic>) {
    let mut flow = Flow::new(ck, shared);
    let regs = flow.slots(&e.ty).iter().map(|_| flow.universal()).collect();
    flow.ret = (regs, e.ty.clone());
    flow.body(&mut [], Vec::new(), e);
    flow.finish(BTreeSet::new(), out);
}

impl<'c, 'a> Flow<'c, 'a> {
    fn new(ck: &'c Checker<'a>, shared: &'c Shared) -> Self {
        Flow {
            gives: false,
            ck,
            shared,
            blocks: vec![Block::default()],
            at: 0,
            loops: Vec::new(),
            scopes: vec![Vec::new()],
            fixed: BTreeSet::new(),
            diags: Vec::new(),
            regions: 0,
            links: Vec::new(),
            loans: Vec::new(),
            vars: HashMap::new(),
            captured_at: Vec::new(),
            droppers: HashSet::new(),
            guarded: Vec::new(),
            linear: BTreeMap::new(),
            outer: HashMap::new(),
            universals: Vec::new(),
            allowed: Vec::new(),
            results: Vec::new(),
            general: None,
            around: None,
            depth: 0,
            short: Vec::new(),
            ret: (Vec::new(), Ty::unit()),
            unnamed: UNNAMED,
            span: Span::default(),
        }
    }

    fn body(&mut self, params: &mut [Pat], regs: Vec<Regs>, e: &mut Expr) {
        for (p, regs) in params.iter().zip(regs) {
            let place = self.keep(regs, p.span);
            self.dropper(place.root, &p.ty);
            self.linear_variable(place.root, &p.ty, p.span);
            self.bind(p, &place, true);
        }
        let v = self.value(e);
        self.give(&v, &e.ty, e.span);
        self.end_scopes(0, &[], e.span);
    }

    fn finish(mut self, set: BTreeSet<LocalId>, out: &mut Vec<Diagnostic>) {
        let before = self.diags.len();
        self.check_moves(set);
        self.check_linear();
        if self.diags.len() == before {
            self.check_borrows();
        }
        for d in self.diags {
            if !out.iter().any(|o| o.span == d.span && o.code == d.code) {
                out.push(d);
            }
        }
    }

    // Blocks

    fn block(&mut self) -> usize {
        self.blocks.push(Block::default());
        self.blocks.len() - 1
    }

    fn edge(&mut self, from: usize, to: usize) {
        self.blocks[from].next.push(to);
    }

    /// Goes on in a new block that follows the current one.
    fn step(&mut self) -> usize {
        let next = self.block();
        self.edge(self.at, next);
        self.at = next;
        next
    }

    /// Leaves for `to`. What is written after this never runs.
    fn leave(&mut self, to: Option<usize>) {
        if let Some(to) = to {
            self.edge(self.at, to);
        }
        self.at = self.block();
    }

    fn act(&mut self, kind: Kind, p: &Place, span: Span) {
        if matches!(kind, Kind::Move(_)) && self.guarded.contains(&p.root) {
            let message = "a guard cannot move a value out of what is matched";
            let d = Diagnostic::error("E0402", span, message)
                .help("borrow it with `&`: the guard may still decide against this arm");
            self.diags.push(d);
        }
        let act = Act { kind, root: p.root, path: p.path.clone(), exact: p.exact, span };
        self.blocks[self.at].acts.push(act);
    }

    pub fn whole(&mut self, kind: Kind, root: LocalId, span: Span) {
        let act = Act { kind, root, path: Vec::new(), exact: 0, span };
        self.blocks[self.at].acts.push(act);
    }

    /// Ends all variables of the scopes from `depth` on, while `regs` are still needed. The
    /// scopes stay, since other ways may lead through them.
    fn end_scopes(&mut self, depth: usize, regs: &[Region], span: Span) {
        let held = self.hold(regs, span);
        let ended: Vec<LocalId> = self.scopes[depth..].iter().flatten().rev().copied().collect();
        for id in ended {
            if self.droppers.contains(&id) {
                self.whole(Kind::Drop, id, span);
            }
            self.whole(Kind::End, id, span);
        }
        self.needed(held, span);
    }

    fn scoped(&mut self, span: Span, f: impl FnOnce(&mut Self) -> Regs) -> Regs {
        self.scopes.push(Vec::new());
        let regs = f(self);
        self.end_scopes(self.scopes.len() - 1, &regs, span);
        self.scopes.pop();
        regs
    }

    // Values

    /// Stores regions until `needed`, so that they count in between.
    fn hold(&mut self, regs: &[Region], span: Span) -> Option<LocalId> {
        if regs.is_empty() {
            return None;
        }
        self.unnamed += 1;
        self.vars.insert(self.unnamed, regs.to_vec());
        self.whole(Kind::Write, self.unnamed, span);
        Some(self.unnamed)
    }

    fn needed(&mut self, held: Option<LocalId>, span: Span) {
        if let Some(id) = held {
            self.whole(Kind::Hold, id, span);
        }
    }

    /// Ends several holds at once. No borrow in `regs` is lost before the next act, which has to
    /// store what was computed.
    fn settle(&mut self, held: Vec<Option<LocalId>>, regs: &[Region], span: Span) {
        if held.iter().any(Option::is_some) {
            let last = self.hold(regs, span);
            held.into_iter().for_each(|h| self.needed(h, span));
            self.needed(last, span);
        }
    }

    /// Stores a value without a name. It ends with the block around it.
    fn keep(&mut self, regs: Regs, span: Span) -> Place {
        self.unnamed += 1;
        let root = self.unnamed;
        self.vars.insert(root, regs.clone());
        self.whole(Kind::Write, root, span);
        self.scopes.last_mut().unwrap().push(root);
        Place { root, path: Vec::new(), exact: 0, through: Vec::new(), regs }
    }

    fn dropper(&mut self, id: LocalId, ty: &Ty) {
        let held = self.vars.get(&id).is_some_and(|r| !r.is_empty());
        if held && self.ck.ends_with_code(ty, &mut Vec::new()) {
            self.droppers.insert(id);
        }
    }

    fn local(&mut self, id: LocalId, ty: &Ty) -> Place {
        if !self.vars.contains_key(&id) {
            let regs = self.fresh(ty);
            self.vars.insert(id, regs);
        }
        let through = self.outer.get(&id).cloned().unwrap_or_default();
        let regs = self.vars[&id].clone();
        Place { root: id, path: Vec::new(), exact: 0, through, regs }
    }

    /// Gives a new variable its value.
    fn named(&mut self, id: LocalId, ty: &Ty, from: &[Region], span: Span) {
        let p = self.local(id, ty);
        self.dropper(id, ty);
        self.linear_variable(id, ty, span);
        self.pass(from, &p.regs, ty);
        self.act(Kind::Write, &p, span);
        let scope = self.scopes.last_mut().unwrap();
        if !scope.contains(&id) {
            scope.push(id);
        }
    }

    fn part(&self, p: &Place, step: usize, regs: Regs) -> Place {
        let mut out = p.clone();
        out.path.push(step);
        if p.exact == p.path.len() && step != DEREF && step != INDEX {
            out.exact += 1;
        }
        out.regs = regs;
        out
    }

    fn field(&mut self, p: &Place, of: &Ty, variant: usize, i: usize, ty: &Ty) -> Place {
        let regs = self.field_regs(of, &p.regs, variant, i, ty);
        self.part(p, field(variant, i), regs)
    }

    fn target(&self, p: &Place, of: &Ty) -> Place {
        match of {
            Ty::Ref(m, _) => {
                let mut out = self.part(p, DEREF, p.regs.get(1..).unwrap_or(&[]).to_vec());
                out.through.extend(p.regs.first().map(|r| (*m, *r)));
                out
            }
            _ => self.part(p, UNBOX, p.regs.clone()),
        }
    }

    fn borrow(&mut self, p: &Place, mutable: bool, span: Span) -> Regs {
        let region = self.region();
        for (exclusive, r) in p.through.iter().rev() {
            self.link(*r, region);
            if !exclusive {
                break;
            }
        }
        // Nothing can disturb what is behind a `&`.
        if p.through.iter().all(|t| t.0) {
            let (root, path) = (p.root, p.path.clone());
            self.loans.push(Loan { root, path, mutable, region, span });
            self.act(Kind::Borrow(self.loans.len() - 1), p, span);
        } else {
            self.act(Kind::Look, p, span);
        }
        [region].into_iter().chain(p.regs.iter().copied()).collect()
    }

    fn read(&mut self, p: &Place, ty: &Ty, moves: bool, span: Span) -> Regs {
        let kind = if moves && p.exact == p.path.len() {
            Kind::Move(self.ck.has(ty, Cap::Clone, false))
        } else {
            Kind::Copy
        };
        self.act(kind, p, span);
        p.regs.clone()
    }

    /// Follows a place, and everything that is computed on the way to it.
    fn place(&mut self, e: &mut Expr) -> Place {
        let ty = e.ty.clone();
        match &mut e.kind {
            ExprKind::Local(id) => {
                let p = self.local(*id, &ty);
                self.dropper(*id, &ty);
                p
            }
            ExprKind::Field(inner, i) => {
                let p = self.place(inner);
                self.field(&p, &inner.ty, 0, *i, &ty)
            }
            // Nobody knows how long this lives. The program promised that it is long enough.
            ExprKind::Deref(inner) if matches!(inner.ty, Ty::Ptr(..)) => {
                let p = self.place(inner);
                let mut out = self.keep(Vec::new(), e.span);
                out.path.push(DEREF);
                out.through = vec![(false, self.region())];
                out.regs = self.fresh(&ty);
                self.act(Kind::Copy, &p, e.span);
                out
            }
            ExprKind::Deref(inner) => {
                let p = self.place(inner);
                self.target(&p, &inner.ty)
            }
            ExprKind::Index(inner, i) | ExprKind::Slice(inner, i) => {
                let p = self.place(inner);
                self.value(i);
                self.part(&p, INDEX, p.regs.clone())
            }
            _ => {
                let regs = self.value(e);
                let p = self.keep(regs, e.span);
                self.dropper(p.root, &ty);
                self.linear_variable(p.root, &ty, e.span);
                p
            }
        }
    }

    /// Follows expressions whose values are used together afterwards.
    fn all<'e>(&mut self, es: impl IntoIterator<Item = &'e mut Expr>, span: Span) -> Vec<Regs> {
        let mut es: Vec<&mut Expr> = es.into_iter().collect();
        // `v.push(v.len())`: the first argument is only borrowed once the others are there.
        let late =
            es.len() > 1 && matches!(&es[0].kind, ExprKind::Ref(true, place) if simple(place));
        let mut out = vec![Vec::new(); es.len()];
        let mut held = Vec::new();
        for i in usize::from(late)..es.len() {
            out[i] = self.value(es[i]);
            if i + 1 < es.len() || late {
                held.push(self.hold(&out[i], es[i].span));
            }
        }
        if late {
            out[0] = self.value(es[0]);
        }
        self.settle(held, &out.concat(), span);
        out
    }

    /// Follows an expression whose value is used. Gives a region for each slot of its type.
    pub fn value(&mut self, e: &mut Expr) -> Regs {
        let outer = self.at(e.span);
        let regs = self.value_of(e);
        self.at(outer);
        regs
    }

    fn value_of(&mut self, e: &mut Expr) -> Regs {
        let span = e.span;
        let ty = e.ty.clone();
        self.linear_type(&ty, span);
        if e.kind.is_place() {
            let moves = e.moves;
            let p = self.place(e);
            return self.read(&p, &ty, moves, span);
        }
        match &mut e.kind {
            ExprKind::Ref(m, inner) => {
                let p = self.place(inner);
                self.borrow(&p, *m, inner.span)
            }
            ExprKind::Assign(op, place, value) => {
                let v = self.value(value);
                let held = self.hold(&v, span);
                let p = self.place(place);
                self.needed(held, span);
                if op.is_some() {
                    self.act(Kind::Copy, &p, place.span);
                } else {
                    // The old value ends here.
                    if self.droppers.contains(&p.root) {
                        self.act(Kind::Drop, &p, place.span);
                    }
                    self.pass(&v, &p.regs, &place.ty);
                }
                self.act(Kind::Write, &p, place.span);
                Vec::new()
            }
            // Each part is written out before the next one is computed.
            ExprKind::Text(parts) => {
                for p in parts {
                    if let tir::TextPart::Value { expr, .. } = p {
                        self.value(expr);
                    }
                }
                Vec::new()
            }
            ExprKind::Tuple(es) => self.all(es, span).concat(),
            ExprKind::Array(es) => {
                let out = self.fresh(&ty);
                for v in self.all(es, span) {
                    self.pass(&v, &out, &ty);
                }
                out
            }
            ExprKind::Adt { variant, fields, base, .. } => {
                let out = self.fresh(&ty);
                let vs = self.all(fields.iter_mut().map(|f| &mut f.1), span);
                for ((i, e), v) in fields.iter().zip(vs) {
                    let to = self.field_regs(&ty, &out, *variant, *i, &e.ty);
                    self.pass(&v, &to, &e.ty);
                }
                if let Some(b) = base {
                    let span = b.expr.span;
                    let mut held = vec![self.hold(&out, span)];
                    let p = self.place(&mut b.expr);
                    for (i, field_ty, moves) in &b.fields {
                        let part = self.field(&p, &ty, 0, *i, field_ty);
                        let v = self.read(&part, field_ty, *moves, span);
                        let to = self.field_regs(&ty, &out, 0, *i, field_ty);
                        self.pass(&v, &to, field_ty);
                        held.push(self.hold(&v, span));
                    }
                    self.settle(held, &out, span);
                }
                out
            }
            ExprKind::Call(id, targs, args) => {
                let vs = self.all(args.iter_mut(), span);
                let tys: Vec<Ty> = args.iter().map(|a| a.ty.clone()).collect();
                self.linear_call(*id, targs, span);
                let out = self.call(*id, targs, &vs, &tys, &ty);
                self.returned(&ty, out)
            }
            ExprKind::Builtin(tir::Builtin::SizeOf, _) => Vec::new(),
            ExprKind::Builtin(b, args) => {
                let vs = self.all(args.iter_mut(), span);
                let tys: Vec<Ty> = args.iter().map(|a| a.ty.clone()).collect();
                let out = self.builtin(*b, &vs, &tys, &ty);
                self.returned(&ty, out)
            }
            ExprKind::CallValue(f, args) => {
                let vs = self.all(args.iter_mut().chain([&mut **f]), span);
                let (on, args) = vs.split_last().unwrap();
                let out = self.fresh(&ty);
                let exact = self.slots(&ty);
                // A type parameter in the result cannot hold a reference that only lasts for this
                // call, because it was chosen before.
                let long = self.from_params(&ty);
                for (from, to) in self.through(&f.ty, on, &args.concat(), &out) {
                    if let Some(general) = self.general.or(self.around)
                        && out.iter().zip(&long).any(|(r, long)| *r == to && *long)
                        && !matches!(f.ty, Ty::Closure(..))
                    {
                        self.link(general, to);
                        continue;
                    }
                    self.link(from, to);
                    if out.iter().zip(&exact).any(|(r, exact)| *r == to && *exact) {
                        self.link(to, from);
                    }
                }
                self.returned(&ty, out)
            }
            ExprKind::CallDyn(_, args) => {
                let vs = self.all(args.iter_mut(), span);
                // What a `dyn Trait<T>` is given may stay in it.
                let inside: Regs = vs[0].iter().skip(2).copied().collect();
                for v in &vs[1..] {
                    for (a, b) in v.iter().flat_map(|a| inside.iter().map(move |b| (*a, *b))) {
                        self.link(a, b);
                    }
                }
                let out = self.fresh(&ty);
                let exact = self.slots(&ty);
                for (i, to) in out.iter().enumerate() {
                    for (j, from) in vs.iter().flatten().enumerate() {
                        self.link(*from, *to);
                        if exact[i] && j > 0 {
                            self.link(*to, *from);
                        }
                    }
                }
                self.returned(&ty, out)
            }
            ExprKind::ToDyn(inner, _) => {
                let v = self.value(inner);
                self.to_dyn(&v, &inner.ty, &ty)
            }
            ExprKind::Unsize(inner) => {
                let v = self.value(inner);
                if v.len() == self.slots(&ty).len() { v } else { self.fresh(&ty) }
            }
            ExprKind::Closure { id, captures, code } => {
                let out = self.captures(captures);
                if let Some(code) = code {
                    self.closure(*id, captures, code);
                }
                out
            }
            ExprKind::Block(stmts, tail) => self.scoped(end(span), |s| {
                for st in stmts {
                    s.stmt(st);
                }
                match tail {
                    Some(e) => s.value(e),
                    None => Vec::new(),
                }
            }),
            ExprKind::Let(..)
            | ExprKind::Unary(UnOp::Not, _)
            | ExprKind::Binary(BinOp::And | BinOp::Or | BinOp::Implies, ..) => {
                let (yes, no) = self.condition(e);
                let end = self.block();
                self.edge(yes, end);
                self.edge(no, end);
                self.at = end;
                Vec::new()
            }
            ExprKind::If(c, a, b) => {
                let out = self.fresh(&ty);
                self.scoped(end(span), |s| {
                    let (yes, no) = s.condition(c);
                    s.at = yes;
                    let v = s.value(a);
                    s.pass(&v, &out, &ty);
                    let yes = std::mem::replace(&mut s.at, no);
                    if let Some(b) = b {
                        let v = s.value(b);
                        s.pass(&v, &out, &ty);
                    }
                    let end = s.step();
                    s.edge(yes, end);
                    out
                })
            }
            ExprKind::Match(subject, arms) => {
                let p = self.place(subject);
                let out = self.fresh(&ty);
                let end = self.block();
                for arm in arms {
                    self.arm(arm, &p, &out, &ty, end);
                }
                self.at = end;
                out
            }
            ExprKind::Loop(id, body) => {
                let out = self.fresh(&ty);
                let head = self.step();
                let end = self.block();
                self.enter(*id, head, end, out.clone(), ty.clone());
                self.value(body);
                self.loops.pop();
                self.edge(self.at, head);
                self.at = end;
                out
            }
            ExprKind::While(id, c, body) => {
                let head = self.step();
                let after = self.block();
                self.enter(*id, head, after, Vec::new(), Ty::unit());
                self.scopes.push(Vec::new());
                let depth = self.scopes.len() - 1;
                let (yes, no) = self.condition(c);
                self.at = no;
                self.end_scopes(depth, &[], end(span));
                self.edge(self.at, after);
                self.at = yes;
                self.value(body);
                self.end_scopes(depth, &[], end(span));
                self.scopes.pop();
                self.loops.pop();
                self.edge(self.at, head);
                self.at = after;
                Vec::new()
            }
            ExprKind::For { id, pat, iter, body } => {
                let v = self.value(iter);
                let held = self.hold(&v, iter.span);
                let items = match iter.ty {
                    Ty::Iter(_) => v[1..].to_vec(),
                    _ => v,
                };
                let head = self.step();
                self.needed(held, iter.span);
                let after = self.block();
                self.edge(head, after);
                self.step();
                self.enter(*id, head, after, Vec::new(), Ty::unit());
                self.scoped(end(span), |s| {
                    let p = s.keep(items, pat.span);
                    s.bind(pat, &p, true);
                    s.value(body);
                    Vec::new()
                });
                self.loops.pop();
                self.edge(self.at, head);
                self.at = after;
                Vec::new()
            }
            ExprKind::Break(id, v) => {
                let id = *id;
                let given = v.as_mut().map(|v| self.value(v)).unwrap_or_default();
                let found = self.loops.iter().rev().find(|l| l.id == id);
                let found = found.map(|l| (l.end, l.scopes, l.regs.clone(), l.ty.clone()));
                if let Some((end, depth, regs, ty)) = found {
                    self.pass(&given, &regs, &ty);
                    self.end_scopes(depth, &given, span);
                    self.leave(Some(end));
                } else {
                    self.leave(None);
                }
                Vec::new()
            }
            ExprKind::Continue(id) => {
                let found = self.loops.iter().rev().find(|l| l.id == *id);
                if let Some((next, depth)) = found.map(|l| (l.next, l.scopes)) {
                    self.end_scopes(depth, &[], span);
                    self.leave(Some(next));
                } else {
                    self.leave(None);
                }
                Vec::new()
            }
            ExprKind::Return(v) => {
                if let Some(v) = v {
                    let regs = self.value(v);
                    self.give(&regs, &v.ty, v.span);
                }
                self.end_scopes(0, &[], span);
                self.leave(None);
                Vec::new()
            }
            // For what no other check has a message for, such as calling `continue`.
            ExprKind::Error => {
                let d = Diagnostic::error("E0201", span, NO_VALUE);
                self.diags.push(d);
                Vec::new()
            }
            // The values that a message shows are only read when it is made.
            ExprKind::Assert(c) => {
                self.value(&mut c.expr);
                Vec::new()
            }
            ExprKind::LoopCheck(c) => {
                for c in c.invariants.iter_mut().chain(&mut c.decreases) {
                    self.value(&mut c.expr);
                }
                Vec::new()
            }
            _ => {
                let vs = self.all(e.children(), span);
                let out = self.fresh(&ty);
                for v in vs {
                    self.pass(&v, &out, &ty);
                }
                self.returned(&ty, out)
            }
        }
    }

    /// After a call. One that never returns ends the way.
    fn returned(&mut self, ty: &Ty, regs: Regs) -> Regs {
        if *ty == Ty::Never {
            self.leave(None);
        }
        regs
    }

    fn enter(&mut self, id: LoopId, next: usize, end: usize, regs: Regs, ty: Ty) {
        self.loops.push(Loop { id, next, end, scopes: self.scopes.len(), regs, ty });
    }

    /// Hands the result of the body to its caller.
    fn give(&mut self, regs: &[Region], from: &Ty, span: Span) {
        if *from == Ty::Never {
            return;
        }
        let outer = self.at(span);
        let (to, ty) = self.ret.clone();
        self.pass(regs, &to, &ty);
        self.at(outer);
    }

    fn to_dyn(&mut self, regs: &[Region], from: &Ty, to: &Ty) -> Regs {
        let out = self.fresh(to);
        let (skip, inner, goal) = match (from, to) {
            (Ty::Ref(_, a), Ty::Ref(_, b)) => {
                self.link(regs[0], out[0]);
                (1, &**a, &**b)
            }
            (Ty::Box(a), Ty::Box(b)) => (0, &**a, &**b),
            _ => return out,
        };
        let (held, slots) = (&regs[skip..], &out[skip..]);
        for h in held {
            for (i, s) in slots.iter().enumerate() {
                self.link(*h, *s);
                // Only what the trait takes can be put in.
                if i > 0 {
                    self.link(*s, *h);
                }
            }
        }
        if let Ty::Dyn(tr, assoc) = goal
            && (crate::ty::FN..=crate::ty::FN_ONCE).contains(&tr.id)
        {
            let ret = assoc.first().map_or(Ty::unit(), |a| a.1.clone());
            let mut inst = self.inst(&[], Vec::new());
            self.used_as(inner, held, &tr.args[0], &ret, &mut inst);
        }
        out
    }

    // Closures

    fn captures(&mut self, captures: &[Capture]) -> Regs {
        let mut out = Vec::new();
        let mut held = Vec::new();
        for c in captures {
            let p = self.local(c.local, &c.ty);
            let regs = match c.how {
                Bind::Ref(m) => {
                    self.captured_at.push(c.span);
                    self.borrow(&p, m, c.span)
                }
                _ => self.read(&p, &c.ty, c.how == Bind::Move, c.span),
            };
            held.push(self.hold(&regs, c.span));
            out.extend(regs);
        }
        self.settle(held, &out, self.span);
        out
    }

    /// Checks the code of a closure, and remembers how it links what it is given.
    fn closure(&mut self, id: usize, captures: &[Capture], code: &mut ClosureCode) {
        let mut inner = Flow::new(self.ck, self.shared);
        inner.unnamed = self.unnamed + (1 << 20);
        inner.fixed = self.fixed.clone();
        let this = inner.universal();
        let around = inner.universal();
        inner.around = Some(around);
        let mut slots: Vec<(Region, Slot)> = Vec::new();
        let mut count = 0;
        for c in captures {
            let (through, held) = inner.captured(c.how, &c.ty, code.kind, this);
            for r in &held {
                slots.push((*r, Slot::Capture(count)));
                count += 1;
            }
            let skip = usize::from(matches!(c.how, Bind::Ref(_)));
            inner.vars.insert(c.local, held[skip..].to_vec());
            if through.is_empty() {
                inner.scopes[0].push(c.local);
            } else {
                inner.outer.insert(c.local, through);
            }
        }
        let mut params = Vec::new();
        let mut count = 0;
        for p in &code.params {
            let regs: Regs = inner.slots(&p.ty).iter().map(|_| inner.universal()).collect();
            for r in &regs {
                slots.push((*r, Slot::Param(count)));
                count += 1;
            }
            params.push(regs);
        }
        let ret = code.body.ty.clone();
        let ret = if ret == Ty::Never { ret } else { self.ck.closure_ret(id).unwrap_or(ret) };
        let regs: Regs = inner.slots(&ret).iter().map(|_| inner.universal()).collect();
        slots.extend(regs.iter().enumerate().map(|(i, r)| (*r, Slot::Result(i))));
        inner.ret = (regs, ret);
        inner.body(&mut code.params, params, &mut code.body);
        let links = inner.links_between(this, &slots);
        inner.allowed.extend(slots.iter().map(|s| (around, s.0)));
        self.shared.closures.borrow_mut().insert(id, links);
        let set = self.fixed.clone();
        inner.finish(set, &mut self.diags);
    }

    /// The links from slot to slot that the code makes. All of them are allowed, except that
    /// nothing may keep what only lasts for one call.
    fn links_between(&mut self, this: Region, slots: &[(Region, Slot)]) -> Vec<(Slot, Slot)> {
        let mut out = Vec::new();
        for (a, from) in slots {
            for r in self.reached(*a) {
                if let Some((b, to)) = slots.iter().find(|s| s.0 == r && s.0 != *a) {
                    out.push((*from, *to));
                    self.allowed.push((*a, *b));
                }
            }
        }
        debug_assert!(slots.iter().all(|s| s.0 != this));
        out
    }

    // Statements and conditions

    fn stmt(&mut self, s: &mut Stmt) {
        match s {
            Stmt::Expr(e) if e.kind.is_place() && !e.moves => {
                self.place(e);
            }
            Stmt::Expr(e) => {
                self.value(e);
                self.linear_unused(&e.ty.clone(), e.span);
            }
            Stmt::Defer(..) | Stmt::RunDefers(_) => unreachable!("`fail::expand` replaces it"),
            Stmt::Declare { local, mutable, span } => {
                if !*mutable {
                    self.fixed.insert(*local);
                }
                self.whole(Kind::Declare, *local, *span);
                self.scopes.last_mut().unwrap().push(*local);
            }
            Stmt::Let { pat, init, els } => {
                let outer = self.at(init.span);
                let p = self.place(init);
                if let Some(els) = els {
                    self.test(pat, &p);
                    let from = self.at;
                    self.step();
                    self.linear_missed(pat, &p);
                    self.value(els);
                    self.at = from;
                    self.step();
                }
                self.bind(pat, &p, true);
                self.at(outer);
            }
        }
    }

    /// Follows a condition. Gives the ends of the ways on which it is true and false.
    fn condition(&mut self, e: &mut Expr) -> (usize, usize) {
        match &mut e.kind {
            ExprKind::Let(pat, e) => {
                let p = self.place(e);
                self.test(pat, &p);
                let from = self.at;
                let no = self.step();
                self.linear_missed(pat, &p);
                self.at = from;
                self.step();
                self.bind(pat, &p, true);
                (self.at, no)
            }
            ExprKind::Unary(UnOp::Not, e) if e.ty == Ty::Bool => {
                let (yes, no) = self.condition(e);
                (no, yes)
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies), a, b) => {
                let op = *op;
                let (mut yes, mut no) = self.condition(a);
                if op == BinOp::Implies {
                    (yes, no) = (no, yes);
                }
                // One of the two decides already. The other goes on with `b`.
                let and = op == BinOp::And;
                let (go, done) = if and { (yes, no) } else { (no, yes) };
                self.at = go;
                let (yes, no) = self.condition(b);
                let (open, same) = if and { (yes, no) } else { (no, yes) };
                let end = self.block();
                self.edge(done, end);
                self.edge(same, end);
                if and { (open, end) } else { (end, open) }
            }
            ExprKind::Unary(UnOp::Not, inner) => {
                self.value(inner);
                self.fork()
            }
            _ => {
                self.value(e);
                self.fork()
            }
        }
    }

    fn fork(&mut self) -> (usize, usize) {
        let from = self.at;
        let yes = self.step();
        self.at = from;
        (yes, self.step())
    }

    /// Follows one arm. Afterwards, `at` is where the value did not fit.
    fn arm(&mut self, arm: &mut Arm, p: &Place, out: &Regs, ty: &Ty, after: usize) {
        self.test(&arm.pat, p);
        let from = self.at;
        let mut no = vec![self.step()];
        self.linear_missed(&arm.pat, p);
        self.at = from;
        self.step();
        self.scoped(end(arm.body.span), |s| {
            if let Some(g) = &mut arm.guard {
                // Names are only borrowed until the guard has decided.
                s.bind(&arm.pat, p, false);
                s.linear_peek(&arm.pat);
                let outer = s.guarded.len();
                names(&arm.pat, &mut s.guarded);
                let (yes, failed) = s.condition(g);
                s.guarded.truncate(outer);
                no.push(failed);
                s.at = yes;
            }
            s.bind(&arm.pat, p, true);
            let v = s.value(&mut arm.body);
            s.pass(&v, out, ty);
            v
        });
        self.edge(self.at, after);
        self.at = self.block();
        for from in no {
            self.edge(from, self.at);
        }
    }

    /// What has to be there to see whether a pattern fits.
    fn test(&mut self, pat: &Pat, p: &Place) {
        match &pat.kind {
            PatKind::Wild | PatKind::Bind(_, _, None) => {}
            PatKind::Bind(_, _, Some(sub)) => self.test(sub, p),
            PatKind::Lit(_) | PatKind::Range(..) => self.act(Kind::Copy, p, pat.span),
            PatKind::Deref(sub) => {
                self.act(Kind::Look, p, pat.span);
                self.test(sub, &self.target(p, &pat.ty));
            }
            PatKind::Variant(adt, ..) => {
                if self.ck.adts[*adt].is_enum {
                    self.act(Kind::Look, p, pat.span);
                }
                self.parts(pat, p).iter().for_each(|(sub, p)| self.test(sub, p));
            }
            PatKind::Tuple(_) => {
                self.parts(pat, p).iter().for_each(|(sub, p)| self.test(sub, p));
            }
            PatKind::Slice(..) => {
                self.act(Kind::Look, p, pat.span);
                self.parts(pat, p).iter().for_each(|(sub, p)| self.test(sub, p));
            }
            PatKind::Or(ps) => ps.iter().for_each(|sub| self.test(sub, p)),
        }
    }

    /// The patterns directly inside one, with the places that they look at.
    fn parts<'p>(&mut self, pat: &'p Pat, p: &Place) -> Vec<(&'p Pat, Place)> {
        match &pat.kind {
            PatKind::Tuple(ps) => {
                let each = ps.iter().enumerate();
                each.map(|(i, s)| (s, self.field(p, &pat.ty, 0, i, &s.ty))).collect()
            }
            PatKind::Variant(_, variant, ps) => {
                let each = ps.iter().enumerate();
                each.map(|(i, s)| (s, self.field(p, &pat.ty, *variant, i, &s.ty))).collect()
            }
            PatKind::Slice(front, back) => {
                let back =
                    back.iter().flat_map(|(middle, back)| middle.iter().map(|m| &**m).chain(back));
                front.iter().chain(back).map(|s| (s, self.part(p, INDEX, p.regs.clone()))).collect()
            }
            _ => Vec::new(),
        }
    }

    /// Gives the names in a pattern their values.
    fn bind(&mut self, pat: &Pat, p: &Place, moves: bool) {
        match &pat.kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range(..) => {}
            PatKind::Bind(id, how, sub) => {
                if let Some(sub) = sub {
                    self.bind(sub, p, moves);
                }
                let (regs, ty) = match how {
                    Bind::Ref(m) => {
                        let ty = Ty::Ref(*m, Box::new(pat.ty.clone()));
                        (self.borrow(p, *m, pat.span), ty)
                    }
                    _ => {
                        let v = self.read(p, &pat.ty, moves && *how == Bind::Move, pat.span);
                        (v, pat.ty.clone())
                    }
                };
                self.named(*id, &ty, &regs, pat.span);
            }
            PatKind::Deref(sub) => self.bind(sub, &self.target(p, &pat.ty), moves),
            PatKind::Tuple(_) | PatKind::Variant(..) | PatKind::Slice(..) => {
                let whole = moves && p.exact == p.path.len() && self.ck.is_linear(&pat.ty);
                for (sub, p) in self.parts(pat, p) {
                    self.bind(sub, &p, moves);
                    if whole {
                        self.linear_skipped(sub);
                    }
                }
                if whole {
                    self.act(Kind::Spent, p, pat.span);
                }
            }
            PatKind::Or(ps) => {
                let from = self.at;
                let end = self.block();
                for sub in ps {
                    self.at = from;
                    self.step();
                    self.bind(sub, p, moves);
                    self.edge(self.at, end);
                }
                self.at = end;
            }
        }
    }
}

fn names(p: &Pat, out: &mut Vec<LocalId>) {
    match &p.kind {
        PatKind::Bind(id, _, sub) => {
            out.push(*id);
            sub.iter().for_each(|p| names(p, out));
        }
        PatKind::Deref(p) => names(p, out),
        PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) | PatKind::Or(ps) => {
            ps.iter().for_each(|p| names(p, out))
        }
        PatKind::Slice(a, b) => {
            a.iter().chain(b.iter().flat_map(|(_, b)| b)).for_each(|p| names(p, out))
        }
        _ => {}
    }
}

/// Whether nothing is computed on the way to a place.
fn simple(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Local(_) => true,
        ExprKind::Field(e, _) | ExprKind::Deref(e) => simple(e),
        _ => false,
    }
}

/// The last character, usually a closing brace.
fn end(span: Span) -> Span {
    Span { lo: span.hi.saturating_sub(1).max(span.lo), ..span }
}
