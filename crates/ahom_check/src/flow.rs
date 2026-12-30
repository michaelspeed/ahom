//! Follows every way through a function to find values that are used after they were moved away,
//! or before they were set.
//!
//! The typed tree is turned into blocks of reads and writes. What was moved is then carried along
//! the edges between the blocks until nothing changes, and a last pass reports.

use crate::defs::Checker;
use crate::tir::{self, Arm, BinOp, Bind, Expr, ExprKind, LocalId, LoopId, Pat, PatKind, Stmt};
use crate::ty::{Cap, Ty};
use ahom_syntax::ast::UnOp;
use ahom_syntax::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet};

/// A variable, and the way to a part of it that can be moved on its own.
type Path = (LocalId, Vec<usize>);

/// The step of a path into a `Box`. Others are fields.
const UNBOX: usize = usize::MAX;

/// The field of a variant, as a step of a path. For structs it is the position of the field.
fn field(variant: usize, i: usize) -> usize {
    variant << 16 | i
}

/// A place: the part of a variable that it lies in, and whether it is exactly that part.
#[derive(Clone)]
struct Place {
    path: Path,
    exact: bool,
}

impl Place {
    fn then(&self, step: usize) -> Place {
        let mut p = self.clone();
        if p.exact {
            p.path.1.push(step);
        }
        p
    }

    fn inside(&self) -> Place {
        Place { exact: false, ..self.clone() }
    }
}

enum Act {
    /// Needs all of a part. `Some` holds whether it can be cloned, if this moves it away.
    Read(Path, Option<bool>),
    /// Needs only the part itself, not everything in it.
    Look(Path),
    /// Gives a part a new value.
    Write(Path),
    /// A new variable without a value.
    Declare(LocalId),
}

#[derive(Default)]
struct Block {
    acts: Vec<(Act, Span)>,
    next: Vec<usize>,
}

/// The code of a closure, and the variables around it that only take one value.
type Inner = (tir::ClosureCode, BTreeSet<LocalId>);

struct Flow<'c, 'a> {
    ck: &'c Checker<'a>,
    blocks: Vec<Block>,
    at: usize,
    /// Where `continue` and `break` lead.
    loops: Vec<(LoopId, usize, usize)>,
    fixed: BTreeSet<LocalId>,
    closures: Vec<Inner>,
    senseless: Vec<Span>,
}

/// Why a part has no value.
#[derive(Clone, Copy, PartialEq)]
enum Gone {
    Moved(Span, bool),
    Unset(Span),
}

#[derive(Clone, Default, PartialEq)]
struct State {
    gone: BTreeMap<Path, Gone>,
    /// Variables declared without a value that may have one by now.
    set: BTreeSet<LocalId>,
}

impl State {
    /// Adds what is known from another way to the same block.
    fn join(&mut self, other: &State) -> bool {
        let before = (self.gone.len(), self.set.len());
        for (p, g) in &other.gone {
            self.gone.entry(p.clone()).or_insert(*g);
        }
        self.set.extend(&other.set);
        before != (self.gone.len(), self.set.len())
    }

    fn find(&self, p: &Path, parts: bool) -> Option<(&Path, Gone)> {
        let hit =
            |q: &Path| q.0 == p.0 && (p.1.starts_with(&q.1) || parts && q.1.starts_with(&p.1));
        self.gone.iter().find(|(q, _)| hit(q)).map(|(q, g)| (q, *g))
    }
}

/// Checks the body of a function, and of every closure in it.
pub fn check_fn(ck: &Checker, f: &mut tir::Fn, out: &mut Vec<Diagnostic>) {
    // A trait's function without a body.
    if matches!(f.body.expr.kind, ExprKind::Error) {
        return;
    }
    let mut flow = Flow::new(ck);
    for (local, e) in &mut f.olds {
        flow.value(e);
        flow.write((*local, Vec::new()), e.span);
    }
    flow.params(&mut f.params);
    flow.value(&mut f.body.expr);
    flow.finish(State::default(), out);
}

pub fn check_body(ck: &Checker, e: &mut Expr, out: &mut Vec<Diagnostic>) {
    let mut flow = Flow::new(ck);
    flow.value(e);
    flow.finish(State::default(), out);
}

impl<'c, 'a> Flow<'c, 'a> {
    fn new(ck: &'c Checker<'a>) -> Self {
        Flow {
            ck,
            blocks: vec![Block::default()],
            at: 0,
            loops: Vec::new(),
            fixed: BTreeSet::new(),
            closures: Vec::new(),
            senseless: Vec::new(),
        }
    }

    // Building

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

    fn act(&mut self, act: Act, span: Span) {
        self.blocks[self.at].acts.push((act, span));
    }

    fn write(&mut self, path: Path, span: Span) {
        self.act(Act::Write(path), span);
    }

    fn read(&mut self, place: &Place, ty: &Ty, moves: bool, span: Span) {
        let moved = (moves && place.exact).then(|| self.ck.has(ty, Cap::Clone, false));
        self.act(Act::Read(place.path.clone(), moved), span);
    }

    fn params(&mut self, pats: &mut [Pat]) {
        for p in pats {
            self.bind(p, None, true);
        }
    }

    /// Follows a place, and everything that is computed on the way to it.
    fn place(&mut self, e: &mut Expr) -> Option<Place> {
        match &mut e.kind {
            ExprKind::Local(id) => Some(Place { path: (*id, Vec::new()), exact: true }),
            ExprKind::Field(inner, i) => {
                let i = *i;
                self.place(inner).map(|p| p.then(field(0, i)))
            }
            ExprKind::Deref(inner) => {
                let boxed = matches!(inner.ty, Ty::Box(_));
                self.place(inner).map(|p| if boxed { p.then(UNBOX) } else { p.inside() })
            }
            ExprKind::Index(inner, i) | ExprKind::Slice(inner, i) => {
                let p = self.place(inner);
                self.value(i);
                p.map(|p| p.inside())
            }
            _ => {
                self.value(e);
                None
            }
        }
    }

    /// Follows an expression whose value is used.
    fn value(&mut self, e: &mut Expr) {
        let span = e.span;
        if e.kind.is_place() {
            let (moves, ty) = (e.moves, e.ty.clone());
            if let Some(p) = self.place(e) {
                self.read(&p, &ty, moves, span);
            }
            return;
        }
        match &mut e.kind {
            ExprKind::Ref(_, inner) => {
                if let Some(p) = self.place(inner) {
                    self.read(&p, &inner.ty, false, inner.span);
                }
            }
            ExprKind::Assign(op, place, value) => {
                self.value(value);
                let Some(p) = self.place(place) else { return };
                if op.is_some() || !p.exact {
                    self.read(&p, &place.ty, false, place.span);
                }
                if p.exact {
                    self.write(p.path, place.span);
                }
            }
            ExprKind::Adt { fields, base, .. } => {
                fields.iter_mut().for_each(|f| self.value(&mut f.1));
                if let Some(b) = base {
                    let span = b.expr.span;
                    if let Some(p) = self.place(&mut b.expr) {
                        for (i, ty, moves) in &b.fields {
                            self.read(&p.then(field(0, *i)), ty, *moves, span);
                        }
                    }
                }
            }
            ExprKind::CallValue(f, args) => {
                args.iter_mut().for_each(|a| self.value(a));
                self.value(f);
            }
            ExprKind::Closure { captures, code, .. } => {
                for c in captures {
                    let place = Place { path: (c.local, Vec::new()), exact: true };
                    self.read(&place, &c.ty, c.how == Bind::Move, c.span);
                }
                if let Some(code) = code {
                    self.closures.push(((**code).clone(), self.fixed.clone()));
                }
            }
            ExprKind::Block(stmts, tail) => {
                for s in stmts {
                    self.stmt(s);
                }
                if let Some(e) = tail {
                    self.value(e);
                }
            }
            ExprKind::Let(..)
            | ExprKind::Unary(UnOp::Not, _)
            | ExprKind::Binary(BinOp::And | BinOp::Or | BinOp::Implies, ..) => {
                let (yes, no) = self.condition(e);
                let end = self.block();
                self.edge(yes, end);
                self.edge(no, end);
                self.at = end;
            }
            ExprKind::If(c, a, b) => {
                let (yes, no) = self.condition(c);
                self.at = yes;
                self.value(a);
                let yes = std::mem::replace(&mut self.at, no);
                if let Some(b) = b {
                    self.value(b);
                }
                let end = self.step();
                self.edge(yes, end);
            }
            ExprKind::Match(subject, arms) => {
                let p = self.place(subject);
                let end = self.block();
                for arm in arms {
                    self.arm(arm, p.as_ref(), end);
                }
                self.at = end;
            }
            ExprKind::Loop(id, body) => {
                let head = self.step();
                let end = self.block();
                self.loops.push((*id, head, end));
                self.value(body);
                self.loops.pop();
                self.edge(self.at, head);
                self.at = end;
            }
            ExprKind::While(id, c, body) => {
                let head = self.step();
                let end = self.block();
                self.loops.push((*id, head, end));
                let (yes, no) = self.condition(c);
                self.edge(no, end);
                self.at = yes;
                self.value(body);
                self.loops.pop();
                self.edge(self.at, head);
                self.at = end;
            }
            ExprKind::For { id, pat, iter, body } => {
                self.value(iter);
                let head = self.step();
                let end = self.block();
                self.edge(head, end);
                self.step();
                self.loops.push((*id, head, end));
                self.bind(pat, None, true);
                self.value(body);
                self.loops.pop();
                self.edge(self.at, head);
                self.at = end;
            }
            ExprKind::Break(id, v) => {
                if let Some(v) = v {
                    self.value(v);
                }
                let to = self.loops.iter().rev().find(|l| l.0 == *id).map(|l| l.2);
                self.leave(to);
            }
            ExprKind::Continue(id) => {
                let to = self.loops.iter().rev().find(|l| l.0 == *id).map(|l| l.1);
                self.leave(to);
            }
            ExprKind::Return(v) => {
                if let Some(v) = v {
                    self.value(v);
                }
                self.leave(None);
            }
            // For what no other check has a message for, such as calling `continue`.
            ExprKind::Error => self.senseless.push(span),
            // The values that a message shows are only read when it is made.
            ExprKind::Assert(c) => self.value(&mut c.expr),
            ExprKind::LoopCheck(c) => {
                for c in c.invariants.iter_mut().chain(&mut c.decreases) {
                    self.value(&mut c.expr);
                }
            }
            _ => {
                let never = e.ty == Ty::Never;
                e.children().into_iter().for_each(|e| self.value(e));
                if never {
                    self.leave(None);
                }
            }
        }
    }

    fn stmt(&mut self, s: &mut Stmt) {
        match s {
            Stmt::Expr(e) if e.kind.is_place() && !e.moves => {
                self.place(e);
            }
            Stmt::Expr(e) => self.value(e),
            Stmt::Declare { local, mutable, span } => {
                if !*mutable {
                    self.fixed.insert(*local);
                }
                self.act(Act::Declare(*local), *span);
            }
            Stmt::Let { pat, init, els } => {
                let p = self.place(init);
                if let Some(els) = els {
                    self.test(pat, p.as_ref());
                    let from = self.at;
                    self.step();
                    self.value(els);
                    self.at = from;
                    self.step();
                }
                self.bind(pat, p.as_ref(), true);
            }
        }
    }

    /// Follows a condition. Gives the ends of the ways on which it is true and false.
    fn condition(&mut self, e: &mut Expr) -> (usize, usize) {
        match &mut e.kind {
            ExprKind::Let(pat, e) => {
                let p = self.place(e);
                self.test(pat, p.as_ref());
                let from = self.at;
                let no = self.step();
                self.at = from;
                self.step();
                self.bind(pat, p.as_ref(), true);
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
            _ => {
                self.value(e);
                let from = self.at;
                let yes = self.step();
                self.at = from;
                (yes, self.step())
            }
        }
    }

    /// Follows one arm. Afterwards, `at` is where the value did not fit.
    fn arm(&mut self, arm: &mut Arm, p: Option<&Place>, end: usize) {
        self.test(&arm.pat, p);
        let from = self.at;
        let mut no = vec![from];
        self.step();
        if let Some(g) = &mut arm.guard {
            // Names are only borrowed until the guard has decided.
            self.bind(&arm.pat, p, false);
            let (yes, failed) = self.condition(g);
            no.push(failed);
            self.at = yes;
        }
        self.bind(&arm.pat, p, true);
        self.value(&mut arm.body);
        self.edge(self.at, end);
        self.at = self.block();
        for from in no {
            self.edge(from, self.at);
        }
    }

    /// What has to be there to see whether a pattern fits.
    fn test(&mut self, pat: &Pat, p: Option<&Place>) {
        let Some(p) = p else { return };
        match &pat.kind {
            PatKind::Wild | PatKind::Bind(_, _, None) => {}
            PatKind::Bind(_, _, Some(sub)) => self.test(sub, Some(p)),
            PatKind::Lit(_) | PatKind::Range(..) => self.read(p, &pat.ty, false, pat.span),
            PatKind::Deref(sub) => {
                self.act(Act::Look(p.path.clone()), pat.span);
                self.test(sub, Some(&p.inside()));
            }
            PatKind::Tuple(ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    self.test(sub, Some(&p.then(field(0, i))));
                }
            }
            PatKind::Variant(adt, variant, ps) => {
                if self.ck.adts[*adt].is_enum {
                    self.act(Act::Look(p.path.clone()), pat.span);
                }
                for (i, sub) in ps.iter().enumerate() {
                    self.test(sub, Some(&p.then(field(*variant, i))));
                }
            }
            PatKind::Slice(front, back) => {
                self.act(Act::Look(p.path.clone()), pat.span);
                let back =
                    back.iter().flat_map(|(middle, back)| middle.iter().map(|m| &**m).chain(back));
                for sub in front.iter().chain(back) {
                    self.test(sub, Some(&p.inside()));
                }
            }
            PatKind::Or(ps) => ps.iter().for_each(|sub| self.test(sub, Some(p))),
        }
    }

    /// Gives the names in a pattern their values.
    fn bind(&mut self, pat: &Pat, p: Option<&Place>, moves: bool) {
        match &pat.kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range(..) => {}
            PatKind::Bind(id, how, sub) => {
                if let Some(sub) = sub {
                    self.bind(sub, p, moves);
                }
                if let Some(p) = p {
                    self.read(p, &pat.ty, moves && *how == Bind::Move, pat.span);
                }
                self.write((*id, Vec::new()), pat.span);
            }
            PatKind::Deref(sub) => self.bind(sub, p.map(Place::inside).as_ref(), moves),
            PatKind::Tuple(ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    self.bind(sub, p.map(|p| p.then(field(0, i))).as_ref(), moves);
                }
            }
            PatKind::Variant(_, variant, ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    self.bind(sub, p.map(|p| p.then(field(*variant, i))).as_ref(), moves);
                }
            }
            PatKind::Slice(front, back) => {
                let back =
                    back.iter().flat_map(|(middle, back)| middle.iter().map(|m| &**m).chain(back));
                for sub in front.iter().chain(back) {
                    self.bind(sub, p.map(Place::inside).as_ref(), moves);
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

    // Solving

    fn finish(mut self, start: State, out: &mut Vec<Diagnostic>) {
        for span in &self.senseless {
            report(Some(out), Diagnostic::error("E0201", *span, "this has no value to use here"));
        }
        let mut states: Vec<Option<State>> = self.blocks.iter().map(|_| None).collect();
        states[0] = Some(start);
        let mut todo = vec![0];
        while let Some(at) = todo.pop() {
            let mut s = states[at].clone().expect("it was reached");
            for (act, span) in &self.blocks[at].acts {
                self.apply(&mut s, act, *span, None);
            }
            for &next in &self.blocks[at].next {
                let changed = match &mut states[next] {
                    Some(old) => old.join(&s),
                    empty => {
                        *empty = Some(s.clone());
                        true
                    }
                };
                if changed {
                    todo.push(next);
                }
            }
        }
        for (b, s) in self.blocks.iter().zip(states) {
            let Some(mut s) = s else { continue };
            for (act, span) in &b.acts {
                self.apply(&mut s, act, *span, Some(out));
            }
        }
        for (mut code, fixed) in std::mem::take(&mut self.closures) {
            let mut inner = Flow::new(self.ck);
            inner.fixed = fixed.clone();
            inner.params(&mut code.params);
            inner.value(&mut code.body);
            // Outside, these may have their only value already.
            inner.finish(State { gone: BTreeMap::new(), set: fixed }, out);
        }
    }

    fn apply(&self, s: &mut State, act: &Act, span: Span, out: Option<&mut Vec<Diagnostic>>) {
        match act {
            Act::Read(p, moved) => {
                self.missing(s, p, true, span, out);
                if let Some(clones) = moved {
                    s.gone.insert(p.clone(), Gone::Moved(span, *clones));
                }
            }
            Act::Look(p) => self.missing(s, p, false, span, out),
            Act::Write(p) if p.1.is_empty() => {
                s.gone.retain(|q, _| q.0 != p.0);
                if self.fixed.contains(&p.0) && !s.set.insert(p.0) {
                    let d = Diagnostic::error("E0401", span, "this variable already has its value")
                        .help("declare it with `let mut` to change it");
                    report(out, d);
                }
            }
            Act::Write(p) => {
                // A part of something that is gone cannot be put back alone.
                let whole = (p.0, p.1[..p.1.len() - 1].to_vec());
                self.missing(s, &whole, false, span, out);
                s.gone.retain(|q, _| !(q.0 == p.0 && q.1.starts_with(&p.1)));
            }
            Act::Declare(id) => {
                s.gone.retain(|q, _| q.0 != *id);
                s.gone.insert((*id, Vec::new()), Gone::Unset(span));
                s.set.remove(id);
            }
        }
    }

    /// Reports a part that has no value.
    fn missing(
        &self,
        s: &mut State,
        p: &Path,
        parts: bool,
        span: Span,
        out: Option<&mut Vec<Diagnostic>>,
    ) {
        let Some((q, gone)) = s.find(p, parts) else { return };
        let q = q.clone();
        if out.is_some() {
            let text = self.ck.source(span);
            let d = match gone {
                Gone::Unset(at) => {
                    Diagnostic::error("E0406", span, format!("`{text}` may not have a value yet"))
                        .see(at, "it was declared without one")
                }
                Gone::Moved(at, clones) => {
                    let part = if q.1.len() > p.1.len() { "a part of " } else { "" };
                    let message = format!("{part}`{text}` was moved away before");
                    let d = Diagnostic::error("E0405", span, message);
                    let d = if at == span {
                        d.help("it moves here in every turn of the loop")
                    } else {
                        d.see(at, "it moved here")
                    };
                    d.help(if clones {
                        "borrow it there with `&`, or copy it with `.clone()`"
                    } else {
                        "borrow it there with `&`"
                    })
                }
            };
            report(out, d);
        }
        // One message for each loss is enough.
        s.gone.remove(&q);
    }
}

fn report(out: Option<&mut Vec<Diagnostic>>, d: Diagnostic) {
    if let Some(out) = out
        && !out.iter().any(|o| o.span == d.span && o.code == d.code)
    {
        out.push(d);
    }
}
