//! Loops, which stand for any number of turns.
//!
//! What a loop changes is found by running its body until nothing new shows up. Then one turn runs
//! from a state in which all of that is unknown, except for what holds before every turn: the
//! `invariant`s, and a few simple facts that are guessed and then proved.

use crate::exec::{Exec, Exit, Problem, Res, Target, stop};
use crate::smt::{Term, add, and, eq, implies, less, not, num, sub, t};
use crate::value::*;
use ahom_check::tir::{BinOp, Clause, Expr, ExprKind, LoopCheck, LoopId, Stmt};
use ahom_check::ty::{IntTy, Ty};
use ahom_syntax::Span;

/// What the check at the start of a loop's body is there for.
#[derive(Clone, Debug)]
enum Aim {
    /// It holds before the first turn. Nothing after it matters.
    First,
    /// It is known, and the rest of the turn follows.
    Known,
    /// It still holds after a turn, in which `decreases` was this. Nothing after it matters.
    Again(Vec<Term>),
}

pub struct Phase<'a> {
    check: &'a LoopCheck,
    aim: Aim,
    /// What `mute` was before the turn.
    mute: usize,
    /// The number of the turn, once it passed the check.
    turn: usize,
}

/// What `for` walks.
enum Source {
    Count(Term, IntTy, Option<Term>),
    List(Term, Ty, Term, Term),
    Places(Place, Term),
}

struct Loop<'a> {
    e: &'a Expr,
    id: LoopId,
    check: Option<&'a LoopCheck>,
    /// For `for`: what it walks, and where the number of turns so far is kept.
    walks: Option<(Source, SlotId)>,
}

/// Something that may hold before every turn.
#[derive(Clone)]
enum Guess<'a> {
    Least(Place, Term),
    Most(Place, Term),
    /// An iterator is not past the end that it has here.
    Inside(Place, Term),
    /// Two numbers change by the same amount.
    Pace(Place, Term, Place, Term),
    /// The condition is `a < b`, so `a <= b` may hold at the end.
    Below(&'a Expr, &'a Expr),
}

/// The check that belongs to a loop with this body, or for `while` with this condition.
pub fn own_check(e: &Expr) -> Option<&LoopCheck> {
    match &e.kind {
        ExprKind::Block(stmts, _) => match stmts.first()? {
            Stmt::Expr(Expr { kind: ExprKind::LoopCheck(c), .. }) => Some(c),
            _ => None,
        },
        // A `for` over an iterator asks for the next item first.
        ExprKind::Match(_, arms) => own_check(&arms.first()?.body),
        _ => None,
    }
}

fn covers(a: &Write, b: &Write) -> bool {
    a.slot == b.slot
        && b.path.starts_with(&a.path)
        && (!a.items || a.path.len() == b.path.len() && b.items)
}

impl<'a> Exec<'a> {
    pub fn run_loop(&mut self, e: &'a Expr, st: &mut State, fr: &mut Frame) -> Res {
        if !self.bound.is_empty() || !self.unfolding.is_empty() {
            return stop(e.span, "a loop inside of a `forall` or a function in its contract");
        }
        let (id, check, walks) = match &e.kind {
            ExprKind::Loop(id, body) => (*id, own_check(body), None),
            ExprKind::While(id, cond, _) => (*id, own_check(cond), None),
            ExprKind::For { id, iter, body, .. } => {
                let v = self.eval(iter, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                let source = self.source(st, v, &iter.ty, iter.span)?;
                let turns = self.slot(st, Val::T(num(0), Ty::Int(IntTy::Usize)));
                (*id, own_check(body), Some((source, turns)))
            }
            _ => unreachable!("only these are loops"),
        };
        // Contracts of loops are not checked while a contract is read.
        let check = check.filter(|_| self.defs.is_none());
        let l = Loop { e, id, check, walks };
        let start = self.exits.len();
        let r = if self.dry { self.sketch(&l, st, fr) } else { self.whole(&l, st, fr) };
        if let Err(e) = r {
            self.exits.truncate(start);
            return Err(e);
        }
        let mut ways = Vec::new();
        for x in self.exits.split_off(start) {
            if x.target == Target::Break(id) {
                ways.push((x.state, x.val));
            } else {
                self.exits.push(x);
            }
        }
        let (next, v) = self.merge(ways);
        *st = next;
        Ok(v)
    }

    fn source(&mut self, st: &State, v: Val, ty: &Ty, span: Span) -> Res<Source> {
        Ok(match v {
            Val::Range(Some(lo), hi, Ty::Int(of)) => {
                let n = hi.map(|hi| {
                    let n = sub(&hi, &lo);
                    let n = crate::smt::ite(&less(&num(0), &n, true), &n, &num(0));
                    self.named(n, "Int")
                });
                Source::Count(lo, of, n)
            }
            Val::Iter(Src::Items(items, of), at, end) => {
                let n = self.named(sub(&end, &at), "Int");
                Source::List(items, of, at, n)
            }
            Val::Iter(Src::Mut(p), at, end) if &*at == "0" => Source::Places(p, end),
            Val::T(x, _) if item(ty).is_some() => {
                let list = bare(ty).clone();
                self.facts(st, &x, &list, span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                Source::List(items, item(&list).unwrap().clone(), num(0), n)
            }
            Val::Ref(p) => {
                let n = self.len(st, &p, span)?;
                Source::Places(p, n)
            }
            Val::Unknown(why) => return stop(span, why),
            _ => return stop(span, "a loop over this"),
        })
    }

    /// Runs one turn. Afterwards, `st` is the state at its end.
    fn turn(&mut self, l: &Loop<'a>, st: &mut State, fr: &mut Frame) -> Res<()> {
        let since = self.exits.len();
        let span = l.e.span;
        match &l.e.kind {
            ExprKind::Loop(_, body) => {
                self.eval(body, st, fr)?;
            }
            ExprKind::While(_, cond, body) => {
                let c = self.eval(cond, st, fr)?;
                if !st.dead {
                    let c = self.int(&c, span)?;
                    let mut off = self.when(st, &not(&c));
                    self.leave(Target::Break(l.id), Val::Tuple(Vec::new()), &mut off, span);
                    *st = self.when(st, &c);
                    self.eval(body, st, fr)?;
                }
            }
            ExprKind::For { pat, body, .. } => {
                let (source, turns) = l.walks.as_ref().unwrap();
                let place = Place { slot: *turns, path: Vec::new(), ty: Ty::Int(IntTy::Usize) };
                let k = self.read(st, &place, span)?;
                let k = self.int(&k, span)?;
                self.assume(st, &less(&num(0), &k, true));
                let n = match source {
                    Source::Count(_, _, n) => n.clone(),
                    Source::List(_, _, _, n) | Source::Places(_, n) => Some(n.clone()),
                };
                if let Some(n) = n {
                    self.assume(st, &less(&k, &n, true));
                    let mut off = self.when(st, &eq(&k, &n));
                    self.leave(Target::Break(l.id), Val::Tuple(Vec::new()), &mut off, span);
                    *st = self.when(st, &less(&k, &n, false));
                }
                if st.dead {
                    return Ok(());
                }
                let v = match source {
                    Source::Count(lo, ty, n) => {
                        let v = add(lo, &k);
                        if n.is_none() {
                            let message = format!("this range may overflow `{}`", ty.name());
                            let fits = self.fits(&v, *ty);
                            self.check(st, &fits, Problem::new(pat.span, message));
                        }
                        let v = self.named(v, "Int");
                        Val::T(v, Ty::Int(*ty))
                    }
                    Source::List(items, of, from, _) => {
                        let v = t(format!("(select {items} {})", add(from, &k)));
                        let sort = self.sort(of, span)?;
                        let v = self.named(v, &sort);
                        self.facts(st, &v, of, span)?;
                        Val::T(v, of.clone())
                    }
                    Source::Places(p, _) => Val::Ref(self.at(p, &k)),
                };
                let next = Val::T(add(&k, &num(1)), Ty::Int(IntTy::Usize));
                self.write(st, &place, next, span)?;
                let p = self.temp(st, v, &pat.ty);
                self.bind(pat, &p, st, fr)?;
                self.eval(body, st, fr)?;
            }
            _ => unreachable!("only these are loops"),
        }
        let mut ways = vec![(st.clone(), Val::Tuple(Vec::new()))];
        for x in self.exits.split_off(since) {
            if x.target == Target::Continue(l.id) {
                ways.push((x.state, Val::Tuple(Vec::new())));
            } else {
                self.exits.push(x);
            }
        }
        *st = self.merge(ways).0;
        Ok(())
    }

    /// A state in which everything that the loop changes is unknown.
    fn forgotten(&mut self, st: &State, writes: &[Write], span: Span) -> Res<State> {
        let mut out = st.clone();
        let before = self.writes.len();
        for w in writes {
            let p = Place { slot: w.slot, path: w.path.clone(), ty: Ty::Never };
            let old = self.read(&out, &p, span)?;
            let new = self.like(&out, &old, w.items, span)?;
            self.write(&mut out, &p, new, span)?;
        }
        self.writes.truncate(before);
        Ok(out)
    }

    /// An unknown value that has the same form as `v`.
    pub fn like(&mut self, st: &State, v: &Val, items: bool, span: Span) -> Res {
        Ok(match v {
            Val::T(x, ty) if items && item(ty).is_some() => {
                let list = bare(ty).clone();
                let of = self.sort(&item(&list).unwrap().clone(), span)?;
                let len = self.len_of(x, &list, span)?;
                let new = self.unknown(&format!("(Array Int {of})"));
                let new = self.list(&new, &len, &list, span)?;
                let sort = self.sort(&list, span)?;
                Val::T(self.named(new, &sort), ty.clone())
            }
            Val::T(_, ty) => self.any(st, ty, span)?,
            Val::Tuple(vs) => {
                Val::Tuple(vs.iter().map(|v| self.like(st, v, false, span)).collect::<Res<_>>()?)
            }
            Val::Adt(ty, ..) if self.plain(ty) && !self.has_iterator(ty) => {
                self.any(st, ty, span)?
            }
            Val::Adt(ty, variant, vs) => {
                let Ty::Adt(id, _) = ty else { unreachable!() };
                if self.program.adts[*id].variants.len() > 1 {
                    return Ok(Val::Unknown("an enum with references, which a loop changes"));
                }
                let vs = vs.iter().map(|v| self.like(st, v, false, span)).collect::<Res<_>>()?;
                Val::Adt(ty.clone(), *variant, vs)
            }
            Val::Range(lo, hi, ty) => {
                let mut end = |of: &Option<Term>| of.as_ref().map(|_| self.unknown("Int"));
                let (lo, hi) = (end(lo), end(hi));
                Val::Range(lo, hi, ty.clone())
            }
            Val::Iter(Src::Items(_, of), ..) => {
                self.any(st, &Ty::Iter(Box::new(of.clone())), span)?
            }
            Val::Foreign | Val::Unknown(_) => v.clone(),
            _ => Val::Unknown("a reference or closure that a loop or function changes"),
        })
    }

    /// Whether a value of the type may have to keep an iterator or range in parts.
    fn has_iterator(&self, ty: &Ty) -> bool {
        let Ty::Adt(id, _) = ty else { return matches!(ty, Ty::Iter(_) | Ty::Range(_)) };
        let [only] = &self.program.adts[*id].variants[..] else { return false };
        only.fields.iter().any(|f| f.1 != *ty && self.has_iterator(&f.1))
    }

    /// Finds what the loop changes.
    fn changes(&mut self, l: &Loop<'a>, st: &State, fr: &Frame) -> Res<Vec<Write>> {
        let (outside, since, log) = (self.next_slot, self.exits.len(), self.writes.len());
        let dry = std::mem::replace(&mut self.dry, true);
        self.mute += 1;
        self.push();
        let r = self.rounds(l, st, fr, outside);
        self.pop();
        self.mute -= 1;
        self.dry = dry;
        self.exits.truncate(since);
        self.writes.truncate(log);
        let known = r?;
        self.writes.extend(known.iter().cloned());
        Ok(known)
    }

    fn rounds(&mut self, l: &Loop<'a>, st: &State, fr: &Frame, outside: SlotId) -> Res<Vec<Write>> {
        let (since, log) = (self.exits.len(), self.writes.len());
        let mut known: Vec<Write> = Vec::new();
        loop {
            let mut head = self.forgotten(st, &known, l.e.span)?;
            self.turn(l, &mut head, &mut fr.clone())?;
            self.exits.truncate(since);
            let mut new = false;
            for w in self.writes.split_off(log) {
                if w.slot < outside && !known.iter().any(|k| covers(k, &w)) {
                    known.retain(|k| !covers(&w, k));
                    known.push(w);
                    new = true;
                }
            }
            if !new {
                return Ok(known);
            }
        }
    }

    /// Only finds out what the loop changes, for a loop around it.
    fn sketch(&mut self, l: &Loop<'a>, st: &State, fr: &Frame) -> Res<()> {
        let writes = self.changes(l, st, fr)?;
        let mut head = self.forgotten(st, &writes, l.e.span)?;
        self.turn(l, &mut head, &mut fr.clone())
    }

    fn whole(&mut self, l: &Loop<'a>, st: &State, fr: &Frame) -> Res<()> {
        let span = l.e.span;
        let writes = self.changes(l, st, fr)?;
        let guesses = self.guess(l, st, fr, &writes)?;
        let Some(check) = l.check else {
            let mut head = self.head(st, &writes, &guesses, fr, span)?;
            return self.turn(l, &mut head, &mut fr.clone());
        };
        // Ways out before the check are only possible in the first turn, or after a turn for which
        // the check held. The first and the last run find those.
        self.phase(l, check, Aim::First, &mut st.clone(), fr)?;
        let mut head = self.head(st, &writes, &guesses, fr, span)?;
        let before = self.phase(l, check, Aim::Known, &mut head, fr)?;
        if !head.dead {
            self.phase(l, check, Aim::Again(before), &mut head, fr)?;
        }
        Ok(())
    }

    /// Runs a turn with one aim. Gives what `decreases` was.
    fn phase(
        &mut self,
        l: &Loop<'a>,
        check: &'a LoopCheck,
        aim: Aim,
        st: &mut State,
        fr: &Frame,
    ) -> Res<Vec<Term>> {
        let (exits, mute) = (self.exits.len(), self.mute);
        // What comes before the check is looked at in the other two runs.
        self.mute += matches!(aim, Aim::Known) as usize;
        self.phases.push(Phase { check, aim, mute, turn: 0 });
        let r = self.turn(l, st, &mut fr.clone());
        self.mute = mute;
        let phase = self.phases.pop().unwrap();
        r?;
        if phase.turn > 0 {
            // The other two runs find the ways out in front of the check.
            let mut at = 0;
            self.exits.retain(|x| {
                at += 1;
                at <= exits || x.state.turn >= phase.turn
            });
        }
        Ok(match phase.aim {
            Aim::Again(m) => m,
            _ => Vec::new(),
        })
    }

    fn head(
        &mut self,
        st: &State,
        writes: &[Write],
        guesses: &[Guess<'a>],
        fr: &Frame,
        span: Span,
    ) -> Res<State> {
        let head = self.forgotten(st, writes, span)?;
        for g in guesses {
            if let Some(holds) = self.holds_now(g, &head, fr)? {
                self.assume(&head, &holds);
            }
        }
        Ok(head)
    }

    /// Finds simple facts that hold before every turn.
    fn guess(
        &mut self,
        l: &Loop<'a>,
        st: &State,
        fr: &Frame,
        writes: &[Write],
    ) -> Res<Vec<Guess<'a>>> {
        let span = l.e.span;
        let mut numbers = Vec::new();
        for w in writes.iter().filter(|w| !w.items) {
            let p = Place { slot: w.slot, path: w.path.clone(), ty: Ty::Never };
            match self.read(st, &p, span)? {
                Val::T(x, Ty::Int(_)) => numbers.push((p, x)),
                v => self.numbers(&p, &v, &mut numbers),
            }
        }
        numbers.truncate(6);
        let mut out = Vec::new();
        for (p, _) in &numbers {
            if let Some((Step::Start, whole)) = p.path.split_last() {
                let whole = Place { path: whole.to_vec(), ..p.clone() };
                if let Val::Iter(_, _, end) | Val::Range(_, Some(end), _) =
                    self.read(st, &whole, span)?
                {
                    out.push(Guess::Inside(p.clone(), end));
                }
            }
        }
        for (i, (p, x)) in numbers.iter().enumerate() {
            out.push(Guess::Least(p.clone(), x.clone()));
            out.push(Guess::Most(p.clone(), x.clone()));
            for (q, y) in &numbers[i + 1..] {
                out.push(Guess::Pace(p.clone(), x.clone(), q.clone(), y.clone()));
            }
        }
        if let ExprKind::While(_, cond, _) = &l.e.kind {
            below(cond, &mut out);
        }
        // Some can be wrong at the start.
        let mut kept = Vec::new();
        for g in out {
            if let Guess::Below(..) | Guess::Inside(..) = g {
                match self.holds_now(&g, st, fr) {
                    Ok(Some(h)) if self.proves(st, &h) => {}
                    _ => continue,
                }
            }
            kept.push(g);
        }
        while !kept.is_empty() {
            self.push();
            self.mute += 1;
            let (since, log) = (self.exits.len(), self.writes.len());
            let r = self.round(l, st, fr, writes, &kept);
            self.exits.truncate(since);
            self.writes.truncate(log);
            self.mute -= 1;
            self.pop();
            let holds = r?;
            if holds.iter().all(|h| *h) {
                break;
            }
            let mut holds = holds.into_iter();
            kept.retain(|_| holds.next().unwrap());
        }
        Ok(kept)
    }

    /// Which guesses still hold after a turn, if all of them held before it.
    fn round(
        &mut self,
        l: &Loop<'a>,
        st: &State,
        fr: &Frame,
        writes: &[Write],
        guesses: &[Guess<'a>],
    ) -> Res<Vec<bool>> {
        let mut head = self.head(st, writes, guesses, fr, l.e.span)?;
        match l.check {
            Some(c) => drop(self.phase(l, c, Aim::Known, &mut head, fr)?),
            None => self.turn(l, &mut head, &mut fr.clone())?,
        }
        let mut holds = Vec::new();
        for g in guesses {
            holds.push(match self.holds_now(g, &head, fr)? {
                Some(h) => self.proves(&head, &h),
                None => head.dead,
            });
        }
        Ok(holds)
    }

    /// The numbers inside of a value that is kept in parts.
    fn numbers(&self, p: &Place, v: &Val, out: &mut Vec<(Place, Term)>) {
        match v {
            Val::T(x, Ty::Int(_)) => out.push((p.clone(), x.clone())),
            Val::Tuple(vs) => {
                for (i, v) in vs.iter().enumerate() {
                    self.numbers(&p.then(Step::Field(Ty::unit(), 0, i), Ty::Never), v, out);
                }
            }
            Val::Adt(ty, variant, vs) => {
                for (i, v) in vs.iter().enumerate() {
                    let step = Step::Field(ty.clone(), *variant, i);
                    self.numbers(&p.then(step, Ty::Never), v, out);
                }
            }
            Val::Range(Some(x), hi, _) => {
                out.push((p.then(Step::Start, Ty::Never), x.clone()));
                if let Some(hi) = hi {
                    out.push((p.then(Step::End, Ty::Never), hi.clone()));
                }
            }
            Val::Iter(_, x, _) => out.push((p.then(Step::Start, Ty::Never), x.clone())),
            _ => {}
        }
    }

    fn proves(&mut self, st: &State, goal: &Term) -> bool {
        st.dead || self.solver.sees(&implies(&st.path, goal))
    }

    fn holds_now(&mut self, g: &Guess<'a>, st: &State, fr: &Frame) -> Res<Option<Term>> {
        if st.dead {
            return Ok(None);
        }
        let mut now = |p: &Place| -> Option<Term> {
            match self.read(st, p, Span::default()) {
                Ok(Val::T(x, Ty::Int(_))) => Some(x),
                _ => None,
            }
        };
        Ok(match g {
            Guess::Least(p, x) => now(p).map(|v| less(x, &v, true)),
            Guess::Most(p, x) | Guess::Inside(p, x) => now(p).map(|v| less(&v, x, true)),
            Guess::Pace(p, x, q, y) => match (now(p), now(q)) {
                (Some(a), Some(b)) => Some(eq(&sub(&a, x), &sub(&b, y))),
                _ => None,
            },
            Guess::Below(a, b) => {
                let (mut st, mut fr) = (st.clone(), fr.clone());
                let outer = self.defs.replace(Vec::new());
                let mut read = |e: &'a Expr| self.eval(e, &mut st, &mut fr);
                let (a, b) = (read(a), read(b));
                self.defs = outer;
                match (a, b) {
                    (Ok(Val::T(a, _)), Ok(Val::T(b, _))) => Some(less(&a, &b, true)),
                    _ => None,
                }
            }
        })
    }

    pub fn loop_check(&mut self, c: &'a LoopCheck, st: &mut State, fr: &mut Frame) -> Res<()> {
        let at = self.phases.iter().rposition(|p| std::ptr::eq(p.check, c));
        let Some(at) = at.filter(|_| self.defs.is_none()) else { return Ok(()) };
        let aim = self.phases[at].aim.clone();
        match aim {
            Aim::Known => {
                self.turns += 1;
                (st.turn, self.phases[at].turn) = (self.turns, self.turns);
                self.mute = self.phases[at].mute;
                for i in &c.invariants {
                    self.assume_clause(i, st, fr)?;
                }
                let mut now = Vec::new();
                if let Some(d) = &c.decreases {
                    now = self.measure(d, st, fr, false)?;
                }
                self.phases[at].aim = Aim::Again(now);
            }
            Aim::First | Aim::Again(_) => {
                let when = match aim {
                    Aim::First => "before the first turn",
                    _ => "after a turn",
                };
                for i in &c.invariants {
                    let message = format!("`invariant {}` may not hold {when}", i.text);
                    self.prove_clause(i, st, fr, Problem::new(i.expr.span, message))?;
                }
                if let Some(d) = &c.decreases {
                    let now = self.measure(d, st, fr, true)?;
                    if let Aim::Again(before) = &aim {
                        self.decreased(st, d, &now, before, d.expr.span, "a turn", fr)?;
                    }
                }
                self.kill(st);
            }
        }
        Ok(())
    }

    /// The numbers of a `decreases`. With `check`, they also have to be zero or above.
    pub fn measure(
        &mut self,
        d: &'a Clause,
        st: &State,
        fr: &Frame,
        check: bool,
    ) -> Res<Vec<Term>> {
        let span = d.expr.span;
        let (defs, v) = self.read_clause(d, st, fr)?;
        let parts = match v {
            Val::Tuple(vs) => vs,
            v => vec![v],
        };
        let mut out = Vec::new();
        for v in &parts {
            let v = self.int(v, span)?;
            out.push(self.named(v, "Int"));
        }
        let low = and(out.iter().map(|v| less(&num(0), v, true)));
        if check {
            for (goal, problem) in defs {
                self.check(st, &goal, problem);
            }
            let message = format!("`decreases {}` may go below zero", d.text);
            self.check_clause(st, &low, Problem::new(span, message), d, fr)?;
        } else {
            self.assume(st, &and(defs.into_iter().map(|d| d.0).chain([low])));
        }
        Ok(out)
    }

    /// Checks that `now` comes before `before`.
    #[expect(clippy::too_many_arguments)]
    pub fn decreased(
        &mut self,
        st: &State,
        d: &'a Clause,
        now: &[Term],
        before: &[Term],
        span: Span,
        with: &str,
        fr: &Frame,
    ) -> Res<()> {
        let mut goal = crate::smt::no();
        for (a, b) in now.iter().zip(before).rev() {
            goal = crate::smt::or([less(a, b, false), and([eq(a, b), goal])]);
        }
        let message = format!("`{}` may not decrease with {with}", d.text);
        let problem = Problem::new(span, message);
        let problem =
            if span == d.expr.span { problem } else { problem.see(d.expr.span, "declared here") };
        self.check_clause(st, &goal, problem, d, fr)
    }

    /// The way out of a function: the states in which it returns, and where.
    pub fn returns(&mut self, since: usize, st: State, v: Val, span: Span) -> Vec<Exit> {
        let mut out = self.exits.split_off(since);
        if !st.dead {
            out.push(Exit { target: Target::Return, state: st, val: v, span });
        }
        out
    }
}

/// Finds the parts `a < b` of a condition.
fn below<'a>(cond: &'a Expr, out: &mut Vec<Guess<'a>>) {
    match &cond.kind {
        ExprKind::Block(_, Some(e)) => below(e, out),
        ExprKind::Binary(BinOp::And, a, b) => {
            below(a, out);
            below(b, out);
        }
        ExprKind::Binary(BinOp::Lt, a, b) if matches!(a.ty, Ty::Int(_)) => {
            out.push(Guess::Below(a, b));
        }
        ExprKind::Binary(BinOp::Gt, a, b) if matches!(a.ty, Ty::Int(_)) => {
            out.push(Guess::Below(b, a));
        }
        _ => {}
    }
}
