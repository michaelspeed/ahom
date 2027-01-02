//! Runs a function with values that are only known by their properties.
//!
//! This follows the interpreter step by step. Where the interpreter would panic if something is
//! false, the solver is asked whether it always holds, given everything that is known at that
//! point. A branch runs both ways, and the two outcomes are joined again. What a loop changes is
//! forgotten, except for its invariants. A call of a function with a contract only relies on that
//! contract, and other functions run in place.

use crate::graph::Graph;
use crate::smt::{
    Answer, Solver, Term, add, and, eq, implies, ite, less, no, not, num, or, t, yes,
};
use crate::value::*;
use ahom_check::tir::{
    Arm, BinOp, Bind, Capture, Clause, Expr, ExprKind, FnId, LocalId, LoopId, Pat, PatKind,
    Program, Stmt, TextPart,
};
use ahom_check::ty::{AdtId, Cap, IntTy, Ty};
use ahom_syntax::Span;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Something that proofs do not cover yet.
#[derive(Clone, Debug)]
pub struct Stop {
    pub span: Span,
    pub what: String,
}

pub type Res<T = Val> = Result<T, Stop>;

pub fn stop<T>(span: Span, what: impl Into<String>) -> Res<T> {
    Err(Stop { span, what: what.into() })
}

/// Why a proof failed.
#[derive(Clone, PartialEq, Debug)]
pub struct Problem {
    pub span: Span,
    pub message: String,
    pub notes: Vec<(Option<Span>, String)>,
    /// Values for which it fails, as far as the solver can tell.
    pub values: Vec<(String, String)>,
    /// The solver gave up.
    pub unsure: bool,
}

impl Problem {
    pub fn new(span: Span, message: impl Into<String>) -> Problem {
        let (notes, values) = (Vec::new(), Vec::new());
        Problem { span, message: message.into(), notes, values, unsure: false }
    }

    pub fn see(mut self, span: Span, text: impl Into<String>) -> Problem {
        self.notes.push((Some(span), text.into()));
        self
    }

    pub fn help(mut self, text: impl Into<String>) -> Problem {
        self.notes.push((None, text.into()));
        self
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Target {
    Break(LoopId),
    Continue(LoopId),
    Return,
}

/// A way out of a loop or function.
pub struct Exit {
    pub target: Target,
    pub state: State,
    pub val: Val,
    pub span: Span,
}

const MIXED: &str = "a value that is one of several references or closures";

/// Functions that call each other deeper than this are not followed.
const DEEPEST: usize = 24;

/// After this many questions about a function that the solver did not answer with yes, no more are
/// asked. It is not proved anyway, and the questions get harder the longer it goes on, up to some that
/// the solver never answers. The same place can fail many times, such as in each turn of a loop.
const ENOUGH: usize = 16;

pub struct Exec<'a> {
    pub program: &'a Program,
    pub graph: &'a Graph,
    pub solver: Solver<'a>,
    pub names: HashMap<String, usize>,
    pub closed: HashMap<AdtId, bool>,
    /// What the solver was told in the scopes that are open: declarations and facts.
    said: HashSet<Term>,
    said_order: Vec<Term>,
    /// For each open scope: what was said before it, and how many `defs` there were.
    scopes: Vec<(usize, usize)>,
    next: usize,
    pub next_slot: SlotId,
    /// The variables of the `forall`s around the current expression.
    pub bound: Vec<Term>,
    /// While a contract is read: what has to hold so that reading it does not panic.
    pub defs: Option<Vec<(Term, Problem)>>,
    /// Above zero while something runs whose panics are looked for at another time.
    pub mute: usize,
    /// Only looking for what a loop changes.
    pub dry: bool,
    pub exits: Vec<Exit>,
    /// The functions that run in place.
    pub stack: Vec<FnId>,
    /// Structs whose invariants may be broken right now.
    pub open: Vec<AdtId>,
    pub phases: Vec<crate::loops::Phase<'a>>,
    /// Counts the turns that started with their `invariant`s.
    pub turns: usize,
    pub writes: Vec<Write>,
    pub problems: Vec<Problem>,
    /// How many questions failed.
    failed: usize,
    /// The function to prove.
    pub root: FnId,
    /// What its `decreases` gave at the start.
    pub measure: Option<Vec<Term>>,
    /// Terms whose values explain a failure.
    pub inputs: Vec<(String, Term)>,
    texts: Vec<(String, Term)>,
    /// Functions that are defined for the solver, with the name there.
    pub defined: HashMap<FnId, Term>,
    /// Functions whose equations are being written, with what `decreases` is for each.
    pub unfolding: Vec<(FnId, Vec<Term>)>,
    /// Where the program called the function of `std` that runs now, and its name.
    pub site: Option<(Span, String)>,
    /// Functions that were run with unknown arguments, because `std` calls them in its own way.
    pub tried: HashSet<FnId>,
    /// How often an equation needed something that has no place in it.
    pub outside: usize,
}

impl<'a> Exec<'a> {
    pub fn new(program: &'a Program, graph: &'a Graph, solver: Solver<'a>, root: FnId) -> Exec<'a> {
        Exec {
            program,
            graph,
            solver,
            names: HashMap::new(),
            closed: HashMap::new(),
            said: HashSet::new(),
            said_order: Vec::new(),
            scopes: Vec::new(),
            next: 0,
            next_slot: 0,
            bound: Vec::new(),
            defs: None,
            mute: 0,
            dry: false,
            exits: Vec::new(),
            stack: Vec::new(),
            open: Vec::new(),
            phases: Vec::new(),
            turns: 0,
            writes: Vec::new(),
            problems: Vec::new(),
            failed: 0,
            root,
            measure: None,
            inputs: Vec::new(),
            texts: Vec::new(),
            defined: HashMap::new(),
            unfolding: Vec::new(),
            site: None,
            tried: HashSet::new(),
            outside: 0,
        }
    }

    // The solver

    pub fn send(&mut self, line: &str) {
        self.solver.send(line);
    }

    /// Whether something is said for the first time in the scopes that are open.
    pub fn declare(&mut self, what: &str) -> bool {
        let new = self.said.insert(what.into());
        if new {
            self.said_order.push(what.into());
        }
        new
    }

    pub fn push(&mut self) {
        self.scopes.push((self.said_order.len(), self.defs.as_ref().map_or(0, Vec::len)));
        self.solver.push();
    }

    pub fn pop(&mut self) {
        let (at, defs) = self.scopes.pop().unwrap();
        // These use names that only the scope knows.
        self.defs.iter_mut().for_each(|d| d.truncate(defs));
        for w in self.said_order.split_off(at) {
            self.said.remove(&w);
        }
        self.texts.retain(|t| self.said.contains(&t.1));
        self.defined.retain(|_, n| self.said.contains(n));
        self.solver.pop();
    }

    /// Something unknown of a sort. Inside of a `forall`, it can differ for each item.
    pub fn unknown(&mut self, sort: &str) -> Term {
        self.next += 1;
        self.outside += 1;
        let name = format!("x{}", self.next);
        self.send(&format!(
            "(declare-fun {name} ({}) {sort})",
            vec!["Int"; self.bound.len()].join(" ")
        ));
        if self.bound.is_empty() {
            t(name)
        } else {
            t(format!("({name} {})", self.bound.join(" ")))
        }
    }

    /// A short name for a term that is used again and again.
    pub fn named(&mut self, term: Term, sort: &str) -> Term {
        if term.len() < 24 || !self.bound.is_empty() || !self.unfolding.is_empty() {
            return term;
        }
        self.next += 1;
        let name = format!("d{}", self.next);
        self.send(&format!("(define-fun {name} () {sort} {term})"));
        t(name)
    }

    /// Tells the solver something that is true.
    pub fn say(&mut self, fact: &Term) {
        if &**fact == "true" {
            return;
        }
        // The variables of an equation mean nothing outside of it.
        if !self.unfolding.is_empty() {
            return;
        }
        if self.bound.is_empty() {
            self.send(&format!("(assert {fact})"));
            return;
        }
        let vars: String = self.bound.iter().map(|v| format!("({v} Int)")).collect();
        self.send(&format!("(assert (forall ({vars}) {fact}))"));
    }

    /// What has to hold for the current expression to be reached.
    fn guard(&self, st: &State) -> Term {
        let defs = self.defs.iter().flatten().map(|d| d.0.clone());
        and(std::iter::once(st.path.clone()).chain(defs))
    }

    /// Something that is true whenever this point is reached.
    pub fn assume(&mut self, st: &State, fact: &Term) {
        if !st.dead {
            let g = self.guard(st);
            self.say(&implies(&g, fact));
        }
    }

    /// Something that has to be true whenever this point is reached.
    pub fn check(&mut self, st: &State, goal: &Term, problem: Problem) {
        if st.dead || &**goal == "true" {
            return;
        }
        let whole = implies(&st.path, goal);
        if &*whole == "true" {
            return;
        }
        if let Some(d) = &mut self.defs {
            d.push((whole, problem));
            return;
        }
        if self.mute == 0 {
            self.ask(&whole, problem, &[]);
        }
        self.say(&whole);
    }

    /// Whether something is true for sure. It is no problem if not, so it does not count as one.
    pub fn certain(&mut self, goal: &Term) -> bool {
        matches!(self.solver.ask(goal, &[]), Answer::Proved)
    }

    pub fn ask(&mut self, goal: &Term, mut problem: Problem, more: &[(String, Term)]) {
        if self.failed >= ENOUGH {
            return;
        }
        if let Some((span, name)) = &self.site
            && problem.span != *span
        {
            problem = problem.see(Span::default(), "");
            let there = std::mem::replace(&mut problem.span, *span);
            *problem.notes.last_mut().unwrap() = (Some(there), format!("in `{name}`"));
        }
        let shown: Vec<(String, Term)> = more.iter().chain(&self.inputs).cloned().collect();
        let terms: Vec<Term> = shown.iter().map(|s| s.1.clone()).collect();
        match self.solver.ask(goal, &terms) {
            Answer::Proved => return,
            Answer::Unknown => problem.unsure = true,
            Answer::Fails(values) => {
                for ((name, _), v) in shown.into_iter().zip(&values) {
                    if let Some(v) = crate::smt::plain(v)
                        && !problem.values.iter().any(|w| w.0 == name)
                    {
                        problem.values.push((name, v));
                    }
                }
                // The solver also names items after the end of a list.
                let all = problem.values.clone();
                problem.values.retain(|(name, _)| {
                    let Some((list, i)) = name.strip_suffix(']').and_then(|n| n.rsplit_once('['))
                    else {
                        return true;
                    };
                    let len = format!("{list}.len()");
                    let len = all.iter().find(|v| v.0 == len).and_then(|v| v.1.parse().ok());
                    i.parse::<u64>().is_ok_and(|i| len.is_some_and(|n: u64| i < n))
                });
            }
        }
        let same = |p: &&mut Problem| p.span == problem.span && p.message == problem.message;
        if self.problems.iter_mut().find(same).is_none() {
            self.problems.push(problem);
        }
        self.failed += 1;
        if self.failed == ENOUGH {
            let text = "no more problems were looked for in this function";
            self.problems.last_mut().unwrap().notes.push((None, text.into()));
        }
    }

    // States

    pub fn dead(&self) -> Val {
        Val::Tuple(Vec::new())
    }

    pub fn kill(&self, st: &mut State) {
        st.dead = true;
        st.path = no();
    }

    /// The same state, if a condition holds.
    pub fn when(&mut self, st: &State, cond: &Term) -> State {
        let mut out = st.clone();
        if &**cond == "false" {
            self.kill(&mut out);
        } else if !st.dead {
            let path = and([st.path.clone(), cond.clone()]);
            out.path = self.named(path, "Bool");
        }
        out
    }

    /// Joins the ways that a branch went. `before` is the state in front of it, and each way comes
    /// with the path that it started with.
    pub fn join(&mut self, before: &State, ways: Vec<(State, Val, Term)>) -> (State, Val) {
        let whole = ways.iter().all(|w| w.0.path == w.2);
        let ways: Vec<(State, Val)> = ways.into_iter().map(|w| (w.0, w.1)).collect();
        let (mut st, val) = self.merge(ways);
        // Together they are all that could happen.
        if whole && !st.dead {
            st.path = before.path.clone();
        }
        (st, val)
    }

    pub fn merge(&mut self, mut ways: Vec<(State, Val)>) -> (State, Val) {
        ways.retain(|w| !w.0.dead);
        if ways.len() < 2 {
            return ways.pop().unwrap_or_else(|| {
                (State { slots: Vec::new(), path: no(), dead: true, turn: 0 }, self.dead())
            });
        }
        let path = or(ways.iter().map(|w| w.0.path.clone()));
        let path = self.named(path, "Bool");
        let most = ways.iter().map(|w| w.0.slots.len()).max().unwrap();
        let mut slots = Vec::with_capacity(most);
        for i in 0..most {
            let held: Vec<(Term, Rc<Val>)> = ways
                .iter()
                .filter_map(|w| Some((w.0.path.clone(), w.0.slots.get(i)?.clone()?)))
                .collect();
            slots.push(match &held[..] {
                [] => None,
                [first, rest @ ..] if rest.iter().all(|r| Rc::ptr_eq(&r.1, &first.1)) => {
                    Some(first.1.clone())
                }
                _ => {
                    let held: Vec<(Term, Val)> =
                        held.iter().map(|h| (h.0.clone(), (*h.1).clone())).collect();
                    Some(Rc::new(self.choose(&held)))
                }
            });
        }
        let vals: Vec<(Term, Val)> = ways.iter().map(|w| (w.0.path.clone(), w.1.clone())).collect();
        let val = self.choose(&vals);
        let turn = ways.iter().map(|w| w.0.turn).max().unwrap();
        (State { slots, path, dead: false, turn }, val)
    }

    /// The value whose condition holds. One of them always does.
    pub fn choose(&mut self, of: &[(Term, Val)]) -> Val {
        let first = &of[0].1;
        if of.iter().all(|o| o.1 == *first) {
            return first.clone();
        }
        let terms = |pick: &dyn Fn(&Val) -> Option<Term>| -> Option<Term> {
            let all: Option<Vec<Term>> = of.iter().map(|o| pick(&o.1)).collect();
            let mut all = all?;
            let mut out = all.pop()?;
            for ((c, _), a) in of.iter().zip(all).rev() {
                out = ite(c, &a, &out);
            }
            Some(out)
        };
        let parts = |s: &mut Self, get: &dyn Fn(&Val) -> Option<&Vec<Val>>| -> Option<Vec<Val>> {
            let all: Option<Vec<&Vec<Val>>> = of.iter().map(|o| get(&o.1)).collect();
            let all = all?;
            let n = all[0].len();
            if all.iter().any(|a| a.len() != n) {
                return None;
            }
            let one = |s: &mut Self, i: usize| {
                let of: Vec<(Term, Val)> =
                    of.iter().zip(&all).map(|(o, a)| (o.0.clone(), a[i].clone())).collect();
                s.choose(&of)
            };
            Some((0..n).map(|i| one(s, i)).collect())
        };
        let found = match first {
            Val::Tuple(_) => parts(self, &|v| match v {
                Val::Tuple(vs) => Some(vs),
                _ => None,
            })
            .map(Val::Tuple),
            Val::Adt(ty, variant, _) => parts(self, &|v| match v {
                Val::Adt(_, w, vs) if w == variant => Some(vs),
                _ => None,
            })
            .map(|vs| Val::Adt(ty.clone(), *variant, vs)),
            Val::Range(_, _, ty) => {
                let end = |second: bool| {
                    move |v: &Val| match v {
                        Val::Range(a, b, _) => {
                            if second {
                                b.clone()
                            } else {
                                a.clone()
                            }
                        }
                        _ => None,
                    }
                };
                let same = |second: bool| {
                    let has = end(second)(first).is_some();
                    of.iter().all(|o| end(second)(&o.1).is_some() == has)
                };
                let (lo, hi) = (terms(&end(false)), terms(&end(true)));
                (same(false) && same(true)).then(|| Val::Range(lo, hi, ty.clone()))
            }
            Val::Iter(src, ..) => {
                let at = |v: &Val| match v {
                    Val::Iter(_, p, _) => Some(p.clone()),
                    _ => None,
                };
                let end = |v: &Val| match v {
                    Val::Iter(_, _, e) => Some(e.clone()),
                    _ => None,
                };
                let (at, end) = (terms(&at), terms(&end));
                let same = of.iter().all(|o| matches!(&o.1, Val::Iter(s, ..) if s == src));
                let src = match src {
                    s if same => Some(s.clone()),
                    Src::Items(_, ty) => terms(&|v| match v {
                        Val::Iter(Src::Items(a, _), ..) => Some(a.clone()),
                        _ => None,
                    })
                    .map(|a| Src::Items(a, ty.clone())),
                    Src::Mut(_) => None,
                };
                match (src, at, end) {
                    (Some(s), Some(a), Some(e)) => Some(Val::Iter(s, a, e)),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(v) = found {
            return v;
        }
        let v = self.one_term(of);
        if let Val::Unknown(_) = v
            && let Some(v) = self.either(of)
        {
            return v;
        }
        v
    }

    /// The variants that an enum can have, each with its own fields.
    fn either(&mut self, of: &[(Term, Val)]) -> Option<Val> {
        let mut ways: Vec<(usize, Vec<(Term, Vec<Val>)>)> = Vec::new();
        let mut whole = None;
        let mut more =
            |variant: usize, c: Term, vs: &Vec<Val>| match ways.iter_mut().find(|w| w.0 == variant)
            {
                Some(w) => w.1.push((c, vs.clone())),
                None => ways.push((variant, vec![(c, vs.clone())])),
            };
        for (c, v) in of {
            match v {
                Val::Adt(ty, variant, vs) => {
                    whole = Some(ty.clone());
                    more(*variant, c.clone(), vs);
                }
                Val::Either(ty, all) => {
                    whole = Some(ty.clone());
                    for (d, variant, vs) in all {
                        more(*variant, and([c.clone(), d.clone()]), vs);
                    }
                }
                _ => return None,
            }
        }
        let mut out = Vec::new();
        for (variant, all) in ways {
            let c = or(all.iter().map(|a| a.0.clone()));
            let c = self.named(c, "Bool");
            let fields = (0..all[0].1.len()).map(|i| {
                let of: Vec<(Term, Val)> =
                    all.iter().map(|a| (a.0.clone(), a.1[i].clone())).collect();
                self.choose(&of)
            });
            let fields = fields.collect();
            out.push((c, variant, fields));
        }
        Some(Val::Either(whole?, out))
    }

    fn one_term(&mut self, of: &[(Term, Val)]) -> Val {
        // Anything else has to be a term.
        let ty = of.iter().find_map(|o| match &o.1 {
            Val::T(_, ty) | Val::Adt(ty, ..) | Val::Either(ty, _) => Some(ty.clone()),
            _ => None,
        });
        let Some(ty) = ty else { return Val::Unknown(MIXED) };
        let mut all = Vec::new();
        for (c, v) in of {
            match self.term(v, Span::default()) {
                Ok(v) => all.push((c.clone(), v)),
                Err(_) => return Val::Unknown(MIXED),
            }
        }
        let mut out = all.pop().unwrap().1;
        for (c, a) in all.into_iter().rev() {
            out = ite(&c, &a, &out);
        }
        match self.sort(&ty, Span::default()) {
            Ok(sort) => Val::T(self.named(out, &sort), ty),
            Err(_) => Val::Unknown(MIXED),
        }
    }

    // Values

    /// The solver's form of a value.
    pub fn term(&mut self, v: &Val, span: Span) -> Res<Term> {
        match v {
            Val::T(t, _) => Ok(t.clone()),
            Val::Tuple(vs) => {
                let mut parts = Vec::new();
                let mut tys = Vec::new();
                for v in vs {
                    parts.push(self.term(v, span)?);
                    tys.push(self.type_of(v, span)?);
                }
                self.make(&Ty::Tuple(tys), 0, &parts, span)
            }
            Val::Adt(ty, variant, vs) => {
                if let Ty::Adt(id, _) = ty
                    && self.closed(*id)
                {
                    // Nothing in it can be seen again, except for what could change.
                    for v in vs {
                        self.term(v, span)?;
                    }
                    let sort = self.sort(ty, span)?;
                    return Ok(self.unknown(&sort));
                }
                let parts = vs.iter().map(|v| self.term(v, span)).collect::<Res<Vec<_>>>()?;
                self.make(ty, *variant, &parts, span)
            }
            Val::Either(ty, all) => {
                let mut out: Option<Term> = None;
                for (c, variant, vs) in all.iter().rev() {
                    let v = self.term(&Val::Adt(ty.clone(), *variant, vs.clone()), span)?;
                    out = Some(match out {
                        Some(o) => ite(c, &v, &o),
                        None => v,
                    });
                }
                Ok(out.expect("there is a variant"))
            }
            Val::Range(_, _, ty) => {
                let sort = self.sort(&Ty::Range(Box::new(ty.clone())), span)?;
                Ok(self.unknown(&sort))
            }
            Val::Ref(_) => stop(span, "a `&mut` reference inside of another value"),
            Val::Unknown(why) => stop(span, *why),
            Val::Iter(..) => stop(span, "an iterator inside of another value"),
            Val::Closure(..) | Val::Fn(_) | Val::Foreign => {
                stop(span, "a function inside of another value")
            }
            Val::Dyn(..) => stop(span, "a `dyn` value inside of another value"),
        }
    }

    fn type_of(&self, v: &Val, span: Span) -> Res<Ty> {
        match v {
            Val::T(_, ty) | Val::Adt(ty, ..) | Val::Either(ty, _) => Ok(ty.clone()),
            Val::Tuple(vs) => {
                Ok(Ty::Tuple(vs.iter().map(|v| self.type_of(v, span)).collect::<Res<_>>()?))
            }
            Val::Range(_, _, ty) => Ok(Ty::Range(Box::new(ty.clone()))),
            _ => stop(span, "a reference or closure inside of another value"),
        }
    }

    pub fn int(&self, v: &Val, span: Span) -> Res<Term> {
        match v {
            Val::T(t, _) => Ok(t.clone()),
            Val::Unknown(why) => stop(span, *why),
            _ => stop(span, "this value"),
        }
    }

    /// Any value of a type.
    pub fn any(&mut self, st: &State, ty: &Ty, span: Span) -> Res {
        match ty {
            Ty::Never => return Ok(self.dead()),
            Ty::Ref(true, _) => return stop(span, "a `&mut` reference that comes from elsewhere"),
            Ty::Closure(..) | Ty::Fn(..) => return Ok(Val::Foreign),
            Ty::Iter(of) => {
                let sort = self.sort(of, span)?;
                let items = self.unknown(&format!("(Array Int {sort})"));
                let end = self.unknown("Int");
                self.say(&less(&num(0), &end, true));
                return Ok(Val::Iter(Src::Items(items, (**of).clone()), num(0), end));
            }
            Ty::Range(_) => return Ok(Val::Unknown("a range that comes from elsewhere")),
            Ty::Ref(false, t) | Ty::Box(t) if !self.plain(t) || matches!(**t, Ty::Iter(_)) => {
                return self.any(st, t, span);
            }
            Ty::Tuple(ts) if !self.plain(ty) => {
                let vs = ts.iter().map(|t| self.any(st, t, span)).collect::<Res<_>>()?;
                return Ok(Val::Tuple(vs));
            }
            Ty::Adt(id, _) if !self.plain(ty) => {
                let program = self.program;
                let adt = &program.adts[*id];
                let [only] = &adt.variants[..] else {
                    return stop(span, "an enum with `&mut` references or closures");
                };
                let vs = only.fields.iter().map(|f| self.any(st, &f.1, span));
                return Ok(Val::Adt(ty.clone(), 0, vs.collect::<Res<_>>()?));
            }
            _ => {}
        }
        let sort = self.sort(ty, span)?;
        let x = self.unknown(&sort);
        self.facts(st, &x, ty, span)?;
        Ok(Val::T(x, ty.clone()))
    }

    /// Whether a number has a place in a type.
    pub fn fits(&self, v: &Term, ty: IntTy) -> Term {
        let max = t(ty.max().to_string());
        let most = match crate::smt::as_num(v) {
            Some(n) if ty.max() > i128::MAX as u128 => {
                if n >= 0 {
                    yes()
                } else {
                    no()
                }
            }
            _ => less(v, &max, true),
        };
        and([less(&num(ty.min()), v, true), most])
    }

    /// What the type alone says about a value.
    pub fn facts(&mut self, st: &State, x: &Term, ty: &Ty, span: Span) -> Res<()> {
        if !self.unfolding.is_empty() {
            return Ok(());
        }
        let ty = bare(ty);
        let fact = match ty {
            Ty::Int(i) => self.fits(x, *i),
            Ty::Char => t(format!("(or (<= 0 {x} 55295) (<= 57344 {x} 1114111))")),
            Ty::Array(_, n) => match n.len() {
                Some(n) => eq(&self.len_of(x, ty, span)?, &num(n as i128)),
                None => return Ok(()),
            },
            Ty::Vec(_) | Ty::Slice(_) => {
                let len = self.len_of(x, ty, span)?;
                and([less(&num(0), &len, true), less(&len, &num(i64::MAX as i128), true)])
            }
            Ty::Adt(id, _) => {
                let invariant = self.program.adts[*id].invariant.is_some();
                if !invariant
                    || self.open.contains(id)
                    || !self.declare(&format!("{} {x}", st.path))
                {
                    return Ok(());
                }
                let holds = self.sound(st, &Val::T(x.clone(), ty.clone()), ty, *id, span)?;
                self.assume(st, &holds);
                return Ok(());
            }
            _ => return Ok(()),
        };
        // A contract may talk about values that no program could have.
        if self.defs.is_some() || !self.bound.is_empty() {
            self.assume(st, &fact);
        } else if self.declare(&fact) {
            self.say(&fact);
        }
        Ok(())
    }

    // Lists

    pub fn items_of(&mut self, list: &str, ty: &Ty, span: Span) -> Res<Term> {
        let sort = self.sort(ty, span)?;
        Ok(match made(list, &sort) {
            Some(parts) => parts.0,
            None => t(format!("({sort}_items {list})")),
        })
    }

    pub fn len_of(&mut self, list: &str, ty: &Ty, span: Span) -> Res<Term> {
        let sort = self.sort(ty, span)?;
        Ok(match made(list, &sort) {
            Some(parts) => parts.1,
            None => t(format!("({sort}_len {list})")),
        })
    }

    pub fn list(&mut self, items: &Term, len: &Term, ty: &Ty, span: Span) -> Res<Term> {
        let sort = self.sort(ty, span)?;
        Ok(t(format!("(mk{sort} {items} {len})")))
    }

    /// An array that differs from others in a way that `rule` says for the item at `i`.
    pub fn array(&mut self, sort: &str, rule: impl Fn(&str, &str) -> Term) -> Term {
        let new = self.unknown(&format!("(Array Int {sort})"));
        let i: Term = t(format!("i{}", self.next));
        let fact = rule(&format!("(select {new} {i})"), &i);
        let vars: String = self.bound.iter().chain([&i]).map(|v| format!("({v} Int)")).collect();
        if !self.unfolding.is_empty() {
            return new;
        }
        self.send(&format!("(assert (forall ({vars}) (! {fact} :pattern ((select {new} {i})))))"));
        new
    }

    /// Some items of a list, as a list.
    pub fn slice(&mut self, list: &Term, ty: &Ty, lo: &Term, len: &Term, span: Span) -> Res<Term> {
        let items = self.items_of(list, ty, span)?;
        if &**lo == "0" {
            return self.list(&items, len, ty, span);
        }
        let of = item(ty).unwrap().clone();
        let sort = self.sort(&of, span)?;
        let new = self.array(&sort, |x, i| eq(&t(x), &t(format!("(select {items} (+ {i} {lo}))"))));
        // The same from the other side, so that what is known about the list helps with the part.
        let i: Term = t(format!("j{}", self.next));
        let vars: String = self.bound.iter().chain([&i]).map(|v| format!("({v} Int)")).collect();
        if !self.unfolding.is_empty() {
            return stop(span, "a part of a list in a function of a contract that calls itself");
        }
        self.send(&format!(
            "(assert (forall ({vars}) (! (= (select {items} {i}) (select {new} (- {i} {lo}))) \
             :pattern ((select {items} {i})))))"
        ));
        self.list(&new, len, ty, span)
    }

    // Places

    pub fn slot(&mut self, st: &mut State, v: Val) -> SlotId {
        let at = self.next_slot;
        self.next_slot += 1;
        if st.slots.len() <= at {
            st.slots.resize(at + 1, None);
        }
        st.slots[at] = Some(Rc::new(v));
        at
    }

    /// A new place that holds a value.
    pub fn temp(&mut self, st: &mut State, v: Val, ty: &Ty) -> Place {
        Place { slot: self.slot(st, v), path: Vec::new(), ty: ty.clone() }
    }

    pub fn read(&mut self, st: &State, p: &Place, span: Span) -> Res {
        let Some(Some(v)) = st.slots.get(p.slot) else {
            return if st.dead {
                Ok(self.dead())
            } else {
                stop(span, "a variable without a value")
            };
        };
        let mut v = (**v).clone();
        for step in &p.path {
            v = self.get(st, &v, step, span)?;
        }
        Ok(v)
    }

    pub fn get(&mut self, st: &State, v: &Val, step: &Step, span: Span) -> Res {
        match (v, step) {
            (Val::Unknown(why), _) => stop(span, *why),
            (Val::Tuple(vs), Step::Field(_, _, i)) => match vs.get(*i) {
                Some(v) => Ok(v.clone()),
                None => stop(span, "this field"),
            },
            (Val::Adt(_, v, vs), Step::Field(_, w, i)) => {
                Ok(if v == w { vs[*i].clone() } else { Val::Unknown("a field of another variant") })
            }
            (Val::Either(_, all), Step::Field(_, w, i)) => {
                Ok(match all.iter().find(|a| a.1 == *w) {
                    Some(a) => a.2[*i].clone(),
                    None => Val::Unknown("a field of another variant"),
                })
            }
            (Val::T(x, _), Step::Field(ty, variant, i)) => {
                let field = self.field_type(ty, *variant, *i);
                let part = self.part(x, ty, *variant, *i, span)?;
                self.facts(st, &part, &field, span)?;
                Ok(Val::T(part, field))
            }
            (Val::T(x, ty), Step::Index(i)) => {
                let of = item(ty).unwrap().clone();
                let items = self.items_of(x, bare(ty), span)?;
                let one = t(format!("(select {items} {i})"));
                self.facts(st, &one, &of, span)?;
                Ok(Val::T(one, of))
            }
            (Val::T(x, ty), Step::Part(lo, len)) => {
                let part = self.slice(x, bare(ty), lo, len, span)?;
                let ty = Ty::Slice(Box::new(item(ty).unwrap().clone()));
                Ok(Val::T(part, ty))
            }
            (Val::Dyn(v, _), Step::Inner) => Ok((**v).clone()),
            (Val::Range(Some(lo), _, ty), Step::Start) => Ok(Val::T(lo.clone(), ty.clone())),
            (Val::Range(_, Some(hi), ty), Step::End) => Ok(Val::T(hi.clone(), ty.clone())),
            (Val::Iter(_, at, _), Step::Start) => Ok(Val::T(at.clone(), Ty::Int(IntTy::Usize))),
            _ => stop(span, "this part of a value"),
        }
    }

    pub fn field_type(&self, ty: &Ty, variant: usize, i: usize) -> Ty {
        match ty {
            Ty::Tuple(ts) => ts[i].clone(),
            Ty::Adt(id, _) => self.program.adts[*id].variants[variant].fields[i].1.clone(),
            _ => unreachable!("only these have fields"),
        }
    }

    /// Changes a place.
    pub fn write(&mut self, st: &mut State, p: &Place, v: Val, span: Span) -> Res<()> {
        if st.dead {
            return Ok(());
        }
        let known = p
            .path
            .iter()
            .position(|s| matches!(s, Step::Index(_) | Step::Part(..)))
            .unwrap_or(p.path.len());
        let items = known < p.path.len();
        self.writes.push(Write { slot: p.slot, path: p.path[..known].to_vec(), items });
        if p.path.is_empty() {
            st.slots[p.slot] = Some(Rc::new(v));
            return Ok(());
        }
        let Some(Some(old)) = st.slots.get(p.slot).cloned() else {
            return stop(span, "a variable without a value");
        };
        let new = self.set(st, &old, &p.path, v, span)?;
        st.slots[p.slot] = Some(Rc::new(new));
        Ok(())
    }

    /// The value `v` with another part.
    fn set(&mut self, st: &State, v: &Val, path: &[Step], new: Val, span: Span) -> Res {
        let [step, rest @ ..] = path else { return Ok(new) };
        let new = if rest.is_empty() {
            new
        } else {
            let inner = self.get(st, v, step, span)?;
            self.set(st, &inner, rest, new, span)?
        };
        Ok(match (v, step) {
            (Val::Tuple(vs), Step::Field(_, _, i)) => {
                let mut vs = vs.clone();
                vs[*i] = new;
                Val::Tuple(vs)
            }
            (Val::Adt(ty, variant, vs), Step::Field(_, _, i)) => {
                let mut vs = vs.clone();
                vs[*i] = new;
                Val::Adt(ty.clone(), *variant, vs)
            }
            (Val::Either(ty, all), Step::Field(_, w, i)) => {
                let mut all = all.clone();
                for a in all.iter_mut().filter(|a| a.1 == *w) {
                    a.2[*i] = new.clone();
                }
                Val::Either(ty.clone(), all)
            }
            (Val::T(x, whole), Step::Field(ty, variant, i)) => {
                let n = match ty {
                    Ty::Tuple(ts) => ts.len(),
                    Ty::Adt(id, _) => self.program.adts[*id].variants[*variant].fields.len(),
                    _ => unreachable!("only these have fields"),
                };
                let mut parts = Vec::new();
                for j in 0..n {
                    parts.push(if j == *i {
                        self.term(&new, span)?
                    } else {
                        self.part(x, ty, *variant, j, span)?
                    });
                }
                let new = self.make(ty, *variant, &parts, span)?;
                let sort = self.sort(ty, span)?;
                Val::T(self.named(new, &sort), whole.clone())
            }
            (Val::T(x, ty), Step::Index(i)) => {
                let list = bare(ty).clone();
                let (items, len) = (self.items_of(x, &list, span)?, self.len_of(x, &list, span)?);
                let new = self.term(&new, span)?;
                let items = t(format!("(store {items} {i} {new})"));
                let new = self.list(&items, &len, &list, span)?;
                let sort = self.sort(&list, span)?;
                Val::T(self.named(new, &sort), ty.clone())
            }
            (Val::T(x, ty), Step::Part(lo, n)) => {
                let list = bare(ty).clone();
                let (items, len) = (self.items_of(x, &list, span)?, self.len_of(x, &list, span)?);
                let new = self.term(&new, span)?;
                let part = self.items_of(&new, &list, span)?;
                let of = self.sort(&item(&list).unwrap().clone(), span)?;
                let items = self.array(&of, |x, i| {
                    let inside = t(format!("(and (<= {lo} {i}) (< {i} (+ {lo} {n})))"));
                    let a = t(format!("(select {part} (- {i} {lo}))"));
                    let b = t(format!("(select {items} {i})"));
                    eq(&t(x), &ite(&inside, &a, &b))
                });
                let new = self.list(&items, &len, &list, span)?;
                let sort = self.sort(&list, span)?;
                Val::T(self.named(new, &sort), ty.clone())
            }
            (Val::Dyn(_, table), Step::Inner) => Val::Dyn(Box::new(new), *table),
            (Val::Range(_, hi, ty), Step::Start) => {
                Val::Range(Some(self.int(&new, span)?), hi.clone(), ty.clone())
            }
            (Val::Range(lo, _, ty), Step::End) => {
                Val::Range(lo.clone(), Some(self.int(&new, span)?), ty.clone())
            }
            (Val::Iter(src, _, end), Step::Start) => {
                Val::Iter(src.clone(), self.int(&new, span)?, end.clone())
            }
            (Val::Unknown(why), _) => return stop(span, *why),
            _ => return stop(span, "a change of this part of a value"),
        })
    }

    /// The length of the list at a place.
    pub fn len(&mut self, st: &State, p: &Place, span: Span) -> Res<Term> {
        if let Some(Step::Part(_, len)) = p.path.last() {
            return Ok(len.clone());
        }
        let v = self.read(st, p, span)?;
        let x = self.term(&v, span)?;
        let ty = bare(&p.ty).clone();
        self.facts(st, &x, &ty, span)?;
        self.len_of(&x, &ty, span)
    }

    /// The place of an item. Parts of a list are places in the whole one.
    pub fn at(&self, p: &Place, i: &Term) -> Place {
        let ty = item(&p.ty).unwrap().clone();
        if let Some(Step::Part(lo, _)) = p.path.last() {
            let mut whole = p.clone();
            let i = add(lo, i);
            whole.path.pop();
            return whole.then(Step::Index(i), ty);
        }
        p.then(Step::Index(i.clone()), ty)
    }

    /// The place that an expression names, or a new one that holds its value.
    pub fn place(&mut self, e: &'a Expr, st: &mut State, fr: &mut Frame) -> Res<Place> {
        let span = e.span;
        Ok(match &e.kind {
            ExprKind::Local(id) => match fr[*id] {
                Some(slot) => Place { slot, path: Vec::new(), ty: e.ty.clone() },
                None if st.dead => self.temp(st, Val::Tuple(Vec::new()), &e.ty),
                None => return stop(span, "a variable without a value"),
            },
            ExprKind::Field(inner, i) => {
                let p = self.place(inner, st, fr)?;
                p.then(Step::Field(inner.ty.clone(), 0, *i), e.ty.clone())
            }
            ExprKind::Deref(inner) => {
                let p = self.place(inner, st, fr)?;
                if let Ty::Box(_) = inner.ty {
                    return Ok(Place { ty: e.ty.clone(), ..p });
                }
                if st.dead {
                    return Ok(p);
                }
                let v = self.read(st, &p, span)?;
                self.behind(st, v, &e.ty)
            }
            ExprKind::Index(base, i) => {
                let p = self.place(base, st, fr)?;
                let i = self.eval(i, st, fr)?;
                if st.dead {
                    return Ok(p);
                }
                let i = self.int(&i, span)?;
                let len = self.len(st, &p, span)?;
                let inside = and([less(&num(0), &i, true), less(&i, &len, false)]);
                self.check(st, &inside, Problem::new(span, "this index may be out of bounds"));
                self.at(&p, &i)
            }
            ExprKind::Slice(base, range) => {
                let p = self.place(base, st, fr)?;
                let r = self.eval(range, st, fr)?;
                if st.dead {
                    return Ok(p);
                }
                let Val::Range(lo, hi, _) = r else {
                    return stop(span, "a range that comes from elsewhere");
                };
                let lo = lo.unwrap_or_else(|| num(0));
                if matches!(bare(&p.ty), Ty::Str | Ty::String) {
                    let text = self.read(st, &p, span)?;
                    let part = self.text_part(st, &text, lo, hi, span)?;
                    return Ok(self.temp(st, part, &e.ty));
                }
                let len = self.len(st, &p, span)?;
                let hi = hi.unwrap_or_else(|| len.clone());
                let inside =
                    and([less(&num(0), &lo, true), less(&lo, &hi, true), less(&hi, &len, true)]);
                self.check(st, &inside, Problem::new(span, "this range may be out of bounds"));
                let n = crate::smt::sub(&hi, &lo);
                let (whole, lo) = match p.path.last() {
                    Some(Step::Part(from, _)) => {
                        let from = from.clone();
                        let mut p = p.clone();
                        p.path.pop();
                        (p, add(&from, &lo))
                    }
                    _ => (p, lo),
                };
                whole.then(Step::Part(lo, n), e.ty.clone())
            }
            _ => {
                let v = self.eval(e, st, fr)?;
                self.temp(st, v, &e.ty)
            }
        })
    }

    /// Where a reference leads.
    pub fn behind(&mut self, st: &mut State, v: Val, ty: &Ty) -> Place {
        match v {
            Val::Ref(p) => p,
            v => self.temp(st, v, ty),
        }
    }

    // Expressions

    pub fn all(&mut self, es: &'a [Expr], st: &mut State, fr: &mut Frame) -> Res<Vec<Val>> {
        es.iter().map(|e| self.eval(e, st, fr)).collect()
    }

    pub fn eval(&mut self, e: &'a Expr, st: &mut State, fr: &mut Frame) -> Res {
        if st.dead {
            return Ok(self.dead());
        }
        let span = e.span;
        let unit = Val::Tuple(Vec::new());
        Ok(match &e.kind {
            ExprKind::Int(v) => {
                let n = match e.ty {
                    Ty::Int(IntTy::U128) => t((*v as u128).to_string()),
                    _ => num(*v),
                };
                Val::T(n, e.ty.clone())
            }
            ExprKind::Float(v) => Val::T(self.float(*v, &e.ty), e.ty.clone()),
            ExprKind::Bool(b) => Val::T(if *b { yes() } else { no() }, Ty::Bool),
            ExprKind::Char(c) => Val::T(num(*c as i128), Ty::Char),
            ExprKind::Str(s) => self.literal(s, span)?,
            ExprKind::Text(parts) => {
                let mut out = self.literal("", span)?;
                for p in parts {
                    let next = match p {
                        TextPart::Text(s) => self.literal(s, span)?,
                        TextPart::Value { expr, debug } => {
                            let v = self.eval(expr, st, fr)?;
                            if st.dead {
                                return Ok(self.dead());
                            }
                            self.shown(st, &v, &expr.ty, *debug, expr.span)?
                        }
                    };
                    out = self.join_texts(&out, &next, span)?;
                }
                out
            }
            ExprKind::Const(id, _) => {
                let program = self.program;
                let body = &program.consts[*id];
                self.eval(&body.expr, st, &mut vec![None; body.locals])?
            }
            ExprKind::Static(_) => match &e.ty {
                Ty::Ref(_, t) => self.any(st, t, span)?,
                t => self.any(st, t, span)?,
            },
            ExprKind::Tuple(es) => Val::Tuple(self.all(es, st, fr)?),
            ExprKind::Array(es) => {
                let vs = self.all(es, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                let of = self.sort(item(&e.ty).unwrap(), span)?;
                let mut items = self.unknown(&format!("(Array Int {of})"));
                for (i, v) in vs.iter().enumerate() {
                    let v = self.term(v, span)?;
                    items = t(format!("(store {items} {i} {v})"));
                }
                let items = self.named(items, &format!("(Array Int {of})"));
                Val::T(self.list(&items, &num(vs.len() as i128), &e.ty, span)?, e.ty.clone())
            }
            ExprKind::Param(_) => unreachable!("numbers have replaced them"),
            ExprKind::Repeat(of) => {
                let v = self.eval(of, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                let v = self.term(&v, span)?;
                let sort = self.sort(item(&e.ty).unwrap(), span)?;
                let items = t(format!("((as const (Array Int {sort})) {v})"));
                let n = num(e.ty.len().unwrap() as i128);
                Val::T(self.list(&items, &n, &e.ty, span)?, e.ty.clone())
            }
            ExprKind::Adt { adt, variant, fields, base } => {
                let program = self.program;
                let n = program.adts[*adt].variants[*variant].fields.len();
                let mut out = vec![Val::Unknown("a missing field"); n];
                for (i, e) in fields {
                    out[*i] = self.eval(e, st, fr)?;
                }
                if let Some(b) = base {
                    let p = self.place(&b.expr, st, fr)?;
                    for (i, ty, _) in &b.fields {
                        let step = Step::Field(b.expr.ty.clone(), *variant, *i);
                        out[*i] = self.read(st, &p.then(step, ty.clone()), span)?;
                    }
                }
                if st.dead {
                    return Ok(self.dead());
                }
                let v = Val::Adt(e.ty.clone(), *variant, out);
                if program.adts[*adt].invariant.is_some() && self.defs.is_none() {
                    self.keeps(st, &v, *adt, None, span)?;
                }
                v
            }
            ExprKind::Unary(op, inner) => {
                let v = self.eval(inner, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                self.unary(st, *op, &v, &e.ty, span)?
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies), a, b) => {
                let a = self.eval(a, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                let a = self.int(&a, span)?;
                let on = if *op == BinOp::Or { not(&a) } else { a.clone() };
                let mut more = self.when(st, &on);
                let path = more.path.clone();
                let b = self.eval(b, &mut more, fr)?;
                let b = if more.dead { yes() } else { self.int(&b, span)? };
                let rest = self.when(st, &not(&on));
                let other = rest.path.clone();
                let ways = vec![(more, unit.clone(), path), (rest, unit, other)];
                (*st, _) = self.join(st, ways);
                let v = match op {
                    BinOp::And => and([a, b]),
                    BinOp::Or => or([a, b]),
                    _ => implies(&a, &b),
                };
                Val::T(self.named(v, "Bool"), Ty::Bool)
            }
            ExprKind::Binary(op, a, b) => {
                let (at, bt) = (&a.ty, &b.ty);
                let a = self.eval(a, st, fr)?;
                let b = self.eval(b, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                if op.is_comparison() {
                    let v = self.compare(st, *op, &a, &b, at, span)?;
                    Val::T(self.named(v, "Bool"), Ty::Bool)
                } else {
                    self.arith(st, *op, &a, &b, (at, bt), span)?
                }
            }
            ExprKind::Assign(op, place, value) => {
                let mut v = self.eval(value, st, fr)?;
                let p = self.place(place, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                if let Some(op) = op {
                    let old = self.read(st, &p, span)?;
                    v = self.arith(st, *op, &old, &v, (&place.ty, &value.ty), span)?;
                }
                self.write(st, &p, v, span)?;
                unit
            }
            ExprKind::Range { lo, hi, inclusive } => {
                let Ty::Range(of) = &e.ty else { unreachable!() };
                let mut end = |s: &mut Self, e: &'a Option<Box<Expr>>| -> Res<Option<Term>> {
                    let Some(e) = e else { return Ok(None) };
                    let v = s.eval(e, st, fr)?;
                    if st.dead { Ok(Some(num(0))) } else { s.int(&v, span).map(Some) }
                };
                let lo = end(self, lo)?;
                let mut hi = end(self, hi)?;
                if *inclusive {
                    hi = hi.map(|h| add(&h, &num(1)));
                }
                Val::Range(lo, hi, (**of).clone())
            }
            ExprKind::Cast(inner) => {
                let v = self.eval(inner, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                self.cast(st, &v, &inner.ty, &e.ty, span)?
            }
            ExprKind::Call(id, _, args) => {
                let args = self.all(args, st, fr)?;
                self.call(*id, args, st, span)?
            }
            ExprKind::FnValue(id, _) => Val::Fn(*id),
            ExprKind::CallValue(callee, args) => {
                let args = self.all(args, st, fr)?;
                let f = self.eval(callee, st, fr)?;
                self.call_value(f, args, &e.ty, st, span)?
            }
            ExprKind::CallDyn(slot, args) => {
                let mut args = self.all(args, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                let known = match &args[0] {
                    Val::Ref(p) => {
                        let p = p.clone();
                        match self.read(st, &p, span)? {
                            Val::Dyn(_, table) => {
                                let ty = p.ty.clone();
                                Some((Val::Ref(p.then(Step::Inner, ty)), table))
                            }
                            _ => None,
                        }
                    }
                    Val::Dyn(v, table) => Some(((**v).clone(), *table)),
                    _ => None,
                };
                match known {
                    Some((v, table)) => {
                        args[0] = v;
                        self.call(self.program.tables[table][*slot], args, st, span)?
                    }
                    None => self.forget(st, &args, &e.ty, span)?,
                }
            }
            ExprKind::Closure { id, captures, .. } => self.closure(*id, captures, st, fr, span)?,
            ExprKind::ToDyn(inner, table) => {
                let v = self.eval(inner, st, fr)?;
                match v {
                    Val::Ref(p) => {
                        // The place itself does not know that it is seen as something else.
                        let _ = p;
                        return stop(span, "a `&mut dyn` reference");
                    }
                    v => Val::Dyn(Box::new(v), *table),
                }
            }
            ExprKind::Builtin(b, args) => self.builtin(*b, args, &e.ty, st, fr, span)?,
            ExprKind::Local(_)
            | ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Slice(..)
            | ExprKind::Deref(_) => {
                let p = self.place(e, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                self.read(st, &p, span)?
            }
            ExprKind::Ref(changes, inner) => {
                let p = self.place(inner, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                if *changes { Val::Ref(p) } else { self.read(st, &p, span)? }
            }
            ExprKind::Unsize(inner) => match (self.eval(inner, st, fr)?, &e.ty) {
                // Whoever gets a slice cannot change its length.
                (Val::Ref(p), Ty::Ref(_, ty)) => Val::Ref(Place { ty: (**ty).clone(), ..p }),
                (v, _) => v,
            },
            ExprKind::Block(stmts, tail) => {
                for s in stmts {
                    self.stmt(s, st, fr)?;
                    if st.dead {
                        return Ok(self.dead());
                    }
                }
                match tail {
                    Some(e) => self.eval(e, st, fr)?,
                    None => unit,
                }
            }
            ExprKind::Let(pat, e) => {
                let p = self.place(e, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                let hit = self.matches(pat, &p, st, span)?;
                let hit = self.named(hit, "Bool");
                if &*hit != "false" {
                    let mut inside = self.when(st, &hit);
                    self.bind(pat, &p, &mut inside, fr)?;
                    st.slots = inside.slots;
                }
                Val::T(hit, Ty::Bool)
            }
            ExprKind::If(c, a, b) => {
                let c = self.eval(c, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                let c = self.int(&c, span)?;
                let mut on = self.when(st, &c);
                let mut off = self.when(st, &not(&c));
                let (p, q) = (on.path.clone(), off.path.clone());
                let mut x = self.eval(a, &mut on, fr)?;
                let y = match b {
                    Some(b) => self.eval(b, &mut off, fr)?,
                    None => {
                        x = unit.clone();
                        unit
                    }
                };
                let (next, v) = self.join(st, vec![(on, x, p), (off, y, q)]);
                *st = next;
                v
            }
            ExprKind::Match(subject, arms) => {
                let p = self.place(subject, st, fr)?;
                if st.dead {
                    return Ok(self.dead());
                }
                self.arms(arms, &p, st, fr, span)?
            }
            ExprKind::Loop(..) | ExprKind::While(..) | ExprKind::For { .. } => {
                self.run_loop(e, st, fr)?
            }
            ExprKind::LoopStart(_) => unit,
            ExprKind::LoopCheck(c) => {
                self.loop_check(c, st, fr)?;
                unit
            }
            ExprKind::Assert(c) => {
                self.assertion(c, st, fr, span)?;
                unit
            }
            ExprKind::Break(id, v) => {
                let v = match v {
                    Some(v) => self.eval(v, st, fr)?,
                    None => unit,
                };
                self.leave(Target::Break(*id), v, st, span)
            }
            ExprKind::Continue(id) => self.leave(Target::Continue(*id), unit, st, span),
            ExprKind::Return(v) => {
                let v = match v {
                    Some(v) => self.eval(v, st, fr)?,
                    None => unit,
                };
                self.leave(Target::Return, v, st, span)
            }
            ExprKind::Error => unreachable!("programs with errors are not proved"),
        })
    }

    pub fn leave(&mut self, target: Target, val: Val, st: &mut State, span: Span) -> Val {
        if !st.dead {
            self.exits.push(Exit { target, state: st.clone(), val, span });
            self.kill(st);
        }
        self.dead()
    }

    fn stmt(&mut self, s: &'a Stmt, st: &mut State, fr: &mut Frame) -> Res<()> {
        match s {
            Stmt::Expr(e) if e.kind.is_place() && !e.moves => {
                self.place(e, st, fr)?;
            }
            Stmt::Expr(e) => {
                self.eval(e, st, fr)?;
            }
            Stmt::Defer(..) | Stmt::RunDefers(_) => unreachable!("gone after checking"),
            Stmt::Declare { local, .. } => {
                let slot = self.slot(st, Val::Unknown("a variable without a value"));
                fr[*local] = Some(slot);
            }
            Stmt::Let { pat, init, els } => {
                let p = self.place(init, st, fr)?;
                if st.dead {
                    return Ok(());
                }
                if let Some(els) = els {
                    let hit = self.matches(pat, &p, st, init.span)?;
                    let hit = self.named(hit, "Bool");
                    let mut off = self.when(st, &not(&hit));
                    self.eval(els, &mut off, fr)?;
                    *st = self.when(st, &hit);
                    if st.dead {
                        return Ok(());
                    }
                }
                self.bind(pat, &p, st, fr)?;
            }
        }
        Ok(())
    }

    fn closure(
        &mut self,
        id: usize,
        captures: &[Capture],
        st: &mut State,
        fr: &Frame,
        span: Span,
    ) -> Res {
        let mut kept = Vec::new();
        for c in captures {
            let Some(slot) = fr[c.local] else {
                return stop(span, "a variable without a value");
            };
            let slot = match c.how {
                Bind::Ref(_) => slot,
                _ => {
                    let p = Place { slot, path: Vec::new(), ty: c.ty.clone() };
                    let v = self.read(st, &p, c.span)?;
                    self.slot(st, v)
                }
            };
            kept.push(Kept { local: c.local, slot, changes: c.how != Bind::Ref(false) });
        }
        Ok(Val::Closure(id, Rc::new(kept)))
    }

    // Patterns

    fn arms(
        &mut self,
        arms: &'a [Arm],
        p: &Place,
        st: &mut State,
        fr: &mut Frame,
        span: Span,
    ) -> Res {
        let mut ways = Vec::new();
        let mut rest = st.clone();
        for a in arms {
            if rest.dead {
                break;
            }
            let hit = self.matches(&a.pat, p, &mut rest, span)?;
            let hit = self.named(hit, "Bool");
            if &*hit == "false" {
                continue;
            }
            let mut inside = self.when(&rest, &hit);
            let missed = self.when(&rest, &not(&hit));
            let start = inside.path.clone();
            self.bind(&a.pat, p, &mut inside, fr)?;
            let Some(g) = &a.guard else {
                let v = self.eval(&a.body, &mut inside, fr)?;
                ways.push((inside, v, start));
                rest = missed;
                continue;
            };
            let agrees = self.eval(g, &mut inside, fr)?;
            if inside.dead {
                ways.push((inside, self.dead(), start));
                rest = missed;
                continue;
            }
            let agrees = self.int(&agrees, span)?;
            let mut on = self.when(&inside, &agrees);
            let off = self.when(&inside, &not(&agrees));
            let start = on.path.clone();
            let v = self.eval(&a.body, &mut on, fr)?;
            ways.push((on, v, start));
            // What the guard changed counts for the arms after it.
            let unit = Val::Tuple(Vec::new());
            rest = self.merge(vec![(off, unit.clone()), (missed, unit)]).0;
        }
        // The arms cover everything, which was checked before.
        let (next, v) = self.join(st, ways);
        *st = next;
        Ok(v)
    }

    pub fn matches(&mut self, pat: &'a Pat, p: &Place, st: &mut State, span: Span) -> Res<Term> {
        Ok(match &pat.kind {
            PatKind::Wild | PatKind::Bind(_, _, None) => yes(),
            PatKind::Bind(_, _, Some(sub)) => self.matches(sub, p, st, span)?,
            PatKind::Lit(l) => {
                let l = self.lit(l, &pat.ty, span)?;
                let v = self.read(st, p, span)?;
                self.compare(st, BinOp::Eq, &v, &l, &pat.ty, span)?
            }
            PatKind::Range(a, b, inclusive) => {
                let (a, b) = (self.lit(a, &pat.ty, span)?, self.lit(b, &pat.ty, span)?);
                let last = if *inclusive { BinOp::Le } else { BinOp::Lt };
                let v = self.read(st, p, span)?;
                let from = self.compare(st, BinOp::Ge, &v, &a, &pat.ty, span)?;
                and([from, self.compare(st, last, &v, &b, &pat.ty, span)?])
            }
            PatKind::Deref(sub) => {
                let v = self.read(st, p, span)?;
                let p = self.behind(st, v, &sub.ty);
                self.matches(sub, &p, st, span)?
            }
            PatKind::Tuple(ps) => {
                let mut all = Vec::new();
                for (i, sub) in ps.iter().enumerate() {
                    let p = p.then(Step::Field(pat.ty.clone(), 0, i), sub.ty.clone());
                    all.push(self.matches(sub, &p, st, span)?);
                }
                and(all)
            }
            PatKind::Variant(_, variant, ps) => {
                let v = self.read(st, p, span)?;
                let is = self.is_variant(&v, &pat.ty, *variant, span)?;
                if &*is == "false" {
                    return Ok(is);
                }
                // The fields only mean something if it is this variant.
                let mut inside = self.when(st, &is);
                let mut all = vec![is];
                for (i, sub) in ps.iter().enumerate() {
                    let p = p.then(Step::Field(pat.ty.clone(), *variant, i), sub.ty.clone());
                    all.push(self.matches(sub, &p, &mut inside, span)?);
                }
                st.slots = inside.slots;
                and(all)
            }
            PatKind::Slice(front, back) => {
                let len = self.len(st, p, span)?;
                let after = back.as_ref().map_or(0, |(_, b)| b.len());
                let least = num((front.len() + after) as i128);
                let long = match back {
                    Some(_) => less(&least, &len, true),
                    None => eq(&len, &least),
                };
                let mut all = vec![long];
                for (at, sub) in self.slice_parts(front, back, &len) {
                    all.push(self.matches(sub, &self.at(p, &at), st, span)?);
                }
                and(all)
            }
            PatKind::Or(ps) => {
                let mut any = Vec::new();
                for sub in ps {
                    any.push(self.matches(sub, p, st, span)?);
                }
                or(any)
            }
        })
    }

    pub fn is_variant(&mut self, v: &Val, ty: &Ty, variant: usize, span: Span) -> Res<Term> {
        if let Val::Adt(_, w, _) = v {
            return Ok(if *w == variant { yes() } else { no() });
        }
        if let Val::Either(_, all) = v {
            return Ok(all.iter().find(|a| a.1 == variant).map_or(no(), |a| a.0.clone()));
        }
        if let Ty::Adt(id, _) = ty
            && self.program.adts[*id].variants.len() == 1
        {
            return Ok(yes());
        }
        let x = self.term(v, span)?;
        let sort = self.sort(ty, span)?;
        if sort.starts_with("Other") {
            return stop(span, "a type with lists of itself inside");
        }
        Ok(t(format!("((_ is mk{sort}_{variant}) {x})")))
    }

    /// The patterns for single items, each with the item's position.
    fn slice_parts(
        &self,
        front: &'a [Pat],
        back: &'a Option<(Option<Box<Pat>>, Vec<Pat>)>,
        len: &Term,
    ) -> Vec<(Term, &'a Pat)> {
        let b: &'a [Pat] = back.as_ref().map_or(&[], |(_, b)| b);
        let front = front.iter().enumerate().map(|(i, p)| (num(i as i128), p));
        let back = b
            .iter()
            .enumerate()
            .map(|(i, p)| (crate::smt::sub(len, &num((b.len() - i) as i128)), p));
        front.chain(back).collect()
    }

    /// Binds the names of a pattern that matches.
    pub fn bind(&mut self, pat: &'a Pat, p: &Place, st: &mut State, fr: &mut Frame) -> Res<()> {
        match &pat.kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range(..) => {}
            PatKind::Bind(id, how, sub) => {
                if let Some(sub) = sub {
                    self.bind(sub, p, st, fr)?;
                }
                let v = match how {
                    Bind::Ref(true) => Val::Ref(p.clone()),
                    _ => self.read(st, p, pat.span)?,
                };
                fr[*id] = Some(self.slot(st, v));
            }
            PatKind::Deref(sub) => {
                let v = self.read(st, p, pat.span)?;
                let p = self.behind(st, v, &sub.ty);
                self.bind(sub, &p, st, fr)?;
            }
            PatKind::Tuple(ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    let p = p.then(Step::Field(pat.ty.clone(), 0, i), sub.ty.clone());
                    self.bind(sub, &p, st, fr)?;
                }
            }
            PatKind::Variant(_, variant, ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    let p = p.then(Step::Field(pat.ty.clone(), *variant, i), sub.ty.clone());
                    self.bind(sub, &p, st, fr)?;
                }
            }
            PatKind::Slice(front, back) => {
                let len = self.len(st, p, pat.span)?;
                for (at, sub) in self.slice_parts(front, back, &len) {
                    let p = self.at(p, &at);
                    self.bind(sub, &p, st, fr)?;
                }
                if let Some((Some(middle), b)) = back {
                    let n = crate::smt::sub(&len, &num((front.len() + b.len()) as i128));
                    let from = num(front.len() as i128);
                    let (whole, from) = match p.path.last() {
                        Some(Step::Part(lo, _)) => {
                            let from = add(lo, &from);
                            let mut whole = p.clone();
                            whole.path.pop();
                            (whole, from)
                        }
                        _ => (p.clone(), from),
                    };
                    let part = whole.then(Step::Part(from, n), middle.ty.clone());
                    self.bind(middle, &part, st, fr)?;
                }
            }
            PatKind::Or(ps) => {
                // Each alternative binds the same names, and the first that matches counts.
                let mut ways: Vec<(Term, Frame)> = Vec::new();
                for sub in ps {
                    let hit = self.matches(sub, p, st, pat.span)?;
                    if &*hit == "false" {
                        continue;
                    }
                    let mut inner = fr.clone();
                    self.bind(sub, p, st, &mut inner)?;
                    ways.push((hit, inner));
                }
                let Some((_, first)) = ways.first() else { return Ok(()) };
                let changed: Vec<LocalId> = (0..fr.len()).filter(|i| first[*i] != fr[*i]).collect();
                for local in changed {
                    let of: Vec<(Term, Val)> = ways
                        .iter()
                        .filter_map(|(hit, f)| {
                            let v = st.slots[f[local]?].as_ref()?;
                            Some((hit.clone(), (**v).clone()))
                        })
                        .collect();
                    let v = self.choose(&of);
                    fr[local] = Some(self.slot(st, v));
                }
            }
        }
        Ok(())
    }

    fn assertion(&mut self, c: &'a Clause, st: &mut State, fr: &mut Frame, span: Span) -> Res<()> {
        let v = self.eval(&c.expr, st, fr)?;
        if st.dead {
            return Ok(());
        }
        let v = self.int(&v, span)?;
        let message = match &c.refined {
            Some((alias, _)) => format!("this value may not be a `{alias}`"),
            None => format!("this assertion may fail: `{}`", c.text),
        };
        let problem = Problem::new(span, message);
        self.check_clause(st, &v, problem, c, fr)
    }

    /// Asks for something that belongs to a clause, and shows its values if it fails.
    pub fn check_clause(
        &mut self,
        st: &State,
        goal: &Term,
        problem: Problem,
        c: &'a Clause,
        fr: &Frame,
    ) -> Res<()> {
        let whole = implies(&st.path, goal);
        if self.defs.is_some() || self.mute > 0 || st.dead || &*whole == "true" {
            self.check(st, goal, problem);
            return Ok(());
        }
        let mut shown = Vec::new();
        for (text, e) in &c.shown {
            let (mut st, mut fr) = (st.clone(), fr.clone());
            self.defs = Some(Vec::new());
            let v = self.eval(e, &mut st, &mut fr);
            self.defs = None;
            if let (Ok(Val::T(x, _)), Ty::Int(_) | Ty::Bool) = (v, bare(&e.ty)) {
                shown.push((text.clone(), x));
            }
        }
        self.ask(&whole, problem, &shown);
        self.say(&whole);
        Ok(())
    }

    /// The function of the program that does something for a type, such as comparing its values.
    pub fn glue(&self, ty: &Ty, cap: Cap) -> Option<FnId> {
        match ty {
            Ty::Adt(id, _) => self.program.adts[*id].glue[cap as usize],
            _ => None,
        }
    }

    pub fn too_deep(&self) -> bool {
        self.stack.len() >= DEEPEST
    }

    /// Text that is written in the program. The same text always gives the same value.
    pub fn literal(&mut self, text: &str, span: Span) -> Res {
        let sort = self.sort(&Ty::String, span)?;
        if let Some((_, x)) = self.texts.iter().find(|t| t.0 == text) {
            return Ok(Val::T(x.clone(), Ty::String));
        }
        self.next += 1;
        let name: Term = t(format!("s{}", self.next));
        self.declare(&name);
        self.send(&format!("(declare-const {name} {sort})"));
        self.send(&format!("(assert (= (size {name}) {}))", text.len()));
        if text.is_empty() {
            self.send(&format!(
                "(assert (forall ((a Text)) (! (=> (= (size a) 0) (= a {name})) :pattern ((size a)))))"
            ));
            self.send(&format!(
                "(assert (forall ((a Text)) (! (and (= (cat a {name}) a) (= (cat {name} a) a)) \
                 :pattern ((cat a {name})) :pattern ((cat {name} a)))))"
            ));
        }
        for (other, x) in &self.texts {
            if other.len() == text.len() {
                self.solver.send(&format!("(assert (not (= {name} {x})))"));
            }
        }
        self.texts.push((text.to_string(), name.clone()));
        Ok(Val::T(name, Ty::String))
    }

    pub fn join_texts(&mut self, a: &Val, b: &Val, span: Span) -> Res {
        let empty = self.literal("", span)?;
        if *a == empty {
            return Ok(b.clone());
        }
        if *b == empty {
            return Ok(a.clone());
        }
        let (a, b) = (self.term(a, span)?, self.term(b, span)?);
        let joined = self.named(t(format!("(cat {a} {b})")), "Text");
        Ok(Val::T(joined, Ty::String))
    }

    /// What `"{x}"` gives.
    fn shown(&mut self, st: &mut State, v: &Val, ty: &Ty, debug: bool, span: Span) -> Res {
        let of = bare(ty).clone();
        if matches!(of, Ty::Str | Ty::String) && !debug {
            return Ok(v.clone());
        }
        if let Some(f) = self.glue(&of, if debug { Cap::Debug } else { Cap::Display }) {
            let v = match v {
                Val::Ref(p) => self.read(st, &p.clone(), span)?,
                v => v.clone(),
            };
            return self.call(f, vec![v], st, span);
        }
        let sort = self.sort(&Ty::String, span)?;
        Ok(Val::T(self.unknown(&sort), Ty::String))
    }
}

/// The items and the length of a list that is written as such.
fn made(list: &str, sort: &str) -> Option<(Term, Term)> {
    let inner = list.strip_prefix("(mk")?.strip_prefix(sort)?.strip_prefix(' ')?;
    let inner = inner.strip_suffix(')')?;
    let mut depth = 0;
    let at = inner.char_indices().find(|(_, c)| {
        depth += (*c == '(') as i32 - (*c == ')') as i32;
        depth == 0 && *c == ' '
    })?;
    Some((t(&inner[..at.0]), t(&inner[at.0 + 1..])))
}
