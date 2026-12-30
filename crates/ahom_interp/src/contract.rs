//! Checks contracts while a program runs.
//!
//! Nothing is checked during the check of a contract: a function that is used in its own contract
//! would never come to an end.

use crate::value::{Place, Proj, Value};
use crate::{Flow, Frame, Panic, Res, Vm, ops, panic};
use ahom_check::tir::{Clause, Contract, Expr, FnId, LocalId, LoopCheck, Shape};
use ahom_check::ty::{AdtId, IntTy};
use ahom_syntax::Span;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::rc::Rc;

/// The longest text that a message shows for one value.
const LONGEST: usize = 80;

#[derive(Default)]
pub struct Watch {
    /// Above zero while a contract is checked.
    pub quiet: usize,
    /// The struct with invariants whose function is running.
    pub own: Option<AdtId>,
    /// What `decreases` gave for each call that has not returned yet.
    measures: Vec<(FnId, Vec<(i128, IntTy)>)>,
    /// The items that made a `forall` false, the innermost first.
    witnesses: Vec<String>,
}

fn fail<T>(message: String, span: Span, note: &str, at: Span) -> Res<T> {
    Err(Flow::Panic(Panic { message, span, note: Some((note.to_string(), at)) }))
}

/// A contract during a call.
struct Held<'p> {
    contract: &'p Contract,
    frame: Frame,
    /// What each `&mut` parameter pointed to at the start: its name, its place and a copy.
    before: Vec<(&'p str, Place, Place)>,
    allowed: Vec<Place>,
}

impl<'p> Vm<'p, '_> {
    pub fn call_watched(
        &mut self,
        id: FnId,
        args: Vec<Value>,
        caller: Option<AdtId>,
        span: Span,
    ) -> Res {
        let program = self.program;
        let f = &program.fns[id];
        let mut held = Vec::new();
        let mut measured = 0;
        for c in &f.contracts {
            let mut frame: Frame = vec![None; c.locals];
            for (p, v) in c.params.iter().zip(&args) {
                self.bind(p, &Place::new(v.clone()), &mut frame, true)?;
            }
            for r in &c.requires {
                if !self.holds(r, &mut frame)? {
                    let shown = self.shown(r, &mut frame);
                    let message = format!("`{}` requires `{}`{shown}", f.name, r.text);
                    return fail(message, span, "required here", r.expr.span);
                }
            }
            if let Some(d) = &c.decreases {
                let now = self.measure(d, &mut frame)?;
                let last = self.watch.measures.iter().rfind(|m| m.0 == id);
                if let Some((_, last)) = last
                    && !less(&now, last)
                {
                    let message = format!(
                        "`{}` calls itself, but `{}` does not decrease: it was {} and is {}",
                        f.name,
                        d.text,
                        list(last),
                        list(&now)
                    );
                    return fail(message, span, "declared here", d.expr.span);
                }
                self.watch.measures.push((id, now));
                measured += 1;
            }
            self.fill_olds(&c.olds, &mut frame)?;
            let (mut before, mut allowed) = (Vec::new(), Vec::new());
            if let Some(m) = &c.modifies {
                for (i, name) in &m.params {
                    if let Value::Ref(p) = &args[*i] {
                        let p = Place { view: None, ..p.clone() };
                        let copy = p.with(|v| v.clone()).unwrap_or(Value::Moved);
                        before.push((name.as_str(), p, Place::new(snapshot(&copy))));
                    }
                }
                self.watch.quiet += 1;
                for e in &m.places {
                    let mut p = self.place(e, &mut frame)?;
                    // `self` stands for everything behind it.
                    if let Some(Some(target)) = p.with(|v| match v {
                        Value::Ref(p) => Some(p.clone()),
                        _ => None,
                    }) {
                        p = target;
                    }
                    allowed.push(p);
                }
                self.watch.quiet -= 1;
            }
            held.push(Held { contract: c, frame, before, allowed });
        }
        // Calls between functions of the same type may see an invariant that does not hold yet.
        let kept: Vec<Value> = match f.own {
            Some(own) if caller != Some(own) => f.keeps.iter().map(|i| args[*i].clone()).collect(),
            _ => Vec::new(),
        };

        let result = self.call_plain(f, args)?;

        for _ in 0..measured {
            self.watch.measures.pop();
        }
        if f.own.is_some() && caller != f.own {
            for v in &kept {
                if let Value::Ref(p) = v {
                    self.keeps(p, &f.name, span)?;
                }
            }
            self.keeps_all(&result, f.own.unwrap(), &f.name, span)?;
        }
        let result = Rc::new(RefCell::new(result));
        for h in &mut held {
            if let Some(id) = h.contract.result {
                h.frame[id] = Some(result.clone());
            }
            for e in &h.contract.ensures {
                if !self.holds(e, &mut h.frame)? {
                    let shown = self.shown(e, &mut h.frame);
                    let message = format!("`{}` did not ensure `{}`{shown}", f.name, e.text);
                    return fail(message, e.expr.span, "called here", span);
                }
            }
            for (name, now, before) in &h.before {
                for a in &h.allowed {
                    let inside = Rc::ptr_eq(&a.root, &now.root) && starts(&a.path, &now.path);
                    if inside && let Some(v) = a.with(|v| v.clone()) {
                        let path = a.path[now.path.len()..].to_vec();
                        Place { path, ..before.clone() }.set(snapshot(&v));
                    }
                }
                let (a, b) = (before.with(|v| v.clone()), now.with(|v| snapshot(v)));
                let (Some(a), Some(b)) = (a, b) else { continue };
                if let Some(path) = self.difference(&a, &b) {
                    let message = format!(
                        "`{}` changed `{name}{path}`, which its `modifies` does not list",
                        f.name
                    );
                    let at = h.contract.modifies.as_ref().unwrap().span;
                    return fail(message, at, "called here", span);
                }
            }
        }
        Ok(result.replace(Value::Moved))
    }

    fn holds(&mut self, c: &Clause, f: &mut Frame) -> Res<bool> {
        self.watch.witnesses.clear();
        self.watch.quiet += 1;
        let v = self.eval(&c.expr, f)?;
        self.watch.quiet -= 1;
        Ok(v.bool())
    }

    /// Whether the function's contracts let it be called like this.
    pub fn admits(&mut self, id: FnId, args: &[Value]) -> bool {
        let program = self.program;
        program.fns[id].contracts.iter().all(|c| {
            let mut frame: Frame = vec![None; c.locals];
            let mut bound = c.params.iter().zip(args);
            bound.all(|(p, v)| self.bind(p, &Place::new(v.clone()), &mut frame, true).is_ok())
                && c.requires.iter().all(|r| matches!(self.holds(r, &mut frame), Ok(true)))
        })
    }

    /// Whether every struct in a value keeps its invariants.
    pub fn sound(&mut self, v: &Value) -> bool {
        match v {
            Value::Adt(_, _, vs) => {
                vs.iter().all(|v| self.sound(v))
                    && self.keeps(&Place::new(v.clone()), "", Span::default()).is_ok()
            }
            Value::Tuple(vs) | Value::Array(vs) | Value::Vec(vs) => {
                vs.iter().all(|v| self.sound(v))
            }
            Value::Box(v) => self.sound(v),
            Value::Ref(p) => p.with(|v| v.clone()).is_some_and(|v| self.sound(&v)),
            _ => true,
        }
    }

    pub fn example(&mut self, c: &Clause, name: &str, f: &mut Frame) -> Res<()> {
        self.watch.witnesses.clear();
        if self.eval(&c.expr, f)?.bool() {
            return Ok(());
        }
        panic(format!("this example of `{name}` is false: `{}`", c.text), c.expr.span)
    }

    pub fn fill_olds(&mut self, olds: &[(LocalId, Expr)], f: &mut Frame) -> Res<()> {
        self.watch.quiet += 1;
        for (id, e) in olds {
            let p = self.place(e, f)?;
            let v = self.read(&p, false, e.span)?;
            f[*id] = Some(Rc::new(RefCell::new(snapshot(&v))));
        }
        self.watch.quiet -= 1;
        Ok(())
    }

    fn measure(&mut self, c: &Clause, f: &mut Frame) -> Res<Vec<(i128, IntTy)>> {
        self.watch.quiet += 1;
        let v = self.eval(&c.expr, f)?;
        self.watch.quiet -= 1;
        let parts = if let Value::Tuple(vs) = v { vs } else { vec![v] };
        let mut out = Vec::new();
        for v in parts {
            let Value::Int(v, t) = v else { unreachable!("checked to be integers") };
            if t.signed() && v < 0 {
                let message = format!("`decreases {}` went below zero, to {v}", c.text);
                return panic(message, c.expr.span);
            }
            out.push((v, t));
        }
        Ok(out)
    }

    pub fn loop_check(&mut self, c: &LoopCheck, f: &mut Frame) -> Res<()> {
        for i in &c.invariants {
            if !self.holds(i, f)? {
                let shown = self.shown(i, f);
                return panic(format!("the loop broke `invariant {}`{shown}", i.text), i.expr.span);
            }
        }
        if let Some(d) = &c.decreases {
            let now = self.measure(d, f)?;
            if let Some(last) = &f[c.last]
                && let Value::Tuple(last) = &*last.borrow()
            {
                let last: Vec<_> = last
                    .iter()
                    .map(|v| if let Value::Int(v, t) = v { (*v, *t) } else { unreachable!() })
                    .collect();
                if !less(&now, &last) {
                    let (text, last, now) = (&d.text, list(&last), list(&now));
                    let message =
                        format!("the loop did not decrease `{text}`: it was {last} and is {now}");
                    return panic(message, d.expr.span);
                }
            }
            let now = now.into_iter().map(|(v, t)| Value::Int(v, t)).collect();
            f[c.last] = Some(Rc::new(RefCell::new(Value::Tuple(now))));
        }
        Ok(())
    }

    /// Checks the invariants of a value that a struct literal made.
    pub fn created(&mut self, v: Value, adt: AdtId, span: Span) -> Res {
        if self.program.adts[adt].invariant.is_none() || self.watch.quiet > 0 {
            return Ok(v);
        }
        let p = Place::new(v);
        self.keeps(&p, "", span)?;
        Ok(p.root.replace(Value::Moved))
    }

    /// `by` is the function that changed the value, or empty for a new one.
    fn keeps(&mut self, p: &Place, by: &str, span: Span) -> Res<()> {
        let adt = p.with(|v| if let Value::Adt(id, ..) = v { Some(*id) } else { None });
        let program = self.program;
        let Some(Some(adt)) = adt else { return Ok(()) };
        let Some(c) = &program.adts[adt as usize].invariant else { return Ok(()) };
        let mut frame: Frame = vec![None; c.locals];
        self.bind(&c.params[0], &Place::new(Value::Ref(p.clone())), &mut frame, true)?;
        for i in &c.requires {
            if !self.holds(i, &mut frame)? {
                let shown = self.shown(i, &mut frame);
                let message = if by.is_empty() {
                    format!("this `{}` breaks `invariant {}`{shown}", c.name, i.text)
                } else {
                    format!("`{by}` left a `{}` that breaks `invariant {}`{shown}", c.name, i.text)
                };
                return fail(message, span, "declared here", i.expr.span);
            }
        }
        Ok(())
    }

    /// Checks every value of the struct `own` inside of `v`.
    fn keeps_all(&mut self, v: &Value, own: AdtId, by: &str, span: Span) -> Res<()> {
        match v {
            Value::Adt(id, _, vs) => {
                if *id as usize == own {
                    self.keeps(&Place::new(v.clone()), by, span)?;
                }
                vs.iter().try_for_each(|v| self.keeps_all(v, own, by, span))
            }
            Value::Tuple(vs) | Value::Array(vs) | Value::Vec(vs) => {
                vs.iter().try_for_each(|v| self.keeps_all(v, own, by, span))
            }
            Value::Box(v) => self.keeps_all(v, own, by, span),
            _ => Ok(()),
        }
    }

    pub fn quantify(&mut self, all: bool, items: Value, f: Value, span: Span) -> Res<bool> {
        let start = self.watch.witnesses.len();
        let mut found = false;
        self.walk(items, span, &mut |s, v| {
            let holds = s.call_value(f.clone(), vec![v.clone()], span)?.bool();
            found = holds != all;
            if found && all {
                let text = s.brief(&v);
                s.watch.witnesses.push(text);
            } else {
                s.watch.witnesses.truncate(start);
            }
            Ok(found)
        })?;
        Ok(found != all)
    }

    /// The values that a false condition talks about.
    pub fn shown(&mut self, c: &Clause, f: &mut Frame) -> String {
        let mut out = Vec::new();
        self.watch.quiet += 1;
        for (text, e) in &c.shown {
            let Ok(p) = self.place(e, f) else { continue };
            let Some(v) = p.with(|v| v.clone()) else { continue };
            // A part of a list is behind its reference already.
            let v = if p.view.is_some() { Value::Ref(p) } else { v };
            if !matches!(v, Value::Moved) {
                out.push(format!("{text} = {}", self.brief(&v)));
            }
        }
        self.watch.quiet -= 1;
        let mut witnesses = std::mem::take(&mut self.watch.witnesses);
        if !witnesses.is_empty() {
            witnesses.reverse();
            out.push(format!("false for {}", witnesses.join(", then ")));
        }
        if out.is_empty() { String::new() } else { format!("; {}", out.join(", ")) }
    }

    /// A short text for any value, which never runs code of the program.
    pub fn brief(&self, v: &Value) -> String {
        let mut out = String::new();
        self.sketch(v, &mut out);
        if out.chars().count() > LONGEST {
            out = out.chars().take(LONGEST - 2).chain("..".chars()).collect();
        }
        out
    }

    fn sketch(&self, v: &Value, out: &mut String) {
        // The rest would be cut off.
        if out.len() > 4 * LONGEST {
            return;
        }
        let list = |out: &mut String, open: &str, vs: &[Value], close: &str| {
            out.push_str(open);
            for (i, v) in vs.iter().enumerate().take(LONGEST) {
                out.push_str(if i > 0 { ", " } else { "" });
                self.sketch(v, out);
            }
            out.push_str(close);
        };
        match v {
            Value::Int(v, IntTy::U128) => out.push_str(&(*v as u128).to_string()),
            Value::Int(v, _) => out.push_str(&v.to_string()),
            Value::Float(v) => out.push_str(&format!("{v:?}")),
            Value::Bool(v) => out.push_str(&v.to_string()),
            Value::Char(v) => out.push_str(&format!("{v:?}")),
            Value::Str(_) | Value::String(_) => out.push_str(&format!("{:?}", v.str())),
            Value::Tuple(vs) => list(out, "(", vs, if vs.len() == 1 { ",)" } else { ")" }),
            Value::Array(vs) | Value::Vec(vs) => list(out, "[", vs, "]"),
            Value::Iter(vs) => list(out, "[", &Vec::from(vs.clone()), "]"),
            Value::Adt(adt, variant, vs) => {
                let v = &self.program.adts[*adt as usize].variants[*variant as usize];
                out.push_str(&v.name);
                match v.shape {
                    Shape::Unit => {}
                    Shape::Tuple => list(out, "(", vs, ")"),
                    Shape::Named => {
                        out.push_str(" { ");
                        for (i, ((name, _), v)) in v.fields.iter().zip(vs).enumerate() {
                            out.push_str(if i > 0 { ", " } else { "" });
                            out.push_str(name);
                            out.push_str(": ");
                            self.sketch(v, out);
                        }
                        out.push_str(" }");
                    }
                }
            }
            Value::Box(v) | Value::Dyn(v, _) => self.sketch(v, out),
            Value::Ref(_) => match self.look(v, Span::default()) {
                Ok(v) => self.sketch(&v, out),
                Err(_) => out.push('?'),
            },
            Value::Range(r) => {
                if let Some((v, t)) = r.0 {
                    self.sketch(&Value::Int(v, t), out);
                }
                out.push_str(if r.2 { "..=" } else { ".." });
                if let Some((v, t)) = r.1 {
                    self.sketch(&Value::Int(v, t), out);
                }
            }
            Value::Fn(_) | Value::Closure(..) => out.push_str("a function"),
            Value::Moved => out.push_str("a moved value"),
        }
    }

    /// Where two values differ, as text to put after the name of the first.
    fn difference(&self, a: &Value, b: &Value) -> Option<String> {
        let lists = |xs: &[Value], ys: &[Value], name: &dyn std::ops::Fn(usize) -> String| {
            if xs.len() != ys.len() {
                return Some(String::new());
            }
            xs.iter().zip(ys).enumerate().find_map(|(i, (x, y))| {
                self.difference(x, y).map(|rest| format!("{}{rest}", name(i)))
            })
        };
        let differ = |same: bool| if same { None } else { Some(String::new()) };
        match (a, b) {
            (Value::Int(x, _), Value::Int(y, _)) => differ(x == y),
            (Value::Float(x), Value::Float(y)) => differ(x.to_bits() == y.to_bits()),
            (Value::Bool(x), Value::Bool(y)) => differ(x == y),
            (Value::Char(x), Value::Char(y)) => differ(x == y),
            (Value::Str(_) | Value::String(_), Value::Str(_) | Value::String(_)) => {
                differ(a.str() == b.str())
            }
            (Value::Tuple(xs), Value::Tuple(ys)) => lists(xs, ys, &|i| format!(".{i}")),
            (Value::Array(xs), Value::Array(ys)) | (Value::Vec(xs), Value::Vec(ys)) => {
                lists(xs, ys, &|i| format!("[{i}]"))
            }
            (Value::Iter(xs), Value::Iter(ys)) => {
                let (xs, ys) = (Vec::from(xs.clone()), Vec::from(ys.clone()));
                lists(&xs, &ys, &|i| format!("[{i}]"))
            }
            (Value::Adt(id, v, xs), Value::Adt(_, w, ys)) => {
                if v != w {
                    return Some(String::new());
                }
                let fields = &self.program.adts[*id as usize].variants[*v as usize].fields;
                lists(xs, ys, &|i| format!(".{}", fields[i].0))
            }
            (Value::Box(x), Value::Box(y)) => self.difference(x, y),
            (Value::Dyn(x, t), Value::Dyn(y, u)) => {
                if t == u {
                    self.difference(x, y)
                } else {
                    Some(String::new())
                }
            }
            (Value::Ref(_), Value::Ref(_)) => {
                match (self.look(a, Span::default()), self.look(b, Span::default())) {
                    (Ok(x), Ok(y)) => self.difference(&x, &y),
                    _ => None,
                }
            }
            (Value::Range(x), Value::Range(y)) => differ(x == y),
            (Value::Fn(x), Value::Fn(y)) => differ(x == y),
            (Value::Closure(x, a), Value::Closure(y, b)) => differ(x == y && Rc::ptr_eq(a, b)),
            (Value::Moved, Value::Moved) => None,
            _ => Some(String::new()),
        }
    }
}

/// A copy that later changes cannot reach, with a copy of everything behind references too.
pub fn snapshot(v: &Value) -> Value {
    let all = |vs: &[Value]| vs.iter().map(snapshot).collect();
    match v {
        Value::Tuple(vs) => Value::Tuple(all(vs)),
        Value::Array(vs) => Value::Array(all(vs)),
        Value::Vec(vs) => Value::Vec(all(vs)),
        Value::Iter(vs) => Value::Iter(vs.iter().map(snapshot).collect()),
        Value::Adt(id, variant, vs) => Value::Adt(*id, *variant, all(vs)),
        Value::Box(v) => Value::Box(Box::new(snapshot(v))),
        Value::Dyn(v, t) => Value::Dyn(Box::new(snapshot(v)), *t),
        Value::Ref(p) => {
            let copy = p.with(|v| v.clone()).unwrap_or(Value::Moved);
            Value::Ref(Place { view: p.view, ..Place::new(snapshot(&copy)) })
        }
        v => v.clone(),
    }
}

fn starts(path: &[Proj], with: &[Proj]) -> bool {
    path.len() >= with.len() && path.iter().zip(with).all(|(a, b)| a == b)
}

/// The first part that differs decides, as it does when words are sorted.
fn less(a: &[(i128, IntTy)], b: &[(i128, IntTy)]) -> bool {
    let parts = a.iter().zip(b).map(|((x, t), (y, _))| ops::order(*x, *y, *t));
    parts.into_iter().find(|o| o.is_ne()) == Some(Ordering::Less)
}

fn list(m: &[(i128, IntTy)]) -> String {
    let one = |(v, t): &(i128, IntTy)| match t {
        IntTy::U128 => (*v as u128).to_string(),
        _ => v.to_string(),
    };
    match m {
        [one_part] => one(one_part),
        parts => format!("({})", parts.iter().map(one).collect::<Vec<_>>().join(", ")),
    }
}
