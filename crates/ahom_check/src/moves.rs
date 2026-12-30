//! Finds values that are used after they were moved away, or before they were set. What is gone
//! is carried along the edges between blocks until nothing changes, and a last pass reports.

use crate::flow::{Act, Flow, Kind, UNNAMED};
use crate::tir::LocalId;
use ahom_syntax::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet};

/// A variable, and the way to a part of it that can be moved on its own.
type Path = (LocalId, Vec<usize>);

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

impl Flow<'_, '_> {
    /// `set` holds the variables from outside that may have their only value already.
    pub fn check_moves(&mut self, set: BTreeSet<LocalId>) {
        let mut states: Vec<Option<State>> = self.blocks.iter().map(|_| None).collect();
        states[0] = Some(State { gone: BTreeMap::new(), set });
        let mut todo = vec![0];
        while let Some(at) = todo.pop() {
            let mut s = states[at].clone().expect("it was reached");
            for act in &self.blocks[at].acts {
                self.apply(&mut s, act, None);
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
        let mut out = Vec::new();
        for (b, s) in self.blocks.iter().zip(states) {
            let Some(mut s) = s else { continue };
            for act in &b.acts {
                self.apply(&mut s, act, Some(&mut out));
            }
        }
        self.diags.append(&mut out);
    }

    fn apply(&self, s: &mut State, act: &Act, out: Option<&mut Vec<Diagnostic>>) {
        let p = (act.root, act.path[..act.exact].to_vec());
        let exact = act.exact == act.path.len();
        match act.kind {
            Kind::Copy | Kind::Borrow(_) => self.missing(s, &p, true, act.span, out),
            Kind::Move(clones) => {
                self.missing(s, &p, true, act.span, out);
                s.gone.insert(p, Gone::Moved(act.span, clones));
            }
            Kind::Spent => drop(s.gone.insert(p, Gone::Moved(act.span, false))),
            Kind::Look => self.missing(s, &p, false, act.span, out),
            // This changes something that a reference or list in the part leads to.
            Kind::Write if !exact => self.missing(s, &p, true, act.span, out),
            Kind::Write if p.1.is_empty() => {
                s.gone.retain(|q, _| q.0 != p.0);
                if self.fixed.contains(&p.0) && !s.set.insert(p.0) {
                    let message = "this variable already has its value";
                    let d = Diagnostic::error("E0401", act.span, message)
                        .help("declare it with `let mut` to change it");
                    report(out, d);
                }
            }
            Kind::Write => {
                // A part of something that is gone cannot be put back alone.
                let whole = (p.0, p.1[..p.1.len() - 1].to_vec());
                self.missing(s, &whole, false, act.span, out);
                s.gone.retain(|q, _| !(q.0 == p.0 && q.1.starts_with(&p.1)));
            }
            Kind::Declare => {
                s.gone.retain(|q, _| q.0 != p.0);
                s.set.remove(&p.0);
                s.gone.insert(p, Gone::Unset(act.span));
            }
            Kind::End => s.gone.retain(|q, _| q.0 != p.0),
            Kind::Hold | Kind::Drop | Kind::Peek => {}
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
            let text = if p.0 >= UNNAMED {
                "this value".to_string()
            } else {
                format!("`{}`", self.ck.source(span))
            };
            let d = match gone {
                Gone::Unset(at) => {
                    Diagnostic::error("E0406", span, format!("{text} may not have a value yet"))
                        .see(at, "it was declared without one")
                }
                Gone::Moved(at, clones) => {
                    let part = if q.1.len() > p.1.len() { "a part of " } else { "" };
                    let message = format!("{part}{text} was moved away before");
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
