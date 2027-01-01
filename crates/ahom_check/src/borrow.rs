//! Finds acts that disturb something while it is borrowed.
//!
//! A borrow lasts as long as its region is needed. A region is needed wherever a variable that
//! holds it may still be used, and so are all regions that are linked to it.

use crate::flow::{Act, DEREF, Flow, INDEX, Kind, UNBOX, UNNAMED};
use crate::region::Region;
use ahom_syntax::{Diagnostic, Span};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Clone, PartialEq)]
struct Bits(Vec<u64>);

impl Bits {
    fn new(n: usize) -> Bits {
        Bits(vec![0; n.div_ceil(64)])
    }

    fn all(n: usize) -> Bits {
        Bits(vec![!0; n.div_ceil(64)])
    }

    fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 == 1
    }

    fn set(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }

    fn unset(&mut self, i: usize) {
        self.0[i / 64] &= !(1 << (i % 64));
    }

    /// Adds the others. Says whether there were new ones.
    fn join(&mut self, other: &Bits) -> bool {
        let mut new = false;
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            new |= *b & !*a != 0;
            *a |= b;
        }
        new
    }
}

impl Act {
    /// Whether the act needs what the variable holds.
    fn uses(&self) -> bool {
        match self.kind {
            Kind::Copy | Kind::Move(_) | Kind::Look | Kind::Borrow(_) => true,
            Kind::Hold | Kind::Drop => true,
            Kind::Write => !self.path.is_empty(),
            Kind::Declare | Kind::End | Kind::Spent | Kind::Peek => false,
        }
    }

    fn sets(&self) -> bool {
        self.path.is_empty() && matches!(self.kind, Kind::Write | Kind::Declare | Kind::End)
    }
}

impl Flow<'_, '_> {
    /// Every region that `from` is linked to, by one or more steps.
    pub fn reached(&self, from: Region) -> Vec<Region> {
        let mut next: HashMap<Region, Vec<Region>> = HashMap::new();
        for (a, b, _) in &self.links {
            next.entry(*a).or_default().push(*b);
        }
        let mut seen = HashSet::from([from]);
        let mut out = vec![from];
        let mut i = 0;
        while i < out.len() {
            for r in next.get(&out[i]).into_iter().flatten() {
                if seen.insert(*r) {
                    out.push(*r);
                }
            }
            i += 1;
        }
        out
    }

    pub fn check_borrows(&mut self) {
        for span in std::mem::take(&mut self.short) {
            let d = Diagnostic::error(
                "E0409",
                span,
                "what is given here keeps a reference that only lasts for one call",
            )
            .help("let it keep a copy, for example with `.clone()`");
            self.push(d);
        }
        self.check_header();
        if !self.loans.is_empty() {
            self.check_loans();
        }
    }

    fn push(&mut self, d: Diagnostic) {
        if !self.diags.iter().any(|o| o.span == d.span && o.code == d.code) {
            self.diags.push(d);
        }
    }

    /// References from outside may only go where the header of the function says so.
    fn check_header(&mut self) {
        let mut allowed: HashMap<Region, HashSet<Region>> = HashMap::new();
        for &u in &self.universals {
            let mut seen = HashSet::from([u]);
            let mut todo = vec![u];
            while let Some(r) = todo.pop() {
                for (_, b) in self.allowed.iter().filter(|a| a.0 == r) {
                    if seen.insert(*b) {
                        todo.push(*b);
                    }
                }
            }
            allowed.insert(u, seen);
        }
        for u in self.universals.clone() {
            let bad = self
                .reached(u)
                .into_iter()
                .find(|r| self.universals.contains(r) && !allowed[&u].contains(r));
            let Some(bad) = bad else { continue };
            let span = self.blame(u, bad);
            let d = if self.results.contains(&bad) {
                Diagnostic::error(
                    "E0409",
                    span,
                    "this result borrows from something that the header does not name",
                )
                .help("name every parameter that it can come from: `-> &str from {a, b}`")
            } else if self.general.is_none() {
                // Only closures have regions without a header.
                Diagnostic::error("E0409", span, "this would let a borrow out of the closure")
                    .help("the closure needs it again for its next call")
            } else {
                Diagnostic::error("E0409", span, "this reference may end too early to be kept here")
                    .help("give both types the same type parameter, as in `fn add<T>(v: &mut Vec<T>, x: T)`")
            };
            self.push(d);
        }
    }

    /// Where `from` gets linked to `to`.
    fn blame(&self, from: Region, to: Region) -> Span {
        let mut before: HashMap<Region, (Region, Span)> = HashMap::new();
        let mut todo = VecDeque::from([from]);
        while let Some(r) = todo.pop_front() {
            if r == to {
                return before[&r].1;
            }
            for (_, b, span) in self.links.iter().filter(|l| l.0 == r) {
                if *b != from && !before.contains_key(b) {
                    before.insert(*b, (r, *span));
                    todo.push_back(*b);
                }
            }
        }
        self.span
    }

    /// The points at which each region is needed. Acts are numbered through all blocks.
    fn needed_at(&self, first: &[usize], count: usize) -> Vec<Bits> {
        let mut out: Vec<Bits> = (0..self.regions).map(|_| Bits::new(count)).collect();
        for &u in &self.universals {
            out[u] = Bits::all(count);
        }
        let mut before: Vec<Vec<usize>> = vec![Vec::new(); self.blocks.len()];
        for (i, b) in self.blocks.iter().enumerate() {
            b.next.iter().for_each(|n| before[*n].push(i));
        }
        let mut uses: HashMap<usize, Vec<(usize, usize)>> = HashMap::new();
        for (i, b) in self.blocks.iter().enumerate() {
            for (j, a) in b.acts.iter().enumerate().filter(|(_, a)| a.uses()) {
                uses.entry(a.root).or_default().push((i, j));
            }
        }
        for (var, regs) in &self.vars {
            let Some(uses) = uses.get(var).filter(|_| !regs.is_empty()) else { continue };
            let mut live = Bits::new(count);
            // Walks back from each use to where the variable was set.
            let mut todo: Vec<(usize, usize)> = uses.iter().map(|(b, i)| (*b, i + 1)).collect();
            let mut whole = HashSet::new();
            while let Some((b, mut i)) = todo.pop() {
                let acts = &self.blocks[b].acts;
                let set = loop {
                    if i == 0 {
                        break false;
                    }
                    i -= 1;
                    let a = &acts[i];
                    if a.root == *var && a.sets() {
                        // What is stored here has to last until then.
                        if a.kind == Kind::Write {
                            live.set(first[b] + i);
                        }
                        break true;
                    }
                    live.set(first[b] + i);
                };
                if !set {
                    for p in &before[b] {
                        if whole.insert(*p) {
                            todo.push((*p, self.blocks[*p].acts.len()));
                        }
                    }
                }
            }
            for r in regs {
                out[*r].join(&live);
            }
        }
        let mut into: Vec<Vec<Region>> = vec![Vec::new(); self.regions];
        for (a, b, _) in &self.links {
            into[*b].push(*a);
        }
        let mut todo: Vec<Region> = (0..self.regions).collect();
        while let Some(r) = todo.pop() {
            let bits = out[r].clone();
            for a in &into[r] {
                if out[*a].join(&bits) {
                    todo.push(*a);
                }
            }
        }
        out
    }

    /// Leaves out the ends of variables that have no value there, whichever way the program went.
    fn skip_moved(&mut self) {
        let vars: Vec<usize> = self.droppers.iter().copied().collect();
        let at: HashMap<usize, usize> = vars.iter().enumerate().map(|(i, v)| (*v, i)).collect();
        let step = |s: &mut Bits, a: &Act| {
            if let Some(&i) = at.get(&a.root).filter(|_| a.path.is_empty()) {
                match a.kind {
                    Kind::Write => s.set(i),
                    Kind::Move(_) | Kind::Spent | Kind::Declare | Kind::End => s.unset(i),
                    _ => {}
                }
            }
        };
        // The variables that may have a value at the start of each block.
        let mut states = vec![Bits::new(vars.len()); self.blocks.len()];
        let mut todo: Vec<usize> = (0..self.blocks.len()).collect();
        while let Some(b) = todo.pop() {
            let mut s = states[b].clone();
            self.blocks[b].acts.iter().for_each(|a| step(&mut s, a));
            for &n in &self.blocks[b].next {
                if states[n].join(&s) {
                    todo.push(n);
                }
            }
        }
        for (b, s) in self.blocks.iter_mut().zip(&mut states) {
            b.acts.retain(|a| {
                let keep = a.kind != Kind::Drop || s.has(at[&a.root]);
                step(s, a);
                keep
            });
        }
    }

    fn check_loans(&mut self) {
        if !self.droppers.is_empty() {
            self.skip_moved();
        }
        let mut first = Vec::new();
        let mut count = 0;
        for b in &self.blocks {
            first.push(count);
            count += b.acts.len();
        }
        let needed = self.needed_at(&first, count);
        let step = |s: &mut Bits, act: &Act| {
            if act.kind == Kind::Write || act.sets() {
                // The old value is gone, and with it what was borrowed through it.
                for (l, loan) in self.loans.iter().enumerate() {
                    let same = loan.root == act.root && loan.path.starts_with(&act.path);
                    if same && !act.path.contains(&INDEX) {
                        s.unset(l);
                    }
                }
            }
            if let Kind::Borrow(l) = act.kind {
                s.set(l);
            }
        };
        let n = self.loans.len();
        let mut states: Vec<Option<Bits>> = vec![None; self.blocks.len()];
        states[0] = Some(Bits::new(n));
        let mut todo = vec![0];
        while let Some(b) = todo.pop() {
            let mut s = states[b].clone().unwrap();
            for (i, act) in self.blocks[b].acts.iter().enumerate() {
                for l in 0..n {
                    if s.has(l) && !needed[self.loans[l].region].has(first[b] + i) {
                        s.unset(l);
                    }
                }
                step(&mut s, act);
            }
            for &next in &self.blocks[b].next {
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
        let mut found = Vec::new();
        for (b, s) in states.into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            for (i, act) in self.blocks[b].acts.iter().enumerate() {
                for l in 0..n {
                    if !s.has(l) {
                        continue;
                    }
                    if !needed[self.loans[l].region].has(first[b] + i) {
                        s.unset(l);
                    } else if self.disturbs(act, l) {
                        found.push(self.conflict(act, l, b, i));
                    }
                }
                step(&mut s, act);
            }
        }
        found.into_iter().for_each(|d| self.push(d));
    }

    fn disturbs(&self, act: &Act, l: usize) -> bool {
        let loan = &self.loans[l];
        if act.root != loan.root {
            return false;
        }
        let special = |s: usize| matches!(s, UNBOX | DEREF | INDEX);
        for (a, b) in act.path.iter().zip(&loan.path) {
            if a != b && !special(*a) && !special(*b) {
                return false;
            }
        }
        let inside = act.path.len() >= loan.path.len();
        match act.kind {
            Kind::Copy => loan.mutable,
            Kind::Look => loan.mutable && inside,
            Kind::Borrow(other) => loan.mutable || self.loans[other].mutable,
            Kind::Move(_) | Kind::Spent => true,
            // What a reference leads to stays when the reference is replaced or ends.
            Kind::Write | Kind::End => inside || !loan.path[act.path.len()..].contains(&DEREF),
            // The variable itself ends right after it.
            Kind::Hold | Kind::Declare | Kind::Drop | Kind::Peek => false,
        }
    }

    fn conflict(&self, act: &Act, l: usize, block: usize, i: usize) -> Diagnostic {
        let loan = &self.loans[l];
        let text = |span| format!("`{}`", self.ck.source(span));
        let lasts = self.reached(loan.region);
        let leaves = lasts.iter().any(|r| self.universals.contains(r));
        let later = if leaves { None } else { self.later(&lasts, block, i) };
        if act.kind == Kind::End {
            let d = if loan.root >= UNNAMED {
                let message = "this value ends with the block, but is still borrowed after it";
                Diagnostic::error("E0408", loan.span, message)
                    .help("give it a name with `let` further out")
            } else {
                let message = format!("{} does not live long enough", text(loan.span));
                Diagnostic::error("E0408", loan.span, message)
            };
            return match later {
                Some(at) => {
                    let d = d.see(act.span, "it ends here").see(at, "the borrow is needed here");
                    if self.captured_at.contains(&loan.span) {
                        d.help("`move || ..` takes the value along, which can help")
                    } else {
                        d
                    }
                }
                None => d.help("the borrow would leave the function: return the value itself"),
            };
        }
        let what = match act.kind {
            Kind::Write => "changed",
            Kind::Move(_) => "moved",
            Kind::Borrow(other) if self.loans[other].mutable => "borrowed as `&mut`",
            Kind::Borrow(_) => "borrowed",
            _ => "used",
        };
        let how = if loan.mutable { "borrowed as `&mut`" } else { "borrowed" };
        let message = format!("{} cannot be {what} while it is {how}", text(act.span));
        let d = Diagnostic::error("E0407", act.span, message);
        let d = if loan.span == act.span {
            d.help("the borrow from the turn of the loop before is still needed")
        } else {
            d.see(loan.span, "it is borrowed here")
        };
        match later {
            Some(at) if at != act.span => d.see(at, "the borrow is needed here again"),
            _ => d,
        }
    }

    /// The next use of a variable that holds one of `regs`.
    fn later(&self, regs: &[Region], block: usize, i: usize) -> Option<Span> {
        let mut seen = HashSet::new();
        let mut todo = VecDeque::from([(block, i + 1)]);
        while let Some((b, from)) = todo.pop_front() {
            for a in &self.blocks[b].acts[from.min(self.blocks[b].acts.len())..] {
                let holds = |v: &Vec<Region>| v.iter().any(|r| regs.contains(r));
                if a.uses() && self.vars.get(&a.root).is_some_and(holds) {
                    return Some(a.span);
                }
            }
            for n in &self.blocks[b].next {
                if seen.insert(*n) {
                    todo.push_back((*n, 0));
                }
            }
        }
        None
    }
}
