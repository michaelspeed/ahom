//! Looks through a program before code is made for it.

use ahom_check::tir::{
    Bind, Capture, Contract, Expr, ExprKind, LocalId, Pat, PatKind, Program, Stmt,
};
use ahom_check::ty::Ty;
use std::collections::{HashMap, HashSet};

/// A set of variables that are numbered together.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FrameId {
    Fn(usize),
    /// One of the contracts of a function.
    Contract(usize, usize),
    Const(usize),
    Closure(usize),
    Invariant(usize),
    None,
}

#[derive(Default)]
pub struct Info {
    pub types: HashMap<LocalId, Ty>,
    /// The variables that something points to, so that a register cannot hold them.
    pub pinned: HashSet<LocalId>,
}

#[derive(Default)]
pub struct Scan {
    pub infos: HashMap<FrameId, Info>,
    /// The addresses of all expressions that may leave the code around them early.
    pub jumps: HashSet<*const Expr>,
    pub captures: HashMap<usize, Vec<Capture>>,
    /// The functions that each function calls by name.
    pub calls: Vec<Vec<usize>>,
    now: Info,
    called: Vec<usize>,
}

pub fn scan(p: &mut Program) -> Scan {
    let mut s = Scan::default();
    for (i, f) in p.fns.iter_mut().enumerate() {
        f.params.iter_mut().for_each(|p| s.pat(p));
        s.expr(&mut f.body.expr);
        for (id, e) in &mut f.olds {
            s.expr(e);
            s.now.types.insert(*id, e.ty.clone());
        }
        s.done(FrameId::Fn(i));
        for (j, c) in f.contracts.iter_mut().enumerate() {
            s.contract(c, Some(&f.body.ty));
            s.done(FrameId::Contract(i, j));
        }
        s.calls.push(std::mem::take(&mut s.called));
    }
    for (i, c) in p.consts.iter_mut().enumerate() {
        s.expr(&mut c.expr);
        s.done(FrameId::Const(i));
    }
    for (i, c) in p.closures.iter_mut().enumerate() {
        c.params.iter_mut().for_each(|p| s.pat(p));
        s.expr(&mut c.body);
        s.done(FrameId::Closure(i));
    }
    for (i, a) in p.adts.iter_mut().enumerate() {
        if let Some(c) = &mut a.invariant {
            s.contract(c, None);
            s.done(FrameId::Invariant(i));
        }
    }
    s
}

impl Scan {
    fn done(&mut self, id: FrameId) {
        self.infos.insert(id, std::mem::take(&mut self.now));
    }

    fn contract(&mut self, c: &mut Contract, ret: Option<&Ty>) {
        c.params.iter_mut().for_each(|p| self.pat(p));
        for (id, e) in &c.olds {
            self.now.types.insert(*id, e.ty.clone());
        }
        if let (Some(id), Some(ty)) = (c.result, ret) {
            self.now.types.insert(id, ty.clone());
        }
        c.exprs().into_iter().for_each(|e| {
            self.expr(e);
        });
    }

    fn pat(&mut self, p: &mut Pat) {
        if let PatKind::Bind(id, how, _) = &p.kind {
            let ty = match how {
                Bind::Ref(m) => Ty::Ref(*m, Box::new(p.ty.clone())),
                _ => p.ty.clone(),
            };
            self.now.types.insert(*id, ty);
        }
        p.children().into_iter().for_each(|c| self.pat(c));
    }

    fn pin(&mut self, e: &Expr) {
        if let ExprKind::Local(id) = e.kind {
            self.now.pinned.insert(id);
        }
    }

    /// Whether the expression may leave the code around it.
    fn expr(&mut self, e: &mut Expr) -> bool {
        let at: *const Expr = e;
        let mut jumps = false;
        match &mut e.kind {
            ExprKind::Return(_) | ExprKind::Break(..) | ExprKind::Continue(_) => jumps = true,
            ExprKind::Local(id) => {
                self.now.types.entry(*id).or_insert(e.ty.clone());
            }
            ExprKind::Ref(_, inner) => self.pin(inner),
            ExprKind::Closure { id, captures, .. } => {
                for c in captures.iter() {
                    self.now.types.entry(c.local).or_insert(c.ty.clone());
                    if matches!(c.how, Bind::Ref(_)) {
                        self.now.pinned.insert(c.local);
                    }
                }
                self.captures.insert(*id, captures.clone());
            }
            ExprKind::Call(id, ..) => self.called.push(*id),
            ExprKind::Let(p, on) => {
                if borrows(p) {
                    self.pin(on);
                }
            }
            ExprKind::Match(on, arms) => {
                if arms.iter_mut().any(|a| borrows(&mut a.pat)) {
                    self.pin(on);
                }
            }
            ExprKind::Block(stmts, _) => {
                for s in stmts {
                    if let Stmt::Let { pat, init, .. } = s
                        && borrows(pat)
                    {
                        self.pin(init);
                    }
                }
            }
            _ => {}
        }
        e.pats().into_iter().for_each(|p| self.pat(p));
        for c in e.children() {
            jumps |= self.expr(c);
        }
        if jumps {
            self.jumps.insert(at);
        }
        jumps
    }
}

fn borrows(p: &mut Pat) -> bool {
    matches!(p.kind, PatKind::Bind(_, Bind::Ref(_), _)) || p.children().into_iter().any(borrows)
}

/// The functions that may call themselves by name, directly or not.
pub fn circles(calls: &[Vec<usize>]) -> Vec<usize> {
    // Tarjan's algorithm, without recursion. Gives the number of each function's group.
    let n = calls.len();
    let (mut index, mut low, mut group) = (vec![0; n], vec![0; n], vec![0; n]);
    let (mut next, mut groups, mut open) = (1, 0, Vec::new());
    for root in 0..n {
        if index[root] > 0 {
            continue;
        }
        let mut work = vec![(root, 0)];
        while let Some((f, i)) = work.pop() {
            if i == 0 {
                (index[f], low[f]) = (next, next);
                next += 1;
                open.push(f);
            }
            if let Some(&g) = calls[f].get(i) {
                work.push((f, i + 1));
                if index[g] == 0 {
                    work.push((g, 0));
                } else if group[g] == 0 {
                    low[f] = low[f].min(index[g]);
                }
                continue;
            }
            if low[f] == index[f] {
                groups += 1;
                while let Some(g) = open.pop() {
                    group[g] = groups;
                    if g == f {
                        break;
                    }
                }
            }
            if let Some((up, _)) = work.last() {
                low[*up] = low[*up].min(low[f]);
            }
        }
    }
    group
}
