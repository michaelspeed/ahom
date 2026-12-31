//! Which functions call each other.

use ahom_check::tir::{BinOp, Builtin as B, Expr, ExprKind, FnId, LoopId, Program};
use ahom_check::ty::{Cap, Ty};
use ahom_syntax::Span;
use std::collections::HashSet;

pub struct Graph {
    calls: Vec<Vec<FnId>>,
    /// The number of the group of functions that call each other.
    group: Vec<usize>,
    /// Whether a function can end up calling itself.
    recursive: Vec<bool>,
    /// Functions of `std` that are not looked into, because their loops need more than the simple
    /// facts that are guessed, or because the solver is too slow at multiplying floats. They are
    /// trusted instead.
    trusted: Vec<bool>,
    /// The files with the code of `std`.
    files: HashSet<ahom_syntax::FileId>,
    /// The functions of the program that a function of `std` calls, also through others there.
    outside: Vec<Vec<FnId>>,
}

fn walk(e: &mut Expr, program: &Program, seen: &mut HashSet<usize>, f: &mut impl FnMut(&Expr)) {
    f(e);
    if let ExprKind::Closure { id, code: None, .. } = &e.kind
        && seen.insert(*id)
    {
        walk(&mut program.closures[*id].body.clone(), program, seen, f);
    }
    for c in e.children() {
        walk(c, program, seen, f);
    }
}

/// Looks at every expression of a function, with the closures in it.
fn each(program: &Program, id: FnId, contracts: bool, f: &mut impl FnMut(&Expr)) {
    let def = &program.fns[id];
    let mut seen = HashSet::new();
    walk(&mut def.body.expr.clone(), program, &mut seen, f);
    if contracts {
        for c in &def.contracts {
            for e in c.clone().exprs() {
                walk(e, program, &mut seen, f);
            }
        }
    }
}

impl Graph {
    pub fn new(program: &Program) -> Graph {
        let n = program.fns.len();
        let mut hard = vec![false; n];
        let mut calls: Vec<Vec<FnId>> = (0..n)
            .map(|id| {
                let mut out = Vec::new();
                let f = &program.fns[id];
                each(program, id, true, &mut |e| {
                    let looping = matches!(
                        e.kind,
                        ExprKind::Loop(..) | ExprKind::While(..) | ExprKind::For { .. }
                    );
                    let floats = matches!(
                        (&e.kind, &e.ty),
                        (ExprKind::Binary(BinOp::Mul | BinOp::Div, ..), Ty::Float(_))
                    );
                    hard[id] |= (looping || floats) && f.std && !f.prelude;
                    if let ExprKind::Call(f, ..) | ExprKind::FnValue(f, _) = &e.kind
                        && !out.contains(f)
                    {
                        out.push(*f);
                    }
                });
                out
            })
            .collect();
        // What operators call.
        for id in (0..n).filter(|id| program.fns[*id].std) {
            let mut found = Vec::new();
            each(program, id, false, &mut |e| own_code(program, e, &mut found));
            found.retain(|f| !calls[id].contains(f));
            found.dedup();
            calls[id].extend(found);
        }
        let mut g = Graph {
            group: vec![usize::MAX; n],
            recursive: vec![false; n],
            trusted: hard,
            outside: vec![Vec::new(); n],
            files: program.fns.iter().filter(|f| f.std).map(|f| f.body.expr.span.file).collect(),
            calls,
        };
        let mut t = Tarjan {
            at: 0,
            index: vec![0; n],
            low: vec![0; n],
            stack: Vec::new(),
            on: vec![false; n],
        };
        for id in 0..n {
            if t.index[id] == 0 {
                g.visit(id, &mut t);
            }
        }
        for id in (0..n).filter(|id| program.fns[*id].std) {
            let (mut seen, mut todo) = (HashSet::from([id]), vec![id]);
            while let Some(at) = todo.pop() {
                for to in &g.calls[at] {
                    if !seen.insert(*to) {
                        continue;
                    }
                    if !program.fns[*to].std {
                        g.outside[id].push(*to);
                        continue;
                    }
                    if g.trusted[*to] && !program.fns[id].prelude {
                        g.trusted[id] = true;
                    }
                    todo.push(*to);
                }
            }
        }
        g
    }

    fn visit(&mut self, id: FnId, t: &mut Tarjan) {
        t.at += 1;
        (t.index[id], t.low[id], t.on[id]) = (t.at, t.at, true);
        t.stack.push(id);
        for i in 0..self.calls[id].len() {
            let to = self.calls[id][i];
            if t.index[to] == 0 {
                self.visit(to, t);
                t.low[id] = t.low[id].min(t.low[to]);
            } else if t.on[to] {
                t.low[id] = t.low[id].min(t.index[to]);
            }
        }
        if t.low[id] == t.index[id] {
            let from = t.stack.iter().rposition(|s| *s == id).unwrap();
            let members = t.stack.split_off(from);
            for m in &members {
                t.on[*m] = false;
                self.group[*m] = id;
                self.recursive[*m] = members.len() > 1 || self.calls[*m].contains(m);
            }
        }
    }

    pub fn in_std(&self, at: Span) -> bool {
        self.files.contains(&at.file)
    }

    pub fn trusted(&self, id: FnId) -> bool {
        self.trusted[id]
    }

    pub fn outside(&self, id: FnId) -> &[FnId] {
        &self.outside[id]
    }

    pub fn recursive(&self, id: FnId) -> bool {
        self.recursive[id]
    }

    pub fn together(&self, a: FnId, b: FnId) -> bool {
        self.group[a] == self.group[b]
    }
}

/// The functions that an operator calls for a type with its own `eq`, `cmp`, `clone` or `to_string`.
fn own_code(program: &Program, e: &Expr, out: &mut Vec<FnId>) {
    let (args, caps) = match &e.kind {
        ExprKind::Binary(BinOp::Eq | BinOp::Ne, a, _) => (&a.ty, Cap::Eq),
        ExprKind::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, a, _) => (&a.ty, Cap::Ord),
        ExprKind::Builtin(b, args) if !args.is_empty() => match b {
            B::Cmp | B::Sort => (&args[0].ty, Cap::Ord),
            B::Has => (&args[0].ty, Cap::Eq),
            B::Clone | B::ToVec => (&args[0].ty, Cap::Clone),
            _ => return,
        },
        _ => return,
    };
    let (mut seen, mut todo) = (HashSet::new(), vec![args.clone()]);
    while let Some(ty) = todo.pop() {
        match ty {
            Ty::Ref(_, t) | Ty::Box(t) | Ty::Vec(t) | Ty::Slice(t) | Ty::Array(t, _) => {
                todo.push(*t);
            }
            Ty::Tuple(ts) => todo.extend(ts),
            Ty::Adt(id, _) if seen.insert(id) => {
                let adt = &program.adts[id];
                match adt.glue[caps as usize] {
                    Some(f) => out.push(f),
                    None => todo.extend(
                        adt.variants.iter().flat_map(|v| v.fields.iter().map(|f| f.1.clone())),
                    ),
                }
            }
            _ => {}
        }
    }
}

struct Tarjan {
    at: usize,
    index: Vec<usize>,
    low: Vec<usize>,
    stack: Vec<FnId>,
    on: Vec<bool>,
}

/// What keeps a function from certainly coming to an end, apart from panics and from a `decreases`
/// that does not decrease.
pub fn endless(program: &Program, graph: &Graph, id: FnId) -> Vec<(Span, String)> {
    let mut out = Vec::new();
    look(program, graph, id, None, &mut HashSet::new(), &mut out);
    out
}

fn look(
    program: &Program,
    graph: &Graph,
    id: FnId,
    from: Option<Span>,
    seen: &mut HashSet<FnId>,
    out: &mut Vec<(Span, String)>,
) {
    if !seen.insert(id) {
        return;
    }
    let f = &program.fns[id];
    let has_measure = f.contracts.iter().any(|c| c.decreases.is_some());
    if graph.recursive(id) && !has_measure && !f.std {
        let at = from.unwrap_or(f.body.expr.span);
        out.push((at, format!("`{}` calls itself, so it needs `decreases`", f.name)));
    }
    let mut checked: HashSet<LoopId> = HashSet::new();
    let mut calls = Vec::new();
    each(program, id, false, &mut |e| {
        let mut say = |what: String| out.push((from.unwrap_or(e.span), what));
        match &e.kind {
            ExprKind::Loop(at, body) | ExprKind::While(at, body, _) => {
                let known = crate::loops::own_check(body).is_some_and(|c| c.decreases.is_some());
                if !known && !f.std && !walks_list(body) && checked.insert(*at) {
                    say("this loop needs `decreases` to show that it ends".into());
                }
            }
            ExprKind::For { iter, .. } => {
                if let ExprKind::Range { hi: None, .. } = iter.kind {
                    say("this loop has no end".into());
                }
            }
            ExprKind::CallDyn(..) => say("nothing says that this function comes to an end".into()),
            ExprKind::CallValue(f, _) if matches!(f.ty, Ty::Fn(..)) => {
                say("nothing says that this function comes to an end".into());
            }
            ExprKind::Call(to, ..) | ExprKind::FnValue(to, _) => calls.push((*to, e.span)),
            _ => {}
        }
    });
    for (to, span) in calls {
        let g = &program.fns[to];
        let span = from.unwrap_or(span);
        if let Some(name) = &g.foreign {
            // Getting memory is the only thing that `std` asks for everywhere.
            if !["malloc", "realloc", "free", "calloc"].contains(&name.as_str()) {
                out.push((span, "this waits for something outside of the program".into()));
            }
        } else if !g.contracts.is_empty() && !g.std && !graph.together(id, to) {
            if !g.marks.total {
                out.push((span, format!("`{}` has a contract, but is not `#[total]`", g.name)));
            }
        } else {
            look(program, graph, to, Some(span), seen, out);
        }
    }
}

/// Whether a loop is a `for` over an iterator that has an end.
fn walks_list(turn: &Expr) -> bool {
    let ExprKind::Match(next, _) = &turn.kind else { return false };
    let (ExprKind::Call(_, _, args) | ExprKind::Builtin(_, args)) = &next.kind else {
        return false;
    };
    let Some(ExprKind::Ref(true, items)) = args.first().map(|a| &a.kind) else { return false };
    matches!(items.ty, Ty::Iter(_) | Ty::Adt(..)) && matches!(items.kind, ExprKind::Local(_))
}
