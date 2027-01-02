//! Proves that functions keep their contracts and do not panic, whatever their arguments are.
//!
//! What is trusted: the solver Z3, the encoding in this crate, and that functions of `std` which
//! the encoding cannot look into return without a panic. A contract that is not proved is still
//! checked while the program runs.

mod calls;
mod exec;
mod graph;
mod loops;
mod ops;
mod smt;
mod sorts;
mod value;

use ahom_check::tir::{Program, Proof};
use ahom_syntax::Diagnostic;
pub use exec::Problem;
use exec::{Exec, Stop};
pub use smt::{Cache, find};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

pub enum Outcome {
    Proved,
    Failed(Vec<Problem>),
    /// It uses something that proofs do not cover.
    Skipped(Problem),
}

/// What came out for all functions together.
#[derive(Default)]
pub struct Report {
    pub diags: Vec<Diagnostic>,
    pub proved: usize,
    pub failed: usize,
    pub skipped: usize,
}

/// Proves everything in `program.proofs` with the solver of this system, and remembers it.
pub fn prove_marked(program: &Program) -> Report {
    if program.proofs.is_empty() {
        return Report::default();
    }
    prove_with(program, find().as_deref(), &Cache::open(Cache::usual()))
}

pub fn prove_with(program: &Program, z3: Option<&Path>, cache: &Cache) -> Report {
    report(program, prove(program, z3, cache), z3.is_none())
}

/// Says what came out. `missing` is whether there is no solver.
pub fn report(program: &Program, outcomes: Result<Vec<Outcome>, String>, missing: bool) -> Report {
    let mut r = Report::default();
    let outcomes = match outcomes {
        Ok(o) => o,
        Err(message) => {
            let span = program.proofs[0].span;
            let mut d = Diagnostic::error("E0703", span, format!("nothing is proved: {message}"));
            if missing {
                d = d.help(
                    "install it with your package manager or from \
                     https://github.com/Z3Prover/z3/releases, or name it in `AHOM_Z3`",
                );
            }
            r.failed = program.proofs.len();
            r.diags.push(d);
            return r;
        }
    };
    for (p, o) in program.proofs.iter().zip(outcomes) {
        let (code, problems) = match o {
            Outcome::Proved => {
                r.proved += 1;
                continue;
            }
            Outcome::Failed(problems) => {
                r.failed += 1;
                ("E0701", problems)
            }
            Outcome::Skipped(problem) => {
                r.skipped += 1;
                ("E0702", vec![problem])
            }
        };
        let args = if p.args.is_empty() { String::new() } else { format!("<{}>", p.args) };
        for x in problems {
            // Another instance of a generic function can have the same problem.
            if r.diags.iter().any(|d| d.span == x.span && d.message == x.message) {
                continue;
            }
            let mut d = Diagnostic::error(code, x.span, x.message);
            d.notes = x.notes;
            if x.unsure {
                d = d.help("this was too hard for the solver; an `assert` on the way may help it");
            } else if !x.values.is_empty() {
                let values: Vec<String> =
                    x.values.iter().map(|(name, v)| format!("{name} = {v}")).collect();
                d = d.help(format!("it may fail with {}", values.join(", ")));
            }
            r.diags.push(d.help(format!("so `{}{args}` is not proved", p.name)));
        }
    }
    r
}

/// The executor recurses, so each thread gets a large stack. It only uses what it touches.
const STACK: usize = 1 << 28;

/// Proves the functions that `program.proofs` lists. An error means that nothing can be proved.
pub fn prove(program: &Program, z3: Option<&Path>, cache: &Cache) -> Result<Vec<Outcome>, String> {
    let graph = graph::Graph::new(program);
    let next = AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(2, |n| n.get().div_ceil(2));
    let threads = threads.min(program.proofs.len()).max(1);
    let mut found: Vec<(usize, Result<Outcome, String>)> = std::thread::scope(|s| {
        let work = || {
            let mut out = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(p) = program.proofs.get(i) else { return out };
                out.push((i, one(program, &graph, p, z3, cache)));
            }
        };
        let start = |_| {
            let thread = std::thread::Builder::new().stack_size(STACK);
            thread.spawn_scoped(s, work).expect("a thread can start")
        };
        let running: Vec<_> = (0..threads).map(start).collect();
        running.into_iter().flat_map(|t| t.join().expect("no panic")).collect()
    });
    cache.save();
    found.sort_by_key(|f| f.0);
    found.into_iter().map(|f| f.1).collect()
}

/// What the last problem says if the solver had no more time.
const TIME_UP: &str =
    "the time for this function was up, so the rest of it was not looked at";

fn one(
    program: &Program,
    graph: &graph::Graph,
    proof: &Proof,
    z3: Option<&Path>,
    cache: &Cache,
) -> Result<Outcome, String> {
    let Some(id) = proof.id else {
        let message =
            format!("`{}` was not used with any types that it could be proved for", proof.name);
        return Ok(Outcome::Skipped(Problem::new(proof.span, message)));
    };
    let mut x = Exec::new(program, graph, smt::Solver::new(z3, cache), id);
    let r = x.prove(proof);
    if let Some(message) = x.solver.broken.take() {
        return Err(message);
    }
    let mut problems = x.problems;
    if x.solver.late && let Some(last) = problems.last_mut() {
        last.notes.push((None, TIME_UP.into()));
    }
    if proof.marks.total {
        let endless = graph::endless(program, graph, id);
        problems.extend(endless.into_iter().map(|(span, what)| Problem::new(span, what)));
    }
    Ok(match r {
        _ if !problems.is_empty() => Outcome::Failed(problems),
        Ok(()) => Outcome::Proved,
        Err(Stop { span, what }) => {
            Outcome::Skipped(Problem::new(span, format!("proofs do not cover {what} yet")))
        }
    })
}
