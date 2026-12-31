//! Calls functions and tests with made-up arguments, to find ones that break a contract.
//!
//! The arguments only depend on the name of what is tested and on a seed, so a failure comes back
//! on every run.

use crate::contract::snapshot;
use crate::value::{Place, Value};
use crate::{Flow, Panic, Res, Vm, ops};
use ahom_check::tir::{Example, Program, Subject};
use ahom_check::ty::{IntTy, Ty};

pub const TOO_LONG: &str = "this run takes too long";

/// How many accepted inputs are enough, and how many are made to get there.
const ENOUGH: usize = 200;
const ATTEMPTS: usize = 4000;
/// Calls and turns of loops, for one input and for all of them.
const FUEL: u64 = 100_000;
const ALL_FUEL: u64 = 3_000_000;
/// How often a smaller input is tried after a failure.
const SHRINKS: usize = 1000;
/// How deep a made-up value may nest.
const DEEPEST: usize = 4;

pub struct Trial {
    /// Inputs that were allowed and ran.
    pub ran: usize,
    /// Inputs that ended because they took too long.
    pub cut: usize,
    /// The smallest input that was found to fail, and how it fails.
    pub failure: Option<(String, Panic)>,
}

/// `None` if a parameter has a type that no value can be made up for.
pub fn try_function(program: &Program, s: &Subject, seed: u64, stack: usize) -> Option<Trial> {
    let f = &program.fns[s.id];
    let tys: Vec<&Ty> = f.params.iter().map(|p| &p.ty).collect();
    let admits = |vm: &mut Vm, args: &[Value]| vm.admits(s.id, args);
    trial(program, &f.name, seed, &tys, &s.names, stack, &admits, &|vm, args| {
        vm.call(s.id, args, f.body.expr.span).map(drop)
    })
}

/// Runs a test that has parameters.
pub fn try_test(program: &Program, x: &Example, seed: u64, stack: usize) -> Option<Trial> {
    let tys: Vec<&Ty> = x.params.iter().map(|p| &p.ty).collect();
    trial(program, &x.name, seed, &tys, &x.names, stack, &|_, _| true, &|vm, args| {
        let body = x.body.as_ref().expect("a test has a body");
        vm.enter(&x.params, args, body, vec![None; x.locals]).map(drop)
    })
}

type Admits<'a> = &'a dyn Fn(&mut Vm, &[Value]) -> bool;
type Run<'a> = &'a dyn Fn(&mut Vm, Vec<Value>) -> Res<()>;

#[allow(clippy::too_many_arguments)]
fn trial(
    program: &Program,
    name: &str,
    seed: u64,
    tys: &[&Ty],
    names: &[String],
    stack: usize,
    admits: Admits,
    run: Run,
) -> Option<Trial> {
    let seed = name.bytes().fold(0xcbf2_9ce4_8422_2325 ^ seed, |h: u64, b| {
        (h ^ b as u64).wrapping_mul(0x100_0000_01b3)
    });
    let mut maker = Maker { program, state: seed };
    let mut out = Trial { ran: 0, cut: 0, failure: None };
    let mut fuel = ALL_FUEL;
    for _ in 0..ATTEMPTS {
        if out.ran == ENOUGH || out.cut == 20 {
            break;
        }
        let args = tys.iter().map(|t| maker.value(t, 0)).collect::<Option<Vec<_>>>()?;
        match attempt(program, &args, stack, admits, run, &mut fuel) {
            None => {}
            Some(Ok(())) => out.ran += 1,
            Some(Err(p)) if p.message == TOO_LONG => out.cut += 1,
            Some(Err(p)) => {
                let again = &mut |args: &[Value]| {
                    attempt(program, args, stack, admits, run, &mut FUEL.clone())?.err()
                };
                out.failure = Some(shrink(program, args, p, names, again));
                return Some(out);
            }
        }
    }
    Some(out)
}

/// `None` if the input is not allowed.
fn attempt(
    program: &Program,
    args: &[Value],
    stack: usize,
    admits: Admits,
    run: Run,
    fuel: &mut u64,
) -> Option<Result<(), Panic>> {
    let mut sink = std::io::sink();
    let mut vm = Vm::new(program, &mut sink, stack);
    let start = FUEL.min(*fuel);
    vm.fuel = Some(start);
    let args: Vec<Value> = args.iter().map(snapshot).collect();
    let allowed = args.iter().all(|v| vm.sound(v)) && admits(&mut vm, &args);
    let result = allowed.then(|| match run(&mut vm, args) {
        Err(Flow::Panic(p)) => Err(p),
        _ => Ok(()),
    });
    *fuel -= start - vm.fuel.unwrap();
    result
}

/// Makes a failing input smaller for as long as it fails in the same place.
fn shrink(
    program: &Program,
    mut args: Vec<Value>,
    mut panic: Panic,
    names: &[String],
    attempt: &mut dyn FnMut(&[Value]) -> Option<Panic>,
) -> (String, Panic) {
    let mut left = SHRINKS;
    'again: while left > 0 {
        let one = (0..args.len()).flat_map(|i| smaller(&args[i]).into_iter().map(move |v| (i, v)));
        let single = one.map(|(i, v)| {
            let mut next = args.clone();
            next[i] = v;
            next
        });
        // Equal numbers often have to stay equal.
        let mut numbers = Vec::new();
        args.iter().for_each(|v| ints(v, &mut numbers));
        let together = numbers.iter().flat_map(|n| {
            let steps = smaller(&Value::Int(n.0, n.1));
            steps.into_iter().map(|to| args.iter().map(|v| swap_int(v, *n, &to)).collect())
        });
        for next in single.chain(together).collect::<Vec<Vec<Value>>>() {
            if left == 0 {
                break 'again;
            }
            left -= 1;
            if let Some(p) = attempt(&next)
                && p.span == panic.span
            {
                (args, panic) = (next, p);
                continue 'again;
            }
        }
        break;
    }
    let mut sink = std::io::sink();
    let vm = Vm::new(program, &mut sink, 1 << 21);
    let args = names.iter().zip(&args).map(|(n, v)| format!("{n} = {}", vm.brief(v)));
    (args.collect::<Vec<_>>().join(", "), panic)
}

/// Every number in a value, once.
fn ints(v: &Value, out: &mut Vec<(i128, IntTy)>) {
    match v {
        Value::Int(v, t) if !out.contains(&(*v, *t)) => out.push((*v, *t)),
        Value::Tuple(vs) | Value::Array(vs) | Value::Vec(vs) | Value::Adt(_, _, vs) => {
            vs.iter().for_each(|v| ints(v, out))
        }
        Value::Box(v) => ints(v, out),
        Value::Ref(p) => {
            p.with(|v| ints(v, out));
        }
        _ => {}
    }
}

fn swap_int(v: &Value, from: (i128, IntTy), to: &Value) -> Value {
    let all = |vs: &[Value]| vs.iter().map(|v| swap_int(v, from, to)).collect();
    match v {
        Value::Int(v, t) if (*v, *t) == from => to.clone(),
        Value::Tuple(vs) => Value::Tuple(all(vs)),
        Value::Array(vs) => Value::Array(all(vs)),
        Value::Vec(vs) => Value::Vec(all(vs)),
        Value::Adt(id, variant, vs) => Value::Adt(*id, *variant, all(vs)),
        Value::Box(v) => Value::Box(Box::new(swap_int(v, from, to))),
        Value::Ref(p) => {
            let v = p.with(|v| v.clone()).unwrap_or(Value::Moved);
            Value::Ref(Place::new(swap_int(&v, from, to)))
        }
        v => v.clone(),
    }
}

/// Simpler values of the same type, the simplest first.
fn smaller(v: &Value) -> Vec<Value> {
    let parts = |vs: &[Value], make: &dyn Fn(Vec<Value>) -> Value| {
        let mut out = Vec::new();
        for (i, v) in vs.iter().enumerate() {
            for s in smaller(v) {
                let mut vs = vs.to_vec();
                vs[i] = s;
                out.push(make(vs));
            }
        }
        out
    };
    match v {
        Value::Int(v, t) => {
            // The bits of a large `u128` look negative, and those are left alone.
            let steps = [0, v / 2, v - v.signum()];
            let mut out: Vec<i128> = steps.into_iter().filter(|s| s != v).collect();
            if *v < 0 && t.signed() && *v != t.min() {
                out.push(-v);
            }
            out.dedup();
            out.into_iter().map(|v| Value::Int(v, *t)).collect()
        }
        Value::Float(v) => {
            let steps = [0.0, 1.0, v.trunc(), v / 2.0];
            let simpler = |s: &f64| s.abs() < v.abs() || v.is_nan() || s.abs() == v.abs() && s > v;
            // Halves could go on for very long.
            let mut out: Vec<f64> = steps.into_iter().filter(simpler).collect();
            out.truncate(if v.abs() < 1.0 { 1 } else { 4 });
            out.into_iter().map(Value::Float).collect()
        }
        Value::Bool(true) => vec![Value::Bool(false)],
        Value::Char(c) if *c != 'a' => vec![Value::Char('a')],
        Value::Str(s) => shorter(s).into_iter().map(|s| Value::Str(s.as_str().into())).collect(),
        Value::String(s) => shorter(s).into_iter().map(Value::String).collect(),
        Value::Vec(vs) => {
            let mut out = Vec::new();
            for i in 0..vs.len() {
                let mut vs = vs.clone();
                vs.remove(i);
                out.push(Value::Vec(vs));
            }
            out.extend(parts(vs, &Value::Vec));
            out
        }
        Value::Tuple(vs) => parts(vs, &Value::Tuple),
        Value::Array(vs) => parts(vs, &Value::Array),
        Value::Adt(id, variant, vs) => parts(vs, &|vs| Value::Adt(*id, *variant, vs)),
        Value::Box(v) => smaller(v).into_iter().map(|v| Value::Box(Box::new(v))).collect(),
        Value::Ref(p) => {
            let v = p.with(|v| v.clone()).unwrap_or(Value::Moved);
            smaller(&v).into_iter().map(|v| Value::Ref(Place::new(v))).collect()
        }
        _ => Vec::new(),
    }
}

fn shorter(s: &str) -> Vec<String> {
    let chars: Vec<char> = s.chars().collect();
    let without = |i: usize| {
        chars.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, c)| *c).collect::<String>()
    };
    (0..chars.len()).map(without).collect()
}

struct Maker<'p> {
    program: &'p Program,
    state: u64,
}

impl Maker<'_> {
    fn next(&mut self) -> u64 {
        // SplitMix64.
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn int(&mut self, t: IntTy) -> i128 {
        let small = self.below(12) as i128;
        match self.below(10) {
            // Small numbers fit together, as an index and a length do.
            0..=5 => small,
            6 | 7 if t.signed() => -small,
            6 => small * 10,
            7 | 8 => {
                let near = self.below(3) as i128;
                if t.signed() && self.below(2) == 0 {
                    t.min() + near
                } else {
                    (t.max() as i128).wrapping_sub(near)
                }
            }
            _ => ops::wrap(((self.next() as u128) << 64 | self.next() as u128) as i128, t),
        }
    }

    fn char(&mut self) -> char {
        const ODD: [char; 8] = [' ', '0', 'Z', '\n', '"', 'é', '本', '🦀'];
        match self.below(4) {
            0 => ODD[self.below(ODD.len())],
            _ => (b'a' + self.below(4) as u8) as char,
        }
    }

    fn text(&mut self) -> String {
        let n = self.below(6);
        (0..n).map(|_| self.char()).collect()
    }

    fn list(&mut self, t: &Ty, depth: usize) -> Option<Vec<Value>> {
        let n = if depth >= DEEPEST { 0 } else { self.below(7) };
        let repeats = self.below(3) == 0;
        let mut vs: Vec<Value> = Vec::new();
        for _ in 0..n {
            // Equal items find mistakes that different ones do not.
            let v = if repeats && !vs.is_empty() && self.below(3) > 0 {
                snapshot(&vs[self.below(vs.len())])
            } else {
                self.value(t, depth + 1)?
            };
            vs.push(v);
        }
        if n == 0 {
            // An empty list must not hide that its items cannot be made.
            self.value(t, depth + 1).or((depth >= DEEPEST).then_some(Value::Moved))?;
        }
        // Many functions ask for sorted lists, which chance rarely gives.
        if let Ty::Int(t) = t
            && self.below(3) == 0
        {
            vs.sort_by(|a, b| match (a, b) {
                (Value::Int(a, _), Value::Int(b, _)) => ops::order(*a, *b, *t),
                _ => unreachable!(),
            });
        }
        Some(vs)
    }

    fn value(&mut self, ty: &Ty, depth: usize) -> Option<Value> {
        if depth > DEEPEST + 2 {
            return None;
        }
        Some(match ty {
            Ty::Int(t) => Value::Int(self.int(*t), *t),
            Ty::Float(_) => {
                const ODD: [f64; 6] = [0.0, -0.0, 1.0, f64::INFINITY, f64::NAN, 1e30];
                let v = match self.below(8) {
                    0 => ODD[self.below(ODD.len())],
                    _ => (self.below(4001) as f64 - 2000.0) / 8.0,
                };
                ops::float(v, ty)
            }
            Ty::Bool => Value::Bool(self.below(2) == 0),
            Ty::Char => Value::Char(self.char()),
            Ty::String => Value::String(self.text()),
            Ty::Tuple(ts) => {
                Value::Tuple(ts.iter().map(|t| self.value(t, depth + 1)).collect::<Option<_>>()?)
            }
            Ty::Array(t, n) if n.len().is_some_and(|n| n <= 64) => {
                let n = n.len().unwrap();
                Value::Array((0..n).map(|_| self.value(t, depth + 1)).collect::<Option<_>>()?)
            }
            Ty::Vec(t) => Value::Vec(self.list(t, depth)?),
            Ty::Box(t) if !matches!(**t, Ty::Dyn(..)) => {
                Value::Box(Box::new(self.value(t, depth + 1)?))
            }
            Ty::Ref(_, t) => match &**t {
                Ty::Str => Value::Str(self.text().as_str().into()),
                Ty::Slice(t) => Value::Ref(Place::new(Value::Vec(self.list(t, depth)?))),
                Ty::Dyn(..) => return None,
                t => Value::Ref(Place::new(self.value(t, depth + 1)?)),
            },
            Ty::Adt(id, _) => return self.adt(*id, depth),
            _ => return None,
        })
    }

    fn adt(&mut self, id: usize, depth: usize) -> Option<Value> {
        let adt = &self.program.adts[id];
        if adt.variants.is_empty() || adt.closed {
            return None;
        }
        // Most random structs break their invariants, so there are several attempts at each.
        let tries = if adt.invariant.is_some() { 30 } else { 1 };
        let mut last = None;
        for _ in 0..tries {
            let mut variant = self.below(adt.variants.len());
            let mut made = None;
            // At the deepest level, only some variants come to an end.
            for _ in 0..adt.variants.len() {
                let fields = &adt.variants[variant].fields;
                made = fields.iter().map(|(_, t)| self.value(t, depth + 1)).collect();
                if made.is_some() {
                    break;
                }
                variant = (variant + 1) % adt.variants.len();
            }
            let v = Value::Adt(id as u32, variant as u32, made?);
            let mut sink = std::io::sink();
            let mut vm = Vm::new(self.program, &mut sink, 1 << 28);
            vm.fuel = Some(FUEL);
            if vm.sound(&v) {
                return Some(v);
            }
            last = Some(v);
        }
        last
    }
}
