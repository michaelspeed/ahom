//! Runs a checked program directly. This is the reference for what programs mean: the native
//! backends are tested against it.

mod builtins;
mod contract;
mod generate;
mod glue;
mod ops;
mod value;

pub use generate::{Trial, try_function, try_test};

use ahom_check::tir::{
    Arm, Bind, Builtin, Example, Expr, ExprKind, Fn, FnId, LoopId, Pat, PatKind, Program, Stmt,
    TextPart, UnOp,
};
use ahom_check::ty::{IntTy, Ty};
use ahom_syntax::Span;
use ahom_syntax::ast::BinOp;
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;
use std::rc::Rc;
use value::{Place, Proj, Slot, Value, View};

/// What a program is told when it does something that only native code can.
pub const NATIVE: &str =
    "raw pointers, destructors and functions of C only work in native programs";

pub struct Panic {
    pub message: String,
    pub span: Span,
    /// Another place that has to do with it, and how.
    pub note: Option<(String, Span)>,
}

/// Runs one example or test.
pub fn run_example(
    program: &Program,
    example: &Example,
    out: &mut dyn Write,
    stack: usize,
) -> Result<(), Panic> {
    let mut vm = Vm::new(program, out, stack);
    let mut frame = vec![None; example.locals];
    let result = match (&example.clause, &example.body) {
        (Some(c), _) => vm.example(c, &example.name, &mut frame),
        (_, Some(e)) => match vm.eval(e, &mut frame) {
            Err(Flow::Return(_)) | Ok(_) => Ok(()),
            Err(e) => Err(e),
        },
        _ => Ok(()),
    };
    let _ = vm.out.flush();
    match result {
        Err(Flow::Panic(p)) => Err(p),
        _ => Ok(()),
    }
}

/// Returns the exit status.
pub fn run(program: &Program, out: &mut dyn Write, stack: usize) -> Result<u8, Panic> {
    run_for(program, out, &mut std::io::stderr(), stack, None)
}

/// Like `run`, but gives up after a number of calls and turns of loops.
pub fn run_for<'o>(
    program: &Program,
    out: &'o mut dyn Write,
    errors: &'o mut dyn Write,
    stack: usize,
    fuel: Option<u64>,
) -> Result<u8, Panic> {
    let mut vm = Vm::new(program, out, stack);
    vm.fuel = fuel;
    vm.errors = Some(errors);
    let result = vm.call(program.main, Vec::new(), Span::default());
    let _ = vm.out.flush();
    match result {
        Ok(Value::Int(v, _)) => Ok(v as u8),
        Ok(_) => Ok(0),
        Err(Flow::Panic(p)) => Err(p),
        Err(_) => unreachable!("loops and calls catch their own jumps"),
    }
}

enum Flow {
    Break(LoopId, Value),
    Continue(LoopId),
    Return(Value),
    Panic(Panic),
}

type Res<T = Value> = Result<T, Flow>;

struct Vm<'p, 'o> {
    program: &'p Program,
    out: &'o mut dyn Write,
    /// The standard error, if it is not that of this program.
    errors: Option<&'o mut dyn Write>,
    /// The lowest address that the stack may reach.
    floor: usize,
    /// What contracts need to know between calls.
    watch: contract::Watch,
    /// How many more calls and turns of loops may run, when that is limited.
    fuel: Option<u64>,
    /// The values of statics that were used already.
    statics: HashMap<usize, Slot>,
}

type Frame = Vec<Option<Slot>>;

fn panic<T>(message: impl Into<String>, span: Span) -> Res<T> {
    Err(Flow::Panic(Panic { message: message.into(), span, note: None }))
}

impl<'p, 'o> Vm<'p, 'o> {
    fn new(program: &'p Program, out: &'o mut dyn Write, stack: usize) -> Vm<'p, 'o> {
        let marker = 0u8;
        // Some room is kept for what runs between two checks.
        let floor = (&raw const marker as usize).saturating_sub(stack - (1 << 20));
        Vm {
            program,
            out,
            errors: None,
            floor,
            watch: Default::default(),
            fuel: None,
            statics: HashMap::new(),
        }
    }

    fn call(&mut self, f: FnId, args: Vec<Value>, span: Span) -> Res {
        self.room(span)?;
        let program = self.program;
        let def = &program.fns[f];
        if def.foreign.is_some() {
            return panic(NATIVE, span);
        }
        let outer = std::mem::replace(&mut self.watch.own, def.own);
        let watched = !def.contracts.is_empty() || def.own.is_some();
        let result = if watched && self.watch.quiet == 0 {
            self.call_watched(f, args, outer, span)
        } else {
            self.call_plain(def, args)
        };
        self.watch.own = outer;
        result
    }

    fn call_plain(&mut self, f: &Fn, args: Vec<Value>) -> Res {
        let mut frame: Frame = vec![None; f.body.locals];
        if !f.olds.is_empty() && self.watch.quiet == 0 {
            for (p, v) in f.params.iter().zip(&args) {
                self.bind(p, &Place::new(v.clone()), &mut frame, true)?;
            }
            self.fill_olds(&f.olds, &mut frame)?;
        }
        self.enter(&f.params, args, &f.body.expr, frame)
    }

    fn enter(&mut self, params: &[Pat], args: Vec<Value>, body: &Expr, mut frame: Frame) -> Res {
        for (p, v) in params.iter().zip(args) {
            let place = Place::new(v);
            self.bind(p, &place, &mut frame, true)?;
        }
        match self.eval(body, &mut frame) {
            Err(Flow::Return(v)) => Ok(v),
            r => r,
        }
    }

    /// Calls a function or closure, or what a reference or box to one leads to.
    fn call_value(&mut self, mut f: Value, args: Vec<Value>, span: Span) -> Res {
        loop {
            f = match f {
                Value::Fn(id) => return self.call(id, args, span),
                Value::Closure(id, kept) => {
                    self.room(span)?;
                    let program = self.program;
                    let code = &program.closures[id];
                    let mut frame: Frame = vec![None; code.locals.end];
                    for (local, slot) in kept.iter() {
                        frame[*local] = Some(slot.clone());
                    }
                    return self.enter(&code.params, args, &code.body, frame);
                }
                Value::Box(v) | Value::Dyn(v, _) => *v,
                Value::Moved => return panic("this value was already moved", span),
                v => self.look(&v, span)?,
            };
        }
    }

    /// Ends a run with made-up arguments that takes too long.
    fn burn(&mut self, span: Span) -> Res<()> {
        match &mut self.fuel {
            None => Ok(()),
            Some(0) => panic(generate::TOO_LONG, span),
            Some(left) => {
                *left -= 1;
                Ok(())
            }
        }
    }

    /// Stops a recursion before it fills the stack.
    fn room(&mut self, span: Span) -> Res<()> {
        self.burn(span)?;
        let marker = 0u8;
        if (&raw const marker as usize) < self.floor {
            return panic("the stack is full; this recursion is too deep", span);
        }
        Ok(())
    }

    fn read(&self, p: &Place, moves: bool, span: Span) -> Res {
        let v = p.with(|v| if moves { std::mem::replace(v, Value::Moved) } else { v.clone() });
        match v {
            Some(Value::Moved) => panic("this value was already moved", span),
            Some(v) => Ok(v),
            None => panic("this reference points to a value that is gone", span),
        }
    }

    fn eval(&mut self, e: &Expr, f: &mut Frame) -> Res {
        let span = e.span;
        Ok(match &e.kind {
            ExprKind::Int(v) => {
                let Ty::Int(t) = e.ty else { unreachable!() };
                Value::Int(*v, t)
            }
            ExprKind::Float(v) => ops::float(*v, &e.ty),
            ExprKind::Bool(b) => Value::Bool(*b),
            ExprKind::Char(c) => Value::Char(*c),
            ExprKind::Str(s) => Value::Str(s.as_str().into()),
            ExprKind::Text(parts) => {
                let mut out = String::new();
                for p in parts {
                    match p {
                        TextPart::Text(s) => out.push_str(s),
                        TextPart::Value { expr, debug } => {
                            let v = self.eval(expr, f)?;
                            if small(&expr.ty)
                                && let Value::Float(v) = self.look(&v, expr.span)?
                            {
                                out.push_str(&format!("{:?}", v as f32));
                                continue;
                            }
                            self.text(&v, *debug, &mut out, expr.span)?;
                        }
                    }
                }
                Value::String(out)
            }
            ExprKind::Const(id, _) => {
                let body = &self.program.consts[*id];
                self.eval(&body.expr, &mut vec![None; body.locals])?
            }
            ExprKind::Static(id) => {
                let root = match self.statics.get(id) {
                    Some(slot) => slot.clone(),
                    None => {
                        let body = &self.program.consts[*id];
                        let v = self.eval(&body.expr, &mut vec![None; body.locals])?;
                        let slot = Rc::new(RefCell::new(v));
                        self.statics.insert(*id, slot.clone());
                        slot
                    }
                };
                Value::Ref(Place { root, path: Vec::new(), view: None })
            }
            ExprKind::Tuple(es) => Value::Tuple(self.all(es, f)?),
            ExprKind::Array(es) => Value::Array(self.all(es, f)?),
            ExprKind::Param(_) => unreachable!("numbers have replaced them"),
            ExprKind::Repeat(of) => {
                let v = self.eval(of, f)?;
                Value::Array(vec![v; e.ty.len().unwrap() as usize])
            }
            ExprKind::Adt { adt, .. } if self.program.adts[*adt].destructor.is_some() => {
                return panic(NATIVE, span);
            }
            ExprKind::Adt { adt, variant, fields, base } => {
                let n = self.program.adts[*adt].variants[*variant].fields.len();
                let mut out = vec![Value::Moved; n];
                for (i, e) in fields {
                    out[*i] = self.eval(e, f)?;
                }
                if let Some(b) = base {
                    let p = self.place(&b.expr, f)?;
                    for (i, _, moves) in &b.fields {
                        out[*i] = self.read(&p.then(Proj::Field(*i)), *moves, span)?;
                    }
                }
                self.created(Value::Adt(*adt as u32, *variant as u32, out), *adt, span)?
            }
            ExprKind::Unary(op, e) => {
                let v = self.eval(e, f)?;
                match (op, v) {
                    (UnOp::Not, Value::Bool(b)) => Value::Bool(!b),
                    (UnOp::Not, Value::Int(v, t)) => Value::Int(ops::wrap(!v, t), t),
                    (UnOp::Neg, Value::Float(v)) => Value::Float(-v),
                    (UnOp::Neg, Value::Int(v, t)) => match ops::int(BinOp::Sub, 0, v, t) {
                        Some(v) => Value::Int(v, t),
                        None => {
                            return panic(format!("`-` overflows `{}`", t.name()), span);
                        }
                    },
                    _ => unreachable!(),
                }
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies), a, b) => {
                match (op, self.eval(a, f)?.bool()) {
                    (BinOp::And, false) => Value::Bool(false),
                    (BinOp::Or, true) | (BinOp::Implies, false) => Value::Bool(true),
                    _ => self.eval(b, f)?,
                }
            }
            ExprKind::Binary(op, a, b) => {
                let a = self.eval(a, f)?;
                let b = self.eval(b, f)?;
                if op.is_comparison() {
                    return Ok(Value::Bool(self.compare(*op, &a, &b, span)?));
                }
                self.arith(*op, a, b, &e.ty, span)?
            }
            ExprKind::Assign(op, place, value) => {
                let mut v = self.eval(value, f)?;
                let p = self.place(place, f)?;
                if let Some(op) = op {
                    let old = self.read(&p, false, span)?;
                    v = self.arith(*op, old, v, &place.ty, span)?;
                }
                match p.set(v) {
                    Some(_) => Value::unit(),
                    None => return panic("this reference points to a value that is gone", span),
                }
            }
            ExprKind::Range { lo, hi, inclusive } => {
                let mut end = |e: &Option<Box<Expr>>| -> Res<Option<(i128, IntTy)>> {
                    Ok(match e {
                        Some(e) => match self.eval(e, f)? {
                            Value::Int(v, t) => Some((v, t)),
                            _ => unreachable!(),
                        },
                        None => None,
                    })
                };
                let lo = end(lo)?;
                let hi = end(hi)?;
                Value::Range(Rc::new((lo, hi, *inclusive)))
            }
            ExprKind::Cast(inner) if matches!(e.ty, Ty::Ptr(..)) => {
                self.eval(inner, f)?;
                return panic(NATIVE, span);
            }
            ExprKind::Cast(inner) => {
                let v = self.eval(inner, f)?;
                match ops::cast(&v, &e.ty) {
                    Some(v) => v,
                    None => {
                        let mut s = String::new();
                        self.text(&v, false, &mut s, span)?;
                        let ty = match &e.ty {
                            Ty::Int(t) => t.name(),
                            _ => "char",
                        };
                        return panic(format!("`{s}` does not fit in `{ty}`"), span);
                    }
                }
            }
            ExprKind::Builtin(b, _) if b.only_native() => return panic(NATIVE, span),
            ExprKind::Call(id, _, args) => {
                let args = self.all(args, f)?;
                self.call(*id, args, span)?
            }
            ExprKind::FnValue(id, _) => Value::Fn(*id),
            ExprKind::CallValue(callee, args) => {
                let args = self.all(args, f)?;
                let callee = self.eval(callee, f)?;
                self.call_value(callee, args, span)?
            }
            ExprKind::CallDyn(slot, args) => {
                let mut args = self.all(args, f)?;
                let Value::Ref(p) = &mut args[0] else { unreachable!() };
                let Some(View::Dyn(table)) = p.view.take() else { unreachable!() };
                self.call(self.program.tables[table][*slot], args, span)?
            }
            ExprKind::Closure { id, captures, .. } => {
                let mut kept = Vec::new();
                for c in captures {
                    let Some(slot) = f[c.local].clone() else {
                        return panic("this value was already moved", c.span);
                    };
                    let slot = match c.how {
                        Bind::Ref(_) => slot,
                        how => {
                            let p = Place { root: slot, path: Vec::new(), view: None };
                            Rc::new(RefCell::new(self.read(&p, how == Bind::Move, c.span)?))
                        }
                    };
                    kept.push((c.local, slot));
                }
                Value::Closure(*id, Rc::new(kept))
            }
            ExprKind::ToDyn(e, table) => match self.eval(e, f)? {
                Value::Ref(p) => Value::Ref(Place { view: Some(View::Dyn(*table)), ..p }),
                v => Value::Dyn(Box::new(v), *table),
            },
            ExprKind::Builtin(b, args) => {
                let args = self.all(args, f)?;
                self.builtin(*b, args, &e.ty, span)?
            }
            ExprKind::Local(_)
            | ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Slice(..)
            | ExprKind::Deref(_) => {
                let p = self.place(e, f)?;
                self.read(&p, e.moves, span)?
            }
            ExprKind::Ref(_, inner) => {
                let p = self.place(inner, f)?;
                // Text is handed around by value.
                if inner.ty == Ty::Str {
                    return self.read(&p, false, span);
                }
                match p.with(|v| matches!(v, Value::Moved)) {
                    Some(false) => Value::Ref(p),
                    Some(true) => return panic("this value was already moved", span),
                    None if p.view.is_some() => Value::Ref(p),
                    None => return panic("this reference points to a value that is gone", span),
                }
            }
            ExprKind::Unsize(e) => match self.eval(e, f)? {
                Value::Ref(p) => {
                    let text = p.with(|v| match v {
                        Value::String(s) => Some(Value::Str(s.as_str().into())),
                        _ => None,
                    });
                    match text.flatten() {
                        Some(s) => s,
                        None => Value::Ref(p),
                    }
                }
                v => v,
            },
            ExprKind::Block(stmts, tail) => {
                for s in stmts {
                    self.stmt(s, f)?;
                }
                match tail {
                    Some(e) => self.eval(e, f)?,
                    None => Value::unit(),
                }
            }
            ExprKind::Let(pat, e) => {
                let p = self.place(e, f)?;
                let hit = self.matches(pat, &p, span)?;
                if hit {
                    self.bind(pat, &p, f, true)?;
                }
                Value::Bool(hit)
            }
            ExprKind::If(c, a, b) => {
                if self.eval(c, f)?.bool() {
                    let v = self.eval(a, f)?;
                    if b.is_some() { v } else { Value::unit() }
                } else if let Some(b) = b {
                    self.eval(b, f)?
                } else {
                    Value::unit()
                }
            }
            ExprKind::Match(subject, arms) => {
                let p = self.place(subject, f)?;
                match self.arm(arms, &p, f, span)? {
                    Some(body) => self.eval(body, f)?,
                    None => return panic("no arm matches", span),
                }
            }
            ExprKind::Loop(id, body) => loop {
                if let Some(v) = self.turn(*id, body, f)? {
                    break v;
                }
            },
            ExprKind::While(id, cond, body) => {
                while self.eval(cond, f)?.bool() {
                    if self.turn(*id, body, f)?.is_some() {
                        break;
                    }
                }
                Value::unit()
            }
            ExprKind::For { id, pat, iter, body } => {
                self.for_loop(*id, pat, iter, body, f)?;
                Value::unit()
            }
            ExprKind::LoopStart(last) => {
                f[*last] = None;
                Value::unit()
            }
            ExprKind::LoopCheck(c) => {
                if self.watch.quiet == 0 {
                    self.loop_check(c, f)?;
                }
                Value::unit()
            }
            ExprKind::Assert(c) => {
                if !self.eval(&c.expr, f)?.bool() {
                    let shown = self.shown(c, f);
                    let message = match &c.refined {
                        Some((alias, _)) => {
                            let needed = c.text.rsplit("` where `").next().unwrap();
                            format!("this value is not a `{alias}`, which needs `{needed}`{shown}")
                        }
                        None => format!("assertion failed: {}{shown}", c.text),
                    };
                    return panic(message, span);
                }
                Value::unit()
            }
            ExprKind::Break(id, v) => {
                let v = match v {
                    Some(v) => self.eval(v, f)?,
                    None => Value::unit(),
                };
                return Err(Flow::Break(*id, v));
            }
            ExprKind::Continue(id) => return Err(Flow::Continue(*id)),
            ExprKind::Return(v) => {
                let v = match v {
                    Some(v) => self.eval(v, f)?,
                    None => Value::unit(),
                };
                return Err(Flow::Return(v));
            }
            ExprKind::Error => unreachable!("programs with errors do not run"),
        })
    }

    fn all(&mut self, es: &[Expr], f: &mut Frame) -> Res<Vec<Value>> {
        es.iter().map(|e| self.eval(e, f)).collect()
    }

    /// The items of the list that a reference points to.
    fn whole(&self, v: &Value, span: Span) -> Res<Vec<Value>> {
        match self.look(v, span)? {
            Value::Vec(vs) | Value::Array(vs) => Ok(vs),
            _ => panic("this value was already moved", span),
        }
    }

    fn arith(&self, op: BinOp, a: Value, b: Value, ty: &Ty, span: Span) -> Res {
        Ok(match (a, b) {
            (Value::Bool(a), Value::Bool(b)) => Value::Bool(match op {
                BinOp::BitAnd => a & b,
                BinOp::BitOr => a | b,
                _ => a ^ b,
            }),
            (Value::Float(a), Value::Float(b)) => ops::float(
                match op {
                    BinOp::Add => a + b,
                    BinOp::Sub => a - b,
                    BinOp::Mul => a * b,
                    BinOp::Div => a / b,
                    _ => a % b,
                },
                ty,
            ),
            (Value::Int(a, t), Value::Int(b, bt)) => {
                // A huge shift by a `u128` must not look negative.
                let b = if bt == IntTy::U128 && b < 0 && t != bt { i128::MAX } else { b };
                match ops::int(op, a, b, t) {
                    Some(v) => Value::Int(v, t),
                    None if matches!(op, BinOp::Div | BinOp::Rem) && b == 0 => {
                        return panic("division by zero", span);
                    }
                    None => {
                        return panic(format!("`{}` overflows `{}`", op.text(), t.name()), span);
                    }
                }
            }
            _ => unreachable!(),
        })
    }

    fn stmt(&mut self, s: &Stmt, f: &mut Frame) -> Res<()> {
        match s {
            Stmt::Expr(e) if e.kind.is_place() && !e.moves => {
                self.place(e, f)?;
            }
            Stmt::Expr(e) => {
                self.eval(e, f)?;
            }
            Stmt::Defer(..) | Stmt::RunDefers(_) => unreachable!("gone after checking"),
            Stmt::Declare { local, .. } => {
                f[*local] = Some(Rc::new(RefCell::new(Value::Moved)));
            }
            Stmt::Let { pat, init, els } => {
                let p = self.place(init, f)?;
                if let Some(els) = els
                    && !self.matches(pat, &p, init.span)?
                {
                    self.eval(els, f)?;
                    return Ok(());
                }
                self.bind(pat, &p, f, true)?;
            }
        }
        Ok(())
    }

    /// Runs a loop's body once. A value means that the loop is over.
    fn turn(&mut self, id: LoopId, body: &Expr, f: &mut Frame) -> Res<Option<Value>> {
        self.burn(body.span)?;
        match self.eval(body, f) {
            Ok(_) => Ok(None),
            Err(Flow::Continue(at)) if at == id => Ok(None),
            Err(Flow::Break(at, v)) if at == id => Ok(Some(v)),
            Err(other) => Err(other),
        }
    }

    fn for_loop(
        &mut self,
        id: LoopId,
        pat: &Pat,
        iter: &Expr,
        body: &Expr,
        f: &mut Frame,
    ) -> Res<()> {
        let source = self.eval(iter, f)?;
        self.walk(source, iter.span, &mut |s, v| {
            s.bind(pat, &Place::new(v), f, true)?;
            Ok(s.turn(id, body, f)?.is_some())
        })
    }

    /// Hands out each item until `turn` gives `true`.
    fn walk(
        &mut self,
        source: Value,
        span: Span,
        turn: &mut dyn FnMut(&mut Self, Value) -> Res<bool>,
    ) -> Res<()> {
        match source {
            Value::Range(r) => {
                let (lo, t) = r.0.expect("checked to have a start");
                let mut at = lo;
                loop {
                    if let Some((hi, _)) = r.1 {
                        let order = ops::order(at, hi, t);
                        if order.is_gt() || order.is_eq() && !r.2 {
                            return Ok(());
                        }
                    }
                    if turn(self, Value::Int(at, t))? {
                        return Ok(());
                    }
                    match ops::int(BinOp::Add, at, 1, t) {
                        Some(next) => at = next,
                        // `0..=u8::MAX` ends after its last value.
                        None if r.1.is_some() => return Ok(()),
                        None => {
                            return panic(format!("this range overflows `{}`", t.name()), span);
                        }
                    }
                }
            }
            Value::Iter(vs) => return self.walk(Value::Vec(vs.into()), span, turn),
            Value::Array(vs) | Value::Vec(vs) => {
                for v in vs {
                    if turn(self, v)? {
                        break;
                    }
                }
            }
            Value::Ref(p) => {
                let (start, len) = p.items().unwrap_or((0, 0));
                let whole = Place { view: None, ..p };
                for i in start..start + len {
                    if turn(self, Value::Ref(whole.then(Proj::Index(i))))? {
                        break;
                    }
                }
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    /// The place that an expression names, or a new one that holds its value.
    fn place(&mut self, e: &Expr, f: &mut Frame) -> Res<Place> {
        let span = e.span;
        Ok(match &e.kind {
            ExprKind::Local(id) => match &f[*id] {
                Some(slot) => Place { root: slot.clone(), path: Vec::new(), view: None },
                None => return panic("this value was already moved", span),
            },
            ExprKind::Field(inner, i) => self.place(inner, f)?.then(Proj::Field(*i)),
            ExprKind::Deref(inner) => {
                let p = self.place(inner, f)?;
                if matches!(inner.ty, Ty::Box(_)) {
                    let table = p.with(|v| match v {
                        Value::Dyn(_, t) => Some(View::Dyn(*t)),
                        _ => None,
                    });
                    return Ok(Place { view: table.flatten(), ..p.then(Proj::Unbox) });
                }
                match self.read(&p, false, span)? {
                    Value::Ref(target) => target,
                    text @ Value::Str(_) => Place::new(text),
                    _ => unreachable!(),
                }
            }
            ExprKind::Index(base, i) => {
                let p = self.place(base, f)?;
                let Value::Int(i, _) = self.eval(i, f)? else { unreachable!() };
                let Some((start, len)) = p.items() else {
                    return panic("this value was already moved", span);
                };
                if i as u64 >= len as u64 {
                    return panic(format!("index {i} is out of bounds; the length is {len}"), span);
                }
                Place { view: None, ..p }.then(Proj::Index(start + i as usize))
            }
            ExprKind::Slice(base, range) => {
                let p = self.place(base, f)?;
                let Value::Range(r) = self.eval(range, f)? else { unreachable!() };
                let text = p.with(|v| match v {
                    Value::String(s) => Some(Rc::from(s.as_str())),
                    Value::Str(s) => Some(s.clone()),
                    _ => None,
                });
                let text: Option<Rc<str>> = text.flatten();
                let (start, len) = match &text {
                    Some(s) => (0, s.len()),
                    None => match p.items() {
                        Some(x) => x,
                        None => return panic("this value was already moved", span),
                    },
                };
                let lo = r.0.map_or(0, |v| v.0) as u64 as usize;
                let hi = match r.1 {
                    Some((v, _)) if r.2 => (v as u64 as usize).saturating_add(1),
                    Some((v, _)) => v as u64 as usize,
                    None => len,
                };
                if lo > hi || hi > len {
                    let message = format!("range {lo}..{hi} is out of bounds; the length is {len}");
                    return panic(message, span);
                }
                match text {
                    Some(s) => match s.get(lo..hi) {
                        Some(part) => Place::new(Value::Str(part.into())),
                        None => {
                            let at = if s.is_char_boundary(lo) { hi } else { lo };
                            return panic(format!("byte {at} is inside a character"), span);
                        }
                    },
                    None => Place { view: Some(View::Part(start + lo, hi - lo)), ..p },
                }
            }
            _ => Place::new(self.eval(e, f)?),
        })
    }

    // Patterns

    fn arm<'e>(
        &mut self,
        arms: &'e [Arm],
        p: &Place,
        f: &mut Frame,
        span: Span,
    ) -> Res<Option<&'e Expr>> {
        for a in arms {
            if !self.matches(&a.pat, p, span)? {
                continue;
            }
            if let Some(g) = &a.guard {
                // Nothing is moved until the guard agrees.
                self.bind(&a.pat, p, f, false)?;
                if !self.eval(g, f)?.bool() {
                    continue;
                }
            }
            self.bind(&a.pat, p, f, true)?;
            return Ok(Some(&a.body));
        }
        Ok(None)
    }

    /// Where a reference that is stored in `p` leads.
    fn target(&self, p: &Place, span: Span) -> Res<Place> {
        match self.read(p, false, span)? {
            Value::Ref(t) => Ok(t),
            v => Ok(Place::new(v)),
        }
    }

    fn matches(&mut self, pat: &Pat, p: &Place, span: Span) -> Res<bool> {
        let gone = "this value was already moved";
        Ok(match &pat.kind {
            PatKind::Wild | PatKind::Bind(_, _, None) => true,
            PatKind::Bind(_, _, Some(sub)) => self.matches(sub, p, span)?,
            PatKind::Lit(l) => {
                let l = ops::lit(l, &pat.ty);
                let v = self.read(p, false, span)?;
                self.compare(BinOp::Eq, &v, &l, span)?
            }
            PatKind::Range(a, b, inclusive) => {
                let (a, b) = (ops::lit(a, &pat.ty), ops::lit(b, &pat.ty));
                let last = if *inclusive { BinOp::Le } else { BinOp::Lt };
                let v = self.read(p, false, span)?;
                self.compare(BinOp::Ge, &v, &a, span)? && self.compare(last, &v, &b, span)?
            }
            PatKind::Deref(sub) => {
                let t = self.target(p, span)?;
                self.matches(sub, &t, span)?
            }
            PatKind::Tuple(ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    if !self.matches(sub, &p.then(Proj::Field(i)), span)? {
                        return Ok(false);
                    }
                }
                true
            }
            PatKind::Variant(_, variant, ps) => {
                let found = p.with(|v| match v {
                    Value::Adt(_, v, _) => Some(*v as usize),
                    _ => None,
                });
                match found.flatten() {
                    None => return panic(gone, span),
                    Some(v) if v != *variant => return Ok(false),
                    _ => {}
                }
                for (i, sub) in ps.iter().enumerate() {
                    if !self.matches(sub, &p.then(Proj::Field(i)), span)? {
                        return Ok(false);
                    }
                }
                true
            }
            PatKind::Slice(front, back) => {
                let Some((start, len)) = p.items() else { return panic(gone, span) };
                let after = back.as_ref().map_or(0, |(_, b)| b.len());
                if len < front.len() + after || back.is_none() && len != front.len() {
                    return Ok(false);
                }
                for (i, sub) in slice_parts(front, back, len) {
                    let item = Place { view: None, ..p.clone() }.then(Proj::Index(start + i));
                    if !self.matches(sub, &item, span)? {
                        return Ok(false);
                    }
                }
                true
            }
            PatKind::Or(ps) => {
                for sub in ps {
                    if self.matches(sub, p, span)? {
                        return Ok(true);
                    }
                }
                false
            }
        })
    }

    /// Binds the names of a pattern that matches. Without `take`, moved values are only copied.
    fn bind(&mut self, pat: &Pat, p: &Place, f: &mut Frame, take: bool) -> Res<()> {
        match &pat.kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range(..) => {}
            PatKind::Bind(id, how, sub) => {
                if let Some(sub) = sub {
                    self.bind(sub, p, f, take)?;
                }
                let v = match how {
                    Bind::Copy => self.read(p, false, pat.span)?,
                    Bind::Move => self.read(p, take, pat.span)?,
                    Bind::Ref(_) if pat.ty == Ty::Str => self.read(p, false, pat.span)?,
                    Bind::Ref(_) => Value::Ref(p.clone()),
                };
                f[*id] = Some(Rc::new(RefCell::new(v)));
            }
            PatKind::Deref(sub) => {
                let t = self.target(p, pat.span)?;
                self.bind(sub, &t, f, take)?;
            }
            PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    self.bind(sub, &p.then(Proj::Field(i)), f, take)?;
                }
            }
            PatKind::Slice(front, back) => {
                let Some((start, len)) = p.items() else {
                    return panic("this value was already moved", pat.span);
                };
                for (i, sub) in slice_parts(front, back, len) {
                    let item = Place { view: None, ..p.clone() }.then(Proj::Index(start + i));
                    self.bind(sub, &item, f, take)?;
                }
                if let Some((Some(middle), b)) = back {
                    let view = Some(View::Part(start + front.len(), len - front.len() - b.len()));
                    self.bind(middle, &Place { view, ..p.clone() }, f, take)?;
                }
            }
            PatKind::Or(ps) => {
                for sub in ps {
                    if self.matches(sub, p, pat.span)? {
                        return self.bind(sub, p, f, take);
                    }
                }
            }
        }
        Ok(())
    }

    fn builtin(&mut self, b: Builtin, mut args: Vec<Value>, ty: &Ty, span: Span) -> Res {
        match b {
            Builtin::Eprint => {
                // Nobody is left to hear about it if this fails.
                let _ = self.out.flush();
                let text = args[0].str();
                let _ = match &mut self.errors {
                    Some(e) => write!(e, "{text}"),
                    None => write!(std::io::stderr(), "{text}"),
                };
                Ok(Value::unit())
            }
            Builtin::Print => {
                // Like a closed pipe in other languages, a failed write ends the program.
                if write!(self.out, "{}", args[0].str()).is_err() {
                    return panic("cannot write to standard output", span);
                }
                Ok(Value::unit())
            }
            Builtin::Panic => panic(args[0].str(), span),
            Builtin::ForAll | Builtin::Exists => {
                let f = args.remove(1);
                Ok(Value::Bool(self.quantify(b == Builtin::ForAll, args.remove(0), f, span)?))
            }
            Builtin::Clone => {
                let v = self.look(&args[0], span)?;
                self.clone_value(&v, span)
            }
            Builtin::ToString => {
                let mut out = String::new();
                self.text(&args[0], false, &mut out, span)?;
                Ok(Value::String(out))
            }
            Builtin::Cmp => {
                let Ty::Adt(ordering, _) = ty else { unreachable!() };
                // Floats without an order count as equal, as they do when sorting.
                let o = self.order(&args[0], &args[1], false, span)?;
                let variant = o.map_or(1, |o| o as i32 + 1);
                Ok(Value::Adt(*ordering as u32, variant as u32, Vec::new()))
            }
            Builtin::Has => {
                for v in &self.whole(&args[0], span)? {
                    if self.compare(BinOp::Eq, v, &args[1], span)? {
                        return Ok(Value::Bool(true));
                    }
                }
                Ok(Value::Bool(false))
            }
            Builtin::ToVec => {
                let vs = self.whole(&args[0], span)?;
                let vs = vs.iter().map(|v| self.clone_value(v, span)).collect::<Res<_>>()?;
                Ok(Value::Vec(vs))
            }
            Builtin::Sort => {
                let vs = self.whole(&args[0], span)?;
                let vs = self.sort(vs, span)?;
                let Value::Ref(p) = args.remove(0) else { unreachable!() };
                p.list(|old| old.clone_from_slice(&vs));
                Ok(Value::unit())
            }
            _ => builtins::call(b, args, ty)
                .map_err(|message| Flow::Panic(Panic { message, span, note: None })),
        }
    }
}

type Back = Option<(Option<Box<Pat>>, Vec<Pat>)>;

/// The patterns for single items, each with the item's position.
fn slice_parts<'p>(
    front: &'p [Pat],
    back: &'p Back,
    len: usize,
) -> impl Iterator<Item = (usize, &'p Pat)> {
    let b: &[Pat] = back.as_ref().map_or(&[], |(_, b)| b);
    front.iter().enumerate().chain(b.iter().enumerate().map(move |(i, p)| (len - b.len() + i, p)))
}

/// Whether a type is `f32`, whose values need fewer digits.
fn small(ty: &Ty) -> bool {
    match ty {
        Ty::Float(32) => true,
        Ty::Ref(_, t) => small(t),
        _ => false,
    }
}
