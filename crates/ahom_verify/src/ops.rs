//! Operators, conversions and built-in functions.

use crate::exec::{Exec, Problem, Res, stop};
use crate::smt::{Term, add, and, as_num, eq, implies, ite, less, no, not, num, or, sub, t, yes};
use crate::value::*;
use ahom_check::tir::{BinOp, Builtin as B, Expr, Lit, UnOp};
use ahom_check::ty::{Cap, IntTy, Ty};
use ahom_syntax::Span;

fn size(ty: &Ty) -> &'static str {
    if *ty == Ty::Float(32) { "8 24" } else { "11 53" }
}

/// The largest shift is below this.
const BITS: usize = 128;

impl<'a> Exec<'a> {
    pub fn float(&self, v: f64, ty: &Ty) -> Term {
        t(match ty {
            Ty::Float(32) => format!("((_ to_fp 8 24) #x{:08x})", (v as f32).to_bits()),
            _ => format!("((_ to_fp 11 53) #x{:016x})", v.to_bits()),
        })
    }

    pub fn lit(&mut self, l: &Lit, ty: &Ty, span: Span) -> Res {
        let of = bare(ty).clone();
        Ok(match l {
            Lit::Int(v) => match of {
                Ty::Int(IntTy::U128) => Val::T(t((*v as u128).to_string()), of),
                _ => Val::T(num(*v), of),
            },
            Lit::Float(v) => Val::T(self.float(*v, &of), of),
            Lit::Bool(b) => Val::T(if *b { yes() } else { no() }, Ty::Bool),
            Lit::Char(c) => Val::T(num(*c as i128), Ty::Char),
            Lit::Str(s) => self.literal(s, span)?,
        })
    }

    pub fn unary(&mut self, st: &mut State, op: UnOp, v: &Val, ty: &Ty, span: Span) -> Res {
        let x = self.int(v, span)?;
        let r = match (op, ty) {
            (UnOp::Not, Ty::Bool) => not(&x),
            // All bits change, which is `-x - 1`.
            (UnOp::Not, Ty::Int(i)) if i.signed() => sub(&num(-1), &x),
            (UnOp::Not, Ty::Int(i)) => sub(&t(i.max().to_string()), &x),
            (UnOp::Neg, Ty::Float(_)) => t(format!("(fp.neg {x})")),
            (UnOp::Neg, Ty::Int(i)) => {
                let r = sub(&num(0), &x);
                let fits = self.fits(&r, *i);
                let message = format!("`-` may overflow `{}`", i.name());
                self.check(st, &fits, Problem::new(span, message));
                r
            }
            _ => return stop(span, "this operator"),
        };
        Ok(Val::T(r, ty.clone()))
    }

    /// The value of 2 to the power of something from 0 to 127.
    fn power(&mut self, n: &Term) -> Term {
        if let Some(n) = as_num(n)
            && (0..BITS as i128).contains(&n)
        {
            return t((1u128 << n).to_string());
        }
        if self.declare("power") {
            let mut body = "1".to_string();
            for i in 1..BITS {
                body = format!("(ite (= n {i}) {} {body})", 1u128 << i);
            }
            self.send(&format!("(define-fun power ((n Int)) Int {body})"));
        }
        t(format!("(power {n})"))
    }

    /// The result of an operator on whole numbers, and what it needs besides fitting its type.
    fn result(&mut self, st: &State, op: BinOp, a: &Term, b: &Term, ty: IntTy) -> (Term, Term) {
        // Division rounds towards zero, which differs from the solver's for numbers below zero.
        let divided = |name: &str| {
            let plain = t(format!("({name} {a} {b})"));
            if !ty.signed() {
                return plain;
            }
            ite(&less(&num(0), a, true), &plain, &t(format!("(- ({name} (- {a}) {b}))")))
        };
        let nonzero = not(&eq(b, &num(0)));
        match op {
            BinOp::Add => (add(a, b), yes()),
            BinOp::Sub => (sub(a, b), yes()),
            BinOp::Mul => match (as_num(a), as_num(b)) {
                (Some(x), Some(y)) if x.checked_mul(y).is_some() => (num(x * y), yes()),
                (Some(1), _) => (b.clone(), yes()),
                (_, Some(1)) => (a.clone(), yes()),
                _ => (t(format!("(* {a} {b})")), yes()),
            },
            BinOp::Div => (divided("div"), nonzero),
            BinOp::Rem => (divided("mod"), nonzero),
            BinOp::Shl | BinOp::Shr => {
                let bits = num(ty.bits() as i128);
                let small = and([less(&num(0), b, true), less(b, &bits, false)]);
                let p = self.power(b);
                let name = if op == BinOp::Shl { "*" } else { "div" };
                (t(format!("({name} {a} {p})")), small)
            }
            _ => (self.bits(st, op, a, b, ty), yes()),
        }
    }

    fn bits(&mut self, st: &State, op: BinOp, a: &Term, b: &Term, ty: IntTy) -> Term {
        // `x & 0b111` keeps the rest of a division, for any `x`.
        if op == BinOp::BitAnd {
            for (x, mask) in [(a, b), (b, a)] {
                if let Some(m) = as_num(mask).filter(|m| *m >= 0 && *m < i128::MAX)
                    && (m + 1).count_ones() == 1
                {
                    return t(format!("(mod {x} {})", m + 1));
                }
            }
        }
        if let (Some(a), Some(b)) = (as_num(a), as_num(b)) {
            return num(match op {
                BinOp::BitAnd => a & b,
                BinOp::BitOr => a | b,
                _ => a ^ b,
            });
        }
        // The solver is slow when it has to look at single bits, so it only learns these facts.
        let (a, b) = if a < b { (a, b) } else { (b, a) };
        if self.declare("bits_and") {
            self.send("(declare-fun bits_and (Int Int) Int)");
        }
        let both = t(format!("(bits_and {a} {b})"));
        let zero = num(0);
        let mut facts = Vec::new();
        for x in [a, b] {
            let within = and([less(&zero, &both, true), less(&both, x, true)]);
            facts.push(implies(&less(&zero, x, true), &within));
        }
        if ty.signed() {
            let below = and([
                less(&num(ty.min()), &both, true),
                less(&both, a, true),
                less(&both, b, true),
            ]);
            let negative = and([less(a, &zero, false), less(b, &zero, false)]);
            facts.push(implies(&negative, &below));
        }
        self.assume(st, &and(facts));
        match op {
            BinOp::BitAnd => both,
            BinOp::BitOr => sub(&add(a, b), &both),
            _ => sub(&sub(&add(a, b), &both), &both),
        }
    }

    /// The number in the type that has the same low bits.
    fn wrapped(&mut self, x: &Term, ty: IntTy) -> Term {
        let n = ty.bits();
        let whole = if n == 128 { u128::MAX.to_string() } else { ((1u128 << n) - 1).to_string() };
        let whole = format!("(+ {whole} 1)");
        if !ty.signed() {
            return t(format!("(mod {x} {whole})"));
        }
        let half = (1u128 << (n - 1)).to_string();
        t(format!("(- (mod (+ {x} {half}) {whole}) {half})"))
    }

    pub fn arith(
        &mut self,
        st: &mut State,
        op: BinOp,
        a: &Val,
        b: &Val,
        tys: (&Ty, &Ty),
        span: Span,
    ) -> Res {
        let (a, b) = (self.int(a, span)?, self.int(b, span)?);
        let ty = tys.0.clone();
        let r = match &ty {
            Ty::Bool => match op {
                BinOp::BitAnd => and([a, b]),
                BinOp::BitOr => or([a, b]),
                _ => not(&eq(&a, &b)),
            },
            Ty::Float(_) => {
                let name = match op {
                    BinOp::Add => "fp.add RNE",
                    BinOp::Sub => "fp.sub RNE",
                    BinOp::Mul => "fp.mul RNE",
                    BinOp::Div => "fp.div RNE",
                    _ => {
                        // The solver rounds the quotient in another way.
                        let sort = self.sort(&ty, span)?;
                        return Ok(Val::T(self.unknown(&sort), ty));
                    }
                };
                t(format!("({name} {a} {b})"))
            }
            Ty::Int(i) => {
                let (r, needs) = self.result(st, op, &a, &b, *i);
                let r = self.named(r, "Int");
                if matches!(op, BinOp::Div | BinOp::Rem) {
                    self.check(st, &needs, Problem::new(span, "this may divide by zero"));
                    if !i.signed() {
                        return Ok(Val::T(r, ty));
                    }
                    let message = format!("`{}` may overflow `{}`", op.text(), i.name());
                    let bad = and([eq(&a, &num(i.min())), eq(&b, &num(-1))]);
                    self.check(st, &not(&bad), Problem::new(span, message));
                    return Ok(Val::T(r, ty));
                }
                let fits = match op {
                    // These cannot leave the type.
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => yes(),
                    _ => and([needs, self.fits(&r, *i)]),
                };
                let message = format!("`{}` may overflow `{}`", op.text(), i.name());
                self.check(st, &fits, Problem::new(span, message));
                r
            }
            _ => return stop(span, "this operator"),
        };
        Ok(Val::T(r, ty))
    }

    pub fn compare(
        &mut self,
        st: &mut State,
        op: BinOp,
        a: &Val,
        b: &Val,
        ty: &Ty,
        span: Span,
    ) -> Res<Term> {
        match op {
            BinOp::Eq => self.same(st, a, b, ty, true, span),
            BinOp::Ne => Ok(not(&self.same(st, a, b, ty, true, span)?)),
            BinOp::Lt => self.less(st, a, b, ty, false, span),
            BinOp::Le => self.less(st, a, b, ty, true, span),
            BinOp::Gt => self.less(st, b, a, ty, false, span),
            _ => self.less(st, b, a, ty, true, span),
        }
    }

    fn less(
        &mut self,
        st: &mut State,
        a: &Val,
        b: &Val,
        ty: &Ty,
        or_equal: bool,
        span: Span,
    ) -> Res<Term> {
        let known = |s: &mut Self, st: &State, v: &Val| match v {
            Val::Ref(p) => s.read(st, p, span),
            v => Ok(v.clone()),
        };
        let (a, b) = (known(self, st, a)?, known(self, st, b)?);
        let ty = bare(ty).clone();
        match &ty {
            Ty::Int(_) | Ty::Char => Ok(less(&self.int(&a, span)?, &self.int(&b, span)?, or_equal)),
            Ty::Bool => {
                let (a, b) = (self.int(&a, span)?, self.int(&b, span)?);
                Ok(if or_equal { implies(&a, &b) } else { and([not(&a), b]) })
            }
            Ty::Float(_) => {
                let (a, b) = (self.int(&a, span)?, self.int(&b, span)?);
                Ok(t(format!("({} {a} {b})", if or_equal { "fp.leq" } else { "fp.lt" })))
            }
            Ty::Tuple(ts) => {
                let mut out = if or_equal { yes() } else { no() };
                for (i, f) in ts.iter().enumerate().rev() {
                    let step = Step::Field(ty.clone(), 0, i);
                    let x = self.get(st, &a, &step, span)?;
                    let y = self.get(st, &b, &step, span)?;
                    let same = self.same(st, &x, &y, f, true, span)?;
                    out = or([self.less(st, &x, &y, f, false, span)?, and([same, out])]);
                }
                Ok(out)
            }
            Ty::Str | Ty::String => {
                let (x, y) = (self.term(&a, span)?, self.term(&b, span)?);
                if self.declare("text_less") {
                    self.send("(declare-fun text_less (Text Text) Bool)");
                }
                let below = t(format!("(text_less {x} {y})"));
                Ok(if or_equal { or([eq(&x, &y), below]) } else { below })
            }
            Ty::Adt(..) if self.glue(&ty, Cap::Ord).is_some() => {
                let f = self.glue(&ty, Cap::Ord).unwrap();
                let v = self.call(f, vec![a, b], st, span)?;
                if st.dead {
                    return Ok(yes());
                }
                let ordering = self.program.fns[f].body.ty.clone();
                let smaller = self.is_variant(&v, &ordering, 0, span)?;
                let equal = self.is_variant(&v, &ordering, 1, span)?;
                Ok(if or_equal { or([smaller, equal]) } else { smaller })
            }
            _ => stop(span, "putting these values in order"),
        }
    }

    pub fn cast(&mut self, st: &mut State, v: &Val, from: &Ty, to: &Ty, span: Span) -> Res {
        let x = self.int(v, span)?;
        let r = match (from, to) {
            (Ty::Int(_) | Ty::Char, Ty::Int(i)) => {
                let fits = self.fits(&x, *i);
                let message = format!("this may not fit in `{}`", i.name());
                self.check(st, &fits, Problem::new(span, message));
                x
            }
            (Ty::Int(_), Ty::Char) => x,
            (Ty::Bool, Ty::Int(_)) => ite(&x, &num(1), &num(0)),
            (Ty::Int(_), Ty::Float(_)) => t(format!("((_ to_fp {}) RNE (to_real {x}))", size(to))),
            (Ty::Float(_), Ty::Float(_)) if from == to => x,
            (Ty::Float(_), Ty::Float(_)) => t(format!("((_ to_fp {}) RNE {x})", size(to))),
            (Ty::Float(_), Ty::Int(i)) => {
                let real = format!("(fp.to_real {x})");
                let whole =
                    format!("(ite (>= {real} 0.0) (to_int {real}) (- (to_int (- {real}))))");
                let whole = self.named(t(whole), "Int");
                let number = t(format!("(not (or (fp.isNaN {x}) (fp.isInfinite {x})))"));
                let fits = and([number, self.fits(&whole, *i)]);
                let message = format!("this may not fit in `{}`", i.name());
                self.check(st, &fits, Problem::new(span, message));
                whole
            }
            _ if from == to => x,
            _ => return stop(span, "this conversion"),
        };
        Ok(Val::T(r, to.clone()))
    }

    // Text

    /// A function that is only known by its name, so that it gives the same for the same input.
    fn named_function(&mut self, name: &str, from: &str, to: &str) {
        if self.declare(name) {
            self.send(&format!("(declare-fun {name} ({from}) {to})"));
        }
    }

    pub fn text_part(
        &mut self,
        st: &mut State,
        text: &Val,
        lo: Term,
        hi: Option<Term>,
        span: Span,
    ) -> Res {
        let x = self.term(text, span)?;
        let len = t(format!("(size {x})"));
        let hi = hi.unwrap_or_else(|| len.clone());
        let inside = and([less(&num(0), &lo, true), less(&lo, &hi, true), less(&hi, &len, true)]);
        self.check(st, &inside, Problem::new(span, "this range may be out of bounds"));
        self.named_function("starts_char", "Text Int", "Bool");
        let mut starts = Vec::new();
        for at in [&lo, &hi] {
            if &**at == "0" || *at == len {
                continue;
            }
            starts.push(or([eq(at, &num(0)), eq(at, &len), t(format!("(starts_char {x} {at})"))]));
        }
        let problem = Problem::new(span, "this range may begin or end inside of a character");
        self.check(st, &and(starts), problem);
        self.named_function("part", "Text Int Int", "Text");
        let part = t(format!("(part {x} {lo} {hi})"));
        self.assume(st, &eq(&t(format!("(size {part})")), &sub(&hi, &lo)));
        Ok(Val::T(part, Ty::Str))
    }

    // Built-in functions

    /// `Some(v)` if a condition holds, else `None`.
    fn option(&mut self, some: &Term, v: Val, ty: &Ty) -> Val {
        let v = Val::Adt(ty.clone(), 1, vec![v]);
        let none = Val::Adt(ty.clone(), 0, Vec::new());
        match &**some {
            "true" => v,
            "false" => none,
            _ => self.choose(&[(some.clone(), v), (not(some), none)]),
        }
    }

    /// A list, with its type.
    fn list_in(&mut self, st: &State, v: &Val, span: Span) -> Res<(Term, Ty)> {
        let (v, ty) = match v {
            Val::Ref(p) => (self.read(st, p, span)?, Some(p.ty.clone())),
            v => (v.clone(), None),
        };
        let Val::T(x, own) = v else { return stop(span, "this list") };
        let ty = bare(&ty.unwrap_or(own)).clone();
        self.facts(st, &x, &ty, span)?;
        Ok((x, ty))
    }

    fn write_list(
        &mut self,
        st: &mut State,
        to: &Val,
        items: &Term,
        len: &Term,
        ty: &Ty,
        span: Span,
    ) -> Res<()> {
        let Val::Ref(p) = to else { return stop(span, "a change behind a `&` reference") };
        let new = self.list(items, len, ty, span)?;
        let sort = self.sort(ty, span)?;
        let new = self.named(new, &sort);
        self.write(st, p, Val::T(new, ty.clone()), span)
    }

    fn quantify(
        &mut self,
        all: bool,
        items: &Val,
        f: Val,
        st: &State,
        span: Span,
    ) -> Res<(Term, Term)> {
        let i = self.variable();
        let mut st = st.clone();
        let (inside, one) = match items {
            Val::Range(Some(lo), Some(hi), ty) => {
                let inside = and([less(lo, &i, true), less(&i, hi, false)]);
                (inside, Val::T(i.clone(), ty.clone()))
            }
            Val::Range(Some(_), None, _) => return stop(span, "a range without an end"),
            Val::Iter(Src::Items(items, of), at, end) => {
                let inside = and([less(at, &i, true), less(&i, end, false)]);
                (inside, Val::T(t(format!("(select {items} {i})")), of.clone()))
            }
            v => {
                let (x, ty) = self.list_in(&st, v, span)?;
                let len = self.len_of(&x, &ty, span)?;
                let items = self.items_of(&x, &ty, span)?;
                let inside = and([less(&num(0), &i, true), less(&i, &len, false)]);
                let of = item(&ty).unwrap().clone();
                (inside, Val::T(t(format!("(select {items} {i})")), of))
            }
        };
        let outer: Vec<Term> = self.defs.iter().flatten().map(|d| d.0.clone()).collect();
        st.path = and([st.path.clone()].into_iter().chain(outer).chain([inside.clone()]));
        let outer = self.defs.replace(Vec::new());
        self.bound.push(i.clone());
        let r = (|| {
            if let Val::T(x, ty) = &one {
                self.facts(&st, x, ty, span)?;
            }
            let v = self.call_value(f, vec![one], &Ty::Bool, &mut st, span)?;
            if st.dead { Ok(yes()) } else { self.int(&v, span) }
        })();
        self.bound.pop();
        let defs = std::mem::replace(&mut self.defs, outer).unwrap();
        let holds = r?;
        let safe = and(defs.into_iter().map(|d| d.0));
        let safe = match &*safe {
            "true" => safe,
            _ => t(format!("(forall (({i} Int)) {})", implies(&inside, &safe))),
        };
        if all && let Some(order) = in_order(&i, &inside, &holds) {
            return Ok((order, safe));
        }
        let v = if all {
            format!("(forall (({i} Int)) {})", implies(&inside, &holds))
        } else {
            format!("(exists (({i} Int)) {})", and([inside, holds]))
        };
        Ok((t(v), safe))
    }

    pub fn builtin(
        &mut self,
        b: B,
        args: &'a [Expr],
        ty: &Ty,
        st: &mut State,
        fr: &mut Frame,
        span: Span,
    ) -> Res {
        if b == B::SizeOf {
            // Its operand is only there for its type.
            return stop(span, "raw pointers");
        }
        let of = args.first().map(|a| a.ty.clone());
        let args = self.all(args, st, fr)?;
        if st.dead {
            return Ok(self.dead());
        }
        let unit = Val::Tuple(Vec::new());
        let int = |x: Term| Val::T(x, ty.clone());
        let is_text = |ty: &Option<Ty>| matches!(ty.as_ref().map(bare), Some(Ty::Str | Ty::String));
        Ok(match b {
            B::Print | B::Eprint | B::Enter | B::Leave => unit,
            B::Panic => {
                self.check(st, &no(), Problem::new(span, "this panic may be reached"));
                self.kill(st);
                self.dead()
            }
            B::ForAll | B::Exists => {
                let (v, safe) =
                    self.quantify(b == B::ForAll, &args[0], args[1].clone(), st, span)?;
                let problem = Problem::new(span, "this may panic for one of the items");
                self.check(st, &safe, problem);
                Val::T(self.named(v, "Bool"), Ty::Bool)
            }
            B::Clone => {
                let v = match &args[0] {
                    Val::Ref(p) => self.read(st, &p.clone(), span)?,
                    v => v.clone(),
                };
                let of = bare(&of.unwrap()).clone();
                if let Some(f) = self.glue(&of, Cap::Clone) {
                    return self.call(f, vec![v], st, span);
                }
                if self.own_inside(&of, Cap::Clone) {
                    return stop(span, "a copy of a value with its own `clone` inside");
                }
                v
            }
            B::ToString => {
                let of = bare(&of.unwrap()).clone();
                match &args[0] {
                    v if matches!(of, Ty::Str | Ty::String) => match v {
                        Val::Ref(p) => self.read(st, &p.clone(), span)?,
                        v => v.clone(),
                    },
                    _ => self.any(st, &Ty::String, span)?,
                }
            }
            B::Cmp => {
                let of = of.unwrap();
                let smaller = self.less(st, &args[0], &args[1], &of, false, span)?;
                let greater = self.less(st, &args[1], &args[0], &of, false, span)?;
                let one = |n: usize| Val::Adt(ty.clone(), n, Vec::new());
                let equal = and([not(&smaller), not(&greater)]);
                self.choose(&[(smaller, one(0)), (greater, one(2)), (equal, one(1))])
            }
            B::Wrapping(op) => {
                let Ty::Int(i) = ty else { unreachable!() };
                let (x, y) = (self.int(&args[0], span)?, self.int(&args[1], span)?);
                let r = self.result(st, op, &x, &y, *i).0;
                let r = self.named(r, "Int");
                let r = self.wrapped(&r, *i);
                int(self.named(r, "Int"))
            }
            B::Checked(op) => {
                let Some(Ty::Int(i)) = of else { unreachable!() };
                let (x, y) = (self.int(&args[0], span)?, self.int(&args[1], span)?);
                let (r, needs) = self.result(st, op, &x, &y, i);
                let r = self.named(r, "Int");
                let mut ok = and([needs, self.fits(&r, i)]);
                if op == BinOp::Rem && i.signed() {
                    let bad = and([eq(&x, &num(i.min())), eq(&y, &num(-1))]);
                    ok = and([ok, not(&bad)]);
                }
                let ok = self.named(ok, "Bool");
                self.option(&ok, Val::T(r, Ty::Int(i)), ty)
            }
            B::Pow => {
                let Ty::Int(i) = ty else { unreachable!() };
                let (x, n) = (self.int(&args[0], span)?, self.int(&args[1], span)?);
                let Some(n) = as_num(&n).filter(|n| *n <= 16) else {
                    return stop(span, "`pow` with an exponent that is not a small number");
                };
                let mut r = num(1);
                for _ in 0..n {
                    r = self.result(st, BinOp::Mul, &r, &x, *i).0;
                }
                let r = self.named(r, "Int");
                let fits = self.fits(&r, *i);
                let message = format!("`pow` may overflow `{}`", i.name());
                self.check(st, &fits, Problem::new(span, message));
                int(r)
            }
            B::Abs => {
                let x = self.int(&args[0], span)?;
                let Ty::Int(i) = ty else {
                    return Ok(int(t(format!("(fp.abs {x})"))));
                };
                let r = ite(&less(&x, &num(0), false), &sub(&num(0), &x), &x);
                let fits = self.fits(&r, *i);
                let message = format!("`abs` may overflow `{}`", i.name());
                self.check(st, &fits, Problem::new(span, message));
                int(self.named(r, "Int"))
            }
            B::Min | B::Max => {
                let (x, y) = (self.int(&args[0], span)?, self.int(&args[1], span)?);
                if let Ty::Float(_) = ty {
                    // Which zero it gives is left open.
                    let name = if b == B::Min { "fp.min" } else { "fp.max" };
                    return Ok(int(t(format!("({name} {x} {y})"))));
                }
                let smaller = less(&x, &y, true);
                let r = if b == B::Min { ite(&smaller, &x, &y) } else { ite(&smaller, &y, &x) };
                int(self.named(r, "Int"))
            }
            B::Sqrt | B::Floor | B::Ceil | B::Round => {
                let x = self.int(&args[0], span)?;
                int(t(match b {
                    B::Sqrt => format!("(fp.sqrt RNE {x})"),
                    B::Floor => format!("(fp.roundToIntegral RTN {x})"),
                    B::Ceil => format!("(fp.roundToIntegral RTP {x})"),
                    _ => format!("(fp.roundToIntegral RNA {x})"),
                }))
            }
            B::IsNan => int(t(format!("(fp.isNaN {})", self.int(&args[0], span)?))),
            B::IsAlphabetic | B::IsNumeric | B::IsWhitespace => {
                let name = match b {
                    B::IsAlphabetic => "is_alphabetic",
                    B::IsNumeric => "is_numeric",
                    _ => "is_whitespace",
                };
                self.named_function(name, "Int", "Bool");
                int(t(format!("({name} {})", self.int(&args[0], span)?)))
            }
            B::IntMax(i) => int(t(i.max().to_string())),
            B::IntMin(i) => int(num(i.min())),
            B::BoxNew => args.into_iter().next().unwrap(),
            B::Replace => {
                let [Val::Ref(p), new] = &args[..] else { return stop(span, "this change") };
                let old = self.read(st, p, span)?;
                self.write(st, p, new.clone(), span)?;
                old
            }

            // Text
            B::StringNew => self.literal("", span)?,
            B::Len | B::IsEmpty if is_text(&of) => {
                let x = self.text_in(st, &args[0], span)?;
                let n = t(format!("(size {x})"));
                if b == B::Len { int(n) } else { int(eq(&n, &num(0))) }
            }
            B::Push | B::PushStr => {
                let Val::Ref(p) = &args[0] else { return stop(span, "this change") };
                let old = self.read(st, p, span)?;
                let more = if b == B::Push {
                    let c = self.int(&args[1], span)?;
                    self.named_function("char_text", "Int", "Text");
                    let x = t(format!("(char_text {c})"));
                    let n = ite(&less(&c, &num(0x800), false), &num(2), &num(3));
                    let n = ite(&less(&c, &num(0x10000), false), &n, &num(4));
                    let n = ite(&less(&c, &num(0x80), false), &num(1), &n);
                    self.assume(st, &eq(&t(format!("(size {x})")), &n));
                    Val::T(x, Ty::String)
                } else {
                    Val::T(self.text_in(st, &args[1], span)?, Ty::String)
                };
                let new = self.join_texts(&old, &more, span)?;
                self.write(st, p, new, span)?;
                unit
            }
            B::Clear if is_text(&of) => {
                let Val::Ref(p) = &args[0] else { return stop(span, "this change") };
                let empty = self.literal("", span)?;
                self.write(st, p, empty, span)?;
                unit
            }
            B::AsStr => Val::T(self.text_in(st, &args[0], span)?, ty.clone()),
            B::Contains | B::StartsWith | B::EndsWith => {
                let (x, y) = (self.text_in(st, &args[0], span)?, self.text_in(st, &args[1], span)?);
                let name = match b {
                    B::Contains => "contains",
                    B::StartsWith => "starts_with",
                    _ => "ends_with",
                };
                self.named_function(name, "Text Text", "Bool");
                let holds = t(format!("({name} {x} {y})"));
                let fits = less(&t(format!("(size {y})")), &t(format!("(size {x})")), true);
                self.assume(st, &implies(&holds, &fits));
                int(holds)
            }
            B::Trim => {
                let x = self.text_in(st, &args[0], span)?;
                self.named_function("trim", "Text", "Text");
                let r = t(format!("(trim {x})"));
                let fits = less(&t(format!("(size {r})")), &t(format!("(size {x})")), true);
                self.assume(st, &fits);
                int(r)
            }
            B::Find => {
                let (x, y) = (self.text_in(st, &args[0], span)?, self.text_in(st, &args[1], span)?);
                self.named_function("find", "Text Text", "Int");
                self.named_function("starts_char", "Text Int", "Bool");
                let at = t(format!("(find {x} {y})"));
                let found = less(&num(0), &at, true);
                let end = add(&at, &t(format!("(size {y})")));
                let fits = and([
                    less(&end, &t(format!("(size {x})")), true),
                    t(format!("(starts_char {x} {at})")),
                    t(format!("(starts_char {x} {end})")),
                ]);
                self.assume(st, &implies(&found, &fits));
                self.option(&found, Val::T(at, Ty::Int(IntTy::Usize)), ty)
            }
            B::Chars | B::Bytes | B::Lines | B::Words => {
                let x = self.text_in(st, &args[0], span)?;
                let (name, sort) = match b {
                    B::Chars => ("chars", "Int"),
                    B::Bytes => ("bytes", "Int"),
                    B::Lines => ("lines", "Text"),
                    _ => ("words", "Text"),
                };
                let Ty::Iter(of) = ty else { unreachable!() };
                self.named_function(name, "Text", &format!("(Array Int {sort})"));
                let n = t(format!("(size {x})"));
                let end = if b == B::Bytes {
                    n
                } else {
                    let count = format!("{name}_count");
                    self.named_function(&count, "Text", "Int");
                    let c = t(format!("({count} {x})"));
                    self.assume(st, &and([less(&num(0), &c, true), less(&c, &n, true)]));
                    c
                };
                Val::Iter(Src::Items(t(format!("({name} {x})")), (**of).clone()), num(0), end)
            }

            // Lists
            B::Len | B::IsEmpty => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let n = self.len_of(&x, &list, span)?;
                if b == B::Len { int(n) } else { int(eq(&n, &num(0))) }
            }
            B::VecNew => {
                let of = self.sort(item(ty).unwrap(), span)?;
                let items = self.unknown(&format!("(Array Int {of})"));
                int(self.list(&items, &num(0), ty, span)?)
            }
            B::VecFrom | B::ToVec => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                if b == B::ToVec && self.own_inside(&list, Cap::Clone) {
                    return stop(span, "a copy of a value with its own `clone` inside");
                }
                let _ = list;
                int(x)
            }
            B::VecPush => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                let v = self.term(&args[1], span)?;
                let items = t(format!("(store {items} {n} {v})"));
                self.write_list(st, &args[0], &items, &add(&n, &num(1)), &list, span)?;
                unit
            }
            B::Pop => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                let some = self.named(less(&num(0), &n, false), "Bool");
                let last = sub(&n, &num(1));
                let v = t(format!("(select {items} {last})"));
                let one = item(&list).unwrap().clone();
                self.facts(&self.when_quiet(st, &some), &v, &one, span)?;
                self.write_list(st, &args[0], &items, &ite(&some, &last, &n), &list, span)?;
                self.option(&some, Val::T(v, one), ty)
            }
            B::Clear => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let items = self.items_of(&x, &list, span)?;
                self.write_list(st, &args[0], &items, &num(0), &list, span)?;
                unit
            }
            B::Truncate => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                let to = self.int(&args[1], span)?;
                let n = ite(&less(&to, &n, false), &to, &n);
                self.write_list(st, &args[0], &items, &n, &list, span)?;
                unit
            }
            B::Reserve => {
                self.list_in(st, &args[0], span)?;
                unit
            }
            B::Insert | B::Remove => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                let at = self.int(&args[1], span)?;
                let inside = and([less(&num(0), &at, true), less(&at, &n, b == B::Insert)]);
                self.check(st, &inside, Problem::new(span, "this position may be out of bounds"));
                let one = item(&list).unwrap().clone();
                let sort = self.sort(&one, span)?;
                if b == B::Insert {
                    let v = self.term(&args[2], span)?;
                    let new = self.array(&sort, |y, i| {
                        let shifted = t(format!("(select {items} (- {i} 1))"));
                        let later = ite(&eq(&t(i), &at), &v, &shifted);
                        let same = t(format!("(select {items} {i})"));
                        eq(&t(y), &ite(&less(&t(i), &at, false), &same, &later))
                    });
                    self.write_list(st, &args[0], &new, &add(&n, &num(1)), &list, span)?;
                    unit
                } else {
                    let v = t(format!("(select {items} {at})"));
                    self.facts(st, &v, &one, span)?;
                    let new = self.array(&sort, |y, i| {
                        let shifted = t(format!("(select {items} (+ {i} 1))"));
                        let same = t(format!("(select {items} {i})"));
                        eq(&t(y), &ite(&less(&t(i), &at, false), &same, &shifted))
                    });
                    self.write_list(st, &args[0], &new, &sub(&n, &num(1)), &list, span)?;
                    Val::T(v, one)
                }
            }
            B::Swap => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                let (i, j) = (self.int(&args[1], span)?, self.int(&args[2], span)?);
                let inside = and([
                    less(&num(0), &i, true),
                    less(&i, &n, false),
                    less(&num(0), &j, true),
                    less(&j, &n, false),
                ]);
                self.check(st, &inside, Problem::new(span, "this index may be out of bounds"));
                let new = t(format!(
                    "(store (store {items} {i} (select {items} {j})) {j} (select {items} {i}))"
                ));
                self.write_list(st, &args[0], &new, &n, &list, span)?;
                unit
            }
            B::Reverse | B::Sort => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                let one = item(&list).unwrap().clone();
                let sort = self.sort(&one, span)?;
                let new = if b == B::Reverse {
                    self.array(&sort, |y, i| {
                        let there = t(format!("(select {items} (- (- {n} 1) {i}))"));
                        let inside = and([less(&num(0), &t(i), true), less(&t(i), &n, false)]);
                        implies(&inside, &eq(&t(y), &there))
                    })
                } else {
                    self.sorted(st, &items, &n, &one, &sort, span)?
                };
                self.write_list(st, &args[0], &new, &n, &list, span)?;
                unit
            }
            B::Has => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                let one = item(&list).unwrap().clone();
                let i = self.variable();
                let inside = and([less(&num(0), &i, true), less(&i, &n, false)]);
                self.bound.push(i.clone());
                let mut within = self.when(st, &inside);
                let v = Val::T(t(format!("(select {items} {i})")), one.clone());
                let same = self.same(&mut within, &v, &args[1], &one, true, span);
                self.bound.pop();
                int(t(format!("(exists (({i} Int)) {})", and([inside, same?]))))
            }
            B::First | B::Last | B::Get => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let n = self.len_of(&x, &list, span)?;
                let i = match b {
                    B::First => num(0),
                    B::Last => sub(&n, &num(1)),
                    _ => self.int(&args[1], span)?,
                };
                let some = and([less(&num(0), &i, true), less(&i, &n, false)]);
                let some = self.named(some, "Bool");
                let v = match &args[0] {
                    Val::Ref(p) => Val::Ref(self.at(p, &i)),
                    _ => {
                        let inside = self.when_quiet(st, &some);
                        self.get(&inside, &Val::T(x, list), &Step::Index(i), span)?
                    }
                };
                self.option(&some, v, ty)
            }
            B::Items | B::IntoItems => {
                let (x, list) = self.list_in(st, &args[0], span)?;
                let (items, n) = (self.items_of(&x, &list, span)?, self.len_of(&x, &list, span)?);
                Val::Iter(Src::Items(items, item(&list).unwrap().clone()), num(0), n)
            }
            B::ItemsMut => {
                let Val::Ref(p) = &args[0] else { return stop(span, "these items") };
                let n = self.len(st, p, span)?;
                Val::Iter(Src::Mut(p.clone()), num(0), n)
            }
            B::Rev => {
                let Val::Iter(Src::Items(items, of), at, end) = &args[0] else {
                    return stop(span, "these items from the last to the first");
                };
                let sort = self.sort(of, span)?;
                let new = self.array(&sort, |y, i| {
                    eq(&t(y), &t(format!("(select {items} (- (- {end} 1) {i}))")))
                });
                Val::Iter(Src::Items(new, of.clone()), num(0), sub(end, at))
            }
            B::Next => {
                let Val::Ref(p) = &args[0] else { return stop(span, "this iterator") };
                let start = p.then(Step::Start, Ty::Never);
                match self.read(st, p, span)? {
                    Val::Iter(src, at, end) => {
                        let some = self.named(less(&at, &end, false), "Bool");
                        let v = match src {
                            Src::Items(items, of) => {
                                let v = t(format!("(select {items} {at})"));
                                self.facts(&self.when_quiet(st, &some), &v, &of, span)?;
                                Val::T(v, of)
                            }
                            Src::Mut(p) => Val::Ref(self.at(&p, &at)),
                        };
                        let next = self.named(ite(&some, &add(&at, &num(1)), &at), "Int");
                        self.write(st, &start, Val::T(next, Ty::Int(IntTy::Usize)), span)?;
                        self.option(&some, v, ty)
                    }
                    Val::Range(Some(lo), hi, of) => {
                        let some = match &hi {
                            Some(hi) => self.named(less(&lo, hi, false), "Bool"),
                            None => yes(),
                        };
                        let next = add(&lo, &num(1));
                        if hi.is_none()
                            && let Ty::Int(i) = &of
                        {
                            let message = format!("this range may overflow `{}`", i.name());
                            let fits = self.fits(&next, *i);
                            self.check(st, &fits, Problem::new(span, message));
                        }
                        let next = self.named(ite(&some, &next, &lo), "Int");
                        self.write(st, &start, Val::T(next, of.clone()), span)?;
                        self.option(&some, Val::T(lo, of), ty)
                    }
                    Val::Unknown(why) => return stop(span, why),
                    _ => return stop(span, "this iterator"),
                }
            }
            B::HostFloat
            | B::HostText
            | B::HostHash
            | B::HostSeed
            | B::HostBits
            | B::HostNumber
            | B::HostEnds => self.any(st, ty, span)?,
            B::HostBack => {
                let Val::Ref(p) = &args[0] else { return stop(span, "this range") };
                match self.read(st, p, span)? {
                    Val::Range(Some(lo), Some(hi), of) => {
                        let some = self.named(less(&lo, &hi, false), "Bool");
                        let last = self.named(sub(&hi, &num(1)), "Int");
                        let next = self.named(ite(&some, &last, &hi), "Int");
                        let end = p.then(Step::End, Ty::Never);
                        self.write(st, &end, Val::T(next, of.clone()), span)?;
                        self.option(&some, Val::T(last, of), ty)
                    }
                    Val::Range(..) => {
                        let message = "a range without an end cannot be walked backwards";
                        self.check(st, &no(), Problem::new(span, message));
                        self.kill(st);
                        self.dead()
                    }
                    _ => return stop(span, "this range"),
                }
            }
            B::Assert => unreachable!("it has an expression of its own"),
            B::HostEnd
            | B::HostSize
            | B::HostNative
            | B::SizeOf
            | B::AsPtr
            | B::IsNull
            | B::PtrAdd
            | B::PtrRead
            | B::PtrWrite => {
                return stop(span, "raw pointers");
            }
        })
    }

    /// Like `when`, for the moment in which facts are written down.
    fn when_quiet(&self, st: &State, cond: &Term) -> State {
        let mut out = st.clone();
        out.path = and([st.path.clone(), cond.clone()]);
        out
    }

    fn text_in(&mut self, st: &State, v: &Val, span: Span) -> Res<Term> {
        match v {
            Val::Ref(p) => {
                let v = self.read(st, p, span)?;
                self.term(&v, span)
            }
            v => self.term(v, span),
        }
    }

    /// The items in order. Each of them was there before, and none is gone.
    fn sorted(
        &mut self,
        st: &State,
        items: &Term,
        n: &Term,
        one: &Ty,
        sort: &str,
        span: Span,
    ) -> Res<Term> {
        let new = self.unknown(&format!("(Array Int {sort})"));
        if !matches!(one, Ty::Int(_) | Ty::Char) || !self.bound.is_empty() {
            return Ok(new);
        }
        let _ = span;
        let inside = |i: &str| format!("(and (<= 0 {i}) (< {i} {n}))");
        let order = format!(
            "(forall ((i Int) (j Int)) (! (=> (and (<= 0 i) (< i j) (< j {n})) \
             (<= (select {new} i) (select {new} j))) :pattern ((select {new} i) (select {new} j))))"
        );
        self.assume(st, &t(order));
        for (a, b) in [(&new, items), (items, &new)] {
            // Says where each item is on the other side.
            let place = self.unknown("(Array Int Int)");
            self.assume(
                st,
                &t(format!(
                    "(forall ((i Int)) (! (=> {} (and {} (= (select {a} i) (select {b} \
                     (select {place} i))))) :pattern ((select {a} i))))",
                    inside("i"),
                    inside(&format!("(select {place} i)")),
                )),
            );
        }
        Ok(new)
    }

    /// Whether a type has parts for which the program does something itself.
    fn own_inside(&self, ty: &Ty, cap: Cap) -> bool {
        fn look(s: &Exec, ty: &Ty, cap: Cap, seen: &mut Vec<usize>) -> bool {
            match ty {
                Ty::Vec(t) | Ty::Box(t) | Ty::Array(t, _) | Ty::Slice(t) => look(s, t, cap, seen),
                Ty::Tuple(ts) => ts.iter().any(|t| look(s, t, cap, seen)),
                Ty::Adt(id, _) => {
                    if seen.contains(id) {
                        return false;
                    }
                    seen.push(*id);
                    s.glue(ty, cap).is_some()
                        || s.program.adts[*id]
                            .variants
                            .iter()
                            .flat_map(|v| &v.fields)
                            .any(|f| look(s, &f.1, cap, seen))
                }
                _ => false,
            }
        }
        look(self, ty, cap, &mut Vec::new())
    }
}

/// Says that every item comes before each later one, for a `forall` that says so of neighbors. Both
/// mean the same, but the solver would have to count to see it.
fn in_order(i: &Term, inside: &Term, holds: &Term) -> Option<Term> {
    let inner = holds.strip_suffix(')')?;
    let (op, inner) = match inner.strip_prefix("(<= ") {
        Some(r) => ("<=", r),
        None => ("<", inner.strip_prefix("(< ")?),
    };
    let sides = crate::smt::parts(inner);
    let [x, y] = sides[..] else { return None };
    let (before, after) = (format!("(- {i} 1)"), format!("(+ {i} 1)"));
    let to = |x: &str, new: &str| replaced(x, i, new);
    // The item at `i`, and by how much the first of the two items is off.
    let (one, back) = if to(y, &before) == x && x != y {
        (y, 1)
    } else if to(x, &after) == y && x != y {
        (x, 0)
    } else {
        return None;
    };
    let (a, b) = (format!("{i}a"), format!("{i}b"));
    let first = if back == 1 { format!("(+ {a} 1)") } else { a.clone() };
    let last = if back == 1 { b.clone() } else { format!("(- {b} 1)") };
    Some(t(format!(
        "(forall (({a} Int) ({b} Int)) (=> (and (< {a} {b}) {} {}) ({op} {} {})))",
        to(inside, &first),
        to(inside, &last),
        to(one, &a),
        to(one, &b),
    )))
}

/// Puts something in the place of a variable.
fn replaced(x: &str, name: &str, new: &str) -> String {
    let word = |c: Option<char>| c.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
    let (mut out, mut rest) = (String::new(), x);
    while let Some(at) = rest.find(name) {
        let end = at + name.len();
        let whole = !word(rest[..at].chars().last().or(out.chars().last()))
            && !word(rest[end..].chars().next());
        out += &rest[..at];
        out += if whole { new } else { name };
        rest = &rest[end..];
    }
    out + rest
}
