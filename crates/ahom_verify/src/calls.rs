//! Calls and contracts.

use crate::exec::{Exec, Exit, Problem, Res, Target, stop};
use crate::smt::{Term, and, eq, implies, less, no, num, or, t, yes};
use crate::value::*;
use ahom_check::tir::{Clause, Contract, Expr, Fn, FnId, Modifies, Pat, Proof};
use ahom_check::ty::{AdtId, Ty};
use ahom_syntax::Span;

/// How a value is written in a message, for the parts of an argument that have a short form.
const SHOWN_ITEMS: usize = 3;

impl<'a> Exec<'a> {
    // Clauses

    /// Reads a clause. Gives what has to hold so that this does not panic, and the value.
    pub fn read_clause(
        &mut self,
        c: &'a Clause,
        st: &State,
        fr: &Frame,
    ) -> Res<(Vec<(Term, Problem)>, Val)> {
        let (mut st, mut fr) = (st.clone(), fr.clone());
        // What is needed to get here goes along.
        let outer: Vec<Term> = self.defs.iter().flatten().map(|d| d.0.clone()).collect();
        st.path = and([st.path.clone()].into_iter().chain(outer));
        let outer = self.defs.replace(Vec::new());
        let v = self.eval(&c.expr, &mut st, &mut fr);
        let defs = std::mem::replace(&mut self.defs, outer).unwrap();
        Ok((defs, v?))
    }

    pub fn prove_clause(
        &mut self,
        c: &'a Clause,
        st: &State,
        fr: &Frame,
        problem: Problem,
    ) -> Res<()> {
        if st.dead {
            return Ok(());
        }
        let (defs, v) = self.read_clause(c, st, fr)?;
        for (goal, p) in defs {
            self.check(st, &goal, p.see(c.expr.span, "while this contract is read"));
        }
        let v = self.int(&v, c.expr.span)?;
        self.check_clause(st, &v, problem, c, fr)
    }

    /// The clause, along with that it can be read.
    fn whole_clause(&mut self, c: &'a Clause, st: &State, fr: &Frame) -> Res<Term> {
        if st.dead {
            return Ok(yes());
        }
        let (defs, v) = self.read_clause(c, st, fr)?;
        let v = self.int(&v, c.expr.span)?;
        Ok(and(defs.into_iter().map(|d| d.0).chain([v])))
    }

    pub fn assume_clause(&mut self, c: &'a Clause, st: &State, fr: &Frame) -> Res<()> {
        let holds = self.whole_clause(c, st, fr)?;
        self.assume(st, &holds);
        Ok(())
    }

    // Invariants of structs

    /// Checks the invariants of one struct.
    pub fn keeps(
        &mut self,
        st: &State,
        v: &Val,
        adt: AdtId,
        by: Option<&str>,
        span: Span,
    ) -> Res<()> {
        let program = self.program;
        let Some(c) = &program.adts[adt].invariant else { return Ok(()) };
        let mut st = st.clone();
        let fr = self.open_contract(c, std::slice::from_ref(v), &mut st)?;
        for i in &c.requires {
            let message = match by {
                None => format!("this `{}` may break `invariant {}`", c.name, i.text),
                Some(by) => {
                    format!("`{by}` may leave a `{}` that breaks `invariant {}`", c.name, i.text)
                }
            };
            let problem = Problem::new(span, message).see(i.expr.span, "declared here");
            self.prove_clause(i, &st, &fr, problem)?;
        }
        Ok(())
    }

    /// That every struct `adt` in a value keeps its invariants.
    pub fn sound(&mut self, st: &State, v: &Val, ty: &Ty, adt: AdtId, span: Span) -> Res<Term> {
        match ty {
            _ if !self.holds(ty, adt) => Ok(yes()),
            Ty::Ref(_, inner) | Ty::Box(inner) => match v {
                Val::Ref(p) => {
                    let v = self.read(st, p, span)?;
                    self.sound(st, &v, inner, adt, span)
                }
                v => self.sound(st, v, inner, adt, span),
            },
            Ty::Adt(id, _) if *id == adt => {
                let program = self.program;
                let Some(c) = &program.adts[adt].invariant else { return Ok(yes()) };
                let mut st = st.clone();
                let fr = self.open_contract(c, std::slice::from_ref(v), &mut st)?;
                let mut all = Vec::new();
                for i in &c.requires {
                    all.push(self.whole_clause(i, &st, &fr)?);
                }
                Ok(and(all))
            }
            Ty::Tuple(_) | Ty::Adt(..) => {
                let shapes: Vec<Vec<Ty>> = match ty {
                    Ty::Tuple(ts) => vec![ts.clone()],
                    Ty::Adt(id, _) => {
                        let vs = &self.program.adts[*id].variants;
                        vs.iter().map(|v| v.fields.iter().map(|f| f.1.clone()).collect()).collect()
                    }
                    _ => unreachable!(),
                };
                let mut all = Vec::new();
                for (variant, fields) in shapes.iter().enumerate() {
                    let is = match ty {
                        Ty::Adt(..) => self.is_variant(v, ty, variant, span)?,
                        _ => yes(),
                    };
                    if &*is == "false" {
                        continue;
                    }
                    let inside = self.when(st, &is);
                    for (i, f) in fields.iter().enumerate() {
                        if !self.holds(f, adt) {
                            continue;
                        }
                        if let Ty::Adt(id, _) = ty
                            && self.holds(f, *id)
                        {
                            return stop(span, "an invariant deep inside of a recursive type");
                        }
                        let step = Step::Field(ty.clone(), variant, i);
                        let part = self.get(&inside, v, &step, span)?;
                        let holds = self.sound(&inside, &part, f, adt, span)?;
                        all.push(implies(&is, &holds));
                    }
                }
                Ok(and(all))
            }
            Ty::Vec(of) | Ty::Slice(of) | Ty::Array(of, _) => {
                let list = self.term(v, span)?;
                let len = self.len_of(&list, ty, span)?;
                let i = self.variable();
                let inside = and([less(&num(0), &i, true), less(&i, &len, false)]);
                self.bound.push(i.clone());
                let st = self.when(st, &inside);
                let r = self
                    .get(&st, &Val::T(list, ty.clone()), &Step::Index(i.clone()), span)
                    .and_then(|one| self.sound(&st, &one, of, adt, span));
                self.bound.pop();
                Ok(t(format!("(forall (({i} Int)) {})", implies(&inside, &r?))))
            }
            _ => stop(span, "a struct with an invariant in this place"),
        }
    }

    /// A new name for the variable of a `forall`.
    pub fn variable(&mut self) -> Term {
        let x = self.unknown("Int");
        let end = x.find(' ').unwrap_or(x.len());
        t(format!("i{}", x[..end].trim_start_matches(['(', 'x'])))
    }

    // Functions

    /// The variables of a contract.
    fn open_contract(&mut self, c: &'a Contract, args: &[Val], st: &mut State) -> Res<Frame> {
        let mut fr: Frame = vec![None; c.locals];
        for (p, v) in c.params.iter().zip(args) {
            let place = self.temp(st, v.clone(), &p.ty);
            self.bind(p, &place, st, &mut fr)?;
        }
        Ok(fr)
    }

    fn fill_olds(&mut self, olds: &'a [(usize, Expr)], st: &mut State, fr: &mut Frame) -> Res<()> {
        for (local, e) in olds {
            let outer = self.defs.replace(Vec::new());
            let v = self.place(e, st, fr).and_then(|p| self.read(st, &p, e.span));
            self.defs = outer;
            let v = self.snapshot(st, &v?, e.span)?;
            fr[*local] = Some(self.slot(st, v));
        }
        Ok(())
    }

    /// The value with what is behind its references now.
    fn snapshot(&mut self, st: &State, v: &Val, span: Span) -> Res {
        Ok(match v {
            Val::Ref(p) => {
                let v = self.read(st, p, span)?;
                self.snapshot(st, &v, span)?
            }
            Val::Tuple(vs) => {
                Val::Tuple(vs.iter().map(|v| self.snapshot(st, v, span)).collect::<Res<_>>()?)
            }
            Val::Adt(ty, n, vs) => {
                let vs = vs.iter().map(|v| self.snapshot(st, v, span)).collect::<Res<_>>()?;
                Val::Adt(ty.clone(), *n, vs)
            }
            Val::Either(ty, all) => {
                let mut out = Vec::new();
                for (c, n, vs) in all {
                    let vs = vs.iter().map(|v| self.snapshot(st, v, span)).collect::<Res<_>>()?;
                    out.push((c.clone(), *n, vs));
                }
                Val::Either(ty.clone(), out)
            }
            v => v.clone(),
        })
    }

    pub fn call(&mut self, id: FnId, args: Vec<Val>, st: &mut State, span: Span) -> Res {
        if st.dead {
            return Ok(self.dead());
        }
        let f = &self.program.fns[id];
        let site = match f.std {
            true => self.site.clone().or_else(|| Some((span, f.name.clone()))),
            false => None,
        };
        let outer = std::mem::replace(&mut self.site, site);
        let r = self.call_here(id, args, st, span);
        self.site = outer;
        r
    }

    fn call_here(&mut self, id: FnId, args: Vec<Val>, st: &mut State, span: Span) -> Res {
        let f = &self.program.fns[id];
        if self.defs.is_some() {
            // A contract runs what it calls, without the checks of contracts there.
            if self.graph.recursive(id) {
                return self.defined_call(id, args, st, span);
            }
            if f.foreign.is_none() && !self.too_deep() && !self.graph.trusted(id) {
                let r = self.attempt(id, &args, st, span);
                if r.is_ok() || !f.std && f.contracts.is_empty() {
                    return r;
                }
            }
        }
        if !f.contracts.is_empty() {
            return self.contracted(id, args, st, span);
        }
        if f.foreign.is_some() || self.graph.trusted(id) || f.std && self.graph.recursive(id) {
            return self.trust(id, st, &args, span);
        }
        if self.graph.recursive(id) || self.too_deep() {
            return stop(span, format!("`{}`, which calls itself and has no contract", f.name));
        }
        match self.attempt(id, &args, st, span) {
            Err(_) if f.std && !f.prelude => self.trust(id, st, &args, span),
            r => r,
        }
    }

    /// Relies on a function of `std` to work, whatever it does with its arguments.
    fn trust(&mut self, id: FnId, st: &mut State, args: &[Val], span: Span) -> Res {
        // What it calls outside of `std` has to work for anything, because it is not known what it
        // passes there.
        for to in self.graph.outside(id) {
            if self.defs.is_some() || !self.tried.insert(*to) {
                continue;
            }
            let f = &self.program.fns[*to];
            let mut any = Vec::new();
            for p in &f.params {
                any.push(self.come(st, &p.ty, span)?);
            }
            self.call(*to, any, &mut st.clone(), span)?;
        }
        self.forget(st, args, &self.program.fns[id].body.ty, span)
    }

    /// Any value, also behind a `&mut` reference.
    fn come(&mut self, st: &mut State, ty: &Ty, span: Span) -> Res {
        match ty {
            Ty::Ref(true, inner) => {
                let v = self.come(st, inner, span)?;
                Ok(Val::Ref(self.temp(st, v, inner)))
            }
            Ty::Tuple(ts) => {
                Ok(Val::Tuple(ts.iter().map(|t| self.come(st, t, span)).collect::<Res<_>>()?))
            }
            _ => self.any(st, ty, span),
        }
    }

    /// Runs the functions among some values once, from any state that they can leave behind.
    fn try_closures(&mut self, st: &State, args: &[Val], span: Span) -> Res<()> {
        for v in args {
            let mut st = st.clone();
            match v {
                Val::Closure(id, _) => {
                    let code = &self.program.closures[*id];
                    let mut any = Vec::new();
                    for p in &code.params {
                        any.push(self.come(&mut st, &p.ty, span)?);
                    }
                    self.call_value(v.clone(), any, &code.body.ty, &mut st, span)?;
                }
                Val::Fn(id) => {
                    let mut any = Vec::new();
                    for p in &self.program.fns[*id].params {
                        any.push(self.come(&mut st, &p.ty, span)?);
                    }
                    self.call(*id, any, &mut st, span)?;
                }
                Val::Tuple(vs) | Val::Adt(_, _, vs) => self.try_closures(&st, vs, span)?,
                Val::Either(_, all) => {
                    for a in all {
                        let st = self.when(&st, &a.0);
                        self.try_closures(&st, &a.2, span)?;
                    }
                }
                Val::Dyn(v, _) => self.try_closures(&st, &[(**v).clone()], span)?,
                Val::Ref(p) => {
                    let v = self.read(&st, p, span)?;
                    if !matches!(v, Val::T(..)) {
                        self.try_closures(&st, &[v], span)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Runs a function in place. If that does not work, nothing has happened.
    fn attempt(&mut self, id: FnId, args: &[Val], st: &mut State, span: Span) -> Res {
        let (exits, writes) = (self.exits.len(), self.writes.len());
        let mut next = st.clone();
        let r = self.inline(id, args.to_vec(), &mut next, span);
        match r {
            Ok(v) => {
                *st = next;
                Ok(v)
            }
            Err(e) => {
                self.exits.truncate(exits);
                self.writes.truncate(writes);
                Err(e)
            }
        }
    }

    fn inline(&mut self, id: FnId, args: Vec<Val>, st: &mut State, span: Span) -> Res {
        let f = &self.program.fns[id];
        let opens = f.own.filter(|o| !self.open.contains(o));
        self.stack.push(id);
        self.open.extend(opens);
        let r = self.run(f, args.clone(), st);
        self.stack.pop();
        if opens.is_some() {
            self.open.pop();
        }
        let v = r?;
        if let Some(own) = opens
            && self.defs.is_none()
            && !st.dead
        {
            for i in &f.keeps {
                if let Val::Ref(p) = &args[*i] {
                    let now = self.read(st, p, span)?;
                    self.keeps(st, &now, own, Some(&f.name), span)?;
                }
            }
            self.keeps_all(st, &v, &f.body.ty, own, &f.name, span)?;
        }
        Ok(v)
    }

    /// Checks every struct `own` in what a function gives.
    fn keeps_all(
        &mut self,
        st: &State,
        v: &Val,
        ty: &Ty,
        own: AdtId,
        by: &str,
        span: Span,
    ) -> Res<()> {
        if matches!(ty, Ty::Adt(id, _) if *id == own) {
            return self.keeps(st, v, own, Some(by), span);
        }
        let holds = self.sound(st, v, ty, own, span)?;
        let name = &self.program.adts[own].name;
        let message = format!("`{by}` may give a `{name}` that breaks its invariant");
        self.check(st, &holds, Problem::new(span, message));
        Ok(())
    }

    fn run(&mut self, f: &'a Fn, args: Vec<Val>, st: &mut State) -> Res {
        let mut fr: Frame = vec![None; f.body.locals];
        if !f.olds.is_empty() && self.defs.is_none() {
            self.params(&f.params, &args, st, &mut fr)?;
            self.fill_olds(&f.olds, st, &mut fr)?;
        }
        self.enter(&f.params, args, &f.body.expr, st, &mut fr)
    }

    fn params(&mut self, ps: &'a [Pat], args: &[Val], st: &mut State, fr: &mut Frame) -> Res<()> {
        for (p, v) in ps.iter().zip(args) {
            let place = self.temp(st, v.clone(), &p.ty);
            self.bind(p, &place, st, fr)?;
        }
        Ok(())
    }

    fn enter(
        &mut self,
        ps: &'a [Pat],
        args: Vec<Val>,
        body: &'a Expr,
        st: &mut State,
        fr: &mut Frame,
    ) -> Res {
        self.params(ps, &args, st, fr)?;
        let since = self.exits.len();
        let v = self.eval(body, st, fr)?;
        let ways = self.returns(since, st.clone(), v, body.span);
        let (next, v) = self.merge(ways.into_iter().map(|x| (x.state, x.val)).collect());
        *st = next;
        Ok(v)
    }

    /// Calls a function or closure.
    pub fn call_value(
        &mut self,
        f: Val,
        args: Vec<Val>,
        ty: &Ty,
        st: &mut State,
        span: Span,
    ) -> Res {
        if st.dead {
            return Ok(self.dead());
        }
        match f {
            Val::Fn(id) => self.call(id, args, st, span),
            Val::Closure(id, kept) => {
                if self.too_deep() {
                    return stop(span, "closures that call each other");
                }
                let code = &self.program.closures[id];
                let mut fr: Frame = vec![None; code.locals.end];
                for k in kept.iter() {
                    fr[k.local] = Some(k.slot);
                }
                self.stack.push(self.root);
                // A closure that `std` made is part of what the program called there.
                let site = if self.graph.in_std(code.body.span) { self.site.clone() } else { None };
                let outer = std::mem::replace(&mut self.site, site);
                let r = self.enter(&code.params, args, &code.body, st, &mut fr);
                self.stack.pop();
                self.site = outer;
                r
            }
            Val::Ref(p) => {
                let f = self.read(st, &p, span)?;
                self.call_value(f, args, ty, st, span)
            }
            Val::Dyn(f, _) => self.call_value(*f, args, ty, st, span),
            Val::Unknown(why) => stop(span, why),
            _ => self.forget(st, &args, ty, span),
        }
    }

    /// Calls something that nothing is known about.
    pub fn forget(&mut self, st: &mut State, args: &[Val], ty: &Ty, span: Span) -> Res {
        for v in args {
            self.change(st, v, span)?;
        }
        if self.defs.is_none() {
            let since = self.writes.len();
            self.try_closures(st, args, span)?;
            // `change` has noted all of these.
            self.writes.truncate(since);
        }
        if *ty == Ty::Never {
            self.kill(st);
            return Ok(self.dead());
        }
        self.any(st, ty, span)
    }

    /// Forgets everything that can be changed through a value.
    fn change(&mut self, st: &mut State, v: &Val, span: Span) -> Res<()> {
        match v {
            Val::Ref(p) | Val::Iter(Src::Mut(p), ..) => {
                let old = self.read(st, p, span)?;
                self.change(st, &old, span)?;
                let items = matches!(p.ty, Ty::Slice(_) | Ty::Array(..));
                let new = self.like(st, &old, items, span)?;
                self.write(st, p, new, span)
            }
            Val::Tuple(vs) | Val::Adt(_, _, vs) => {
                vs.iter().try_for_each(|v| self.change(st, v, span))
            }
            Val::Either(_, all) => {
                all.iter().flat_map(|a| &a.2).try_for_each(|v| self.change(st, v, span))
            }
            Val::Dyn(v, _) => self.change(st, v, span),
            Val::Closure(_, kept) => {
                for k in kept.clone().iter().filter(|k| k.changes) {
                    let p = Place { slot: k.slot, path: Vec::new(), ty: Ty::Never };
                    self.change(st, &Val::Ref(p), span)?;
                }
                Ok(())
            }
            Val::Unknown(why) => stop(span, *why),
            _ => Ok(()),
        }
    }

    /// Whether a value of the type can come out of nowhere.
    fn free(&self, ty: &Ty) -> bool {
        self.plain(ty)
            || match ty {
                Ty::Tuple(ts) => ts.iter().all(|t| self.free(t)),
                Ty::Closure(..) | Ty::Fn(..) => true,
                Ty::Adt(id, _) => match &self.program.adts[*id].variants[..] {
                    [only] => only.fields.iter().all(|f| self.free(&f.1)),
                    _ => false,
                },
                _ => false,
            }
    }

    /// Calls a function that has a contract, and relies on nothing else.
    fn contracted(&mut self, id: FnId, args: Vec<Val>, st: &mut State, span: Span) -> Res {
        let f = &self.program.fns[id];
        // Another function relies on every value to be whole.
        for own in self.open.clone() {
            for (p, v) in f.params.iter().zip(&args) {
                if self.defs.is_none() && self.holds(&p.ty, own) {
                    let holds = self.sound(st, v, &p.ty, own, span)?;
                    let name = &self.program.adts[own].name;
                    let message = format!("a `{name}` may break its invariant during this call");
                    self.check(st, &holds, Problem::new(span, message));
                }
            }
        }
        let mut frames = Vec::new();
        let mut allowed: Option<Vec<Place>> = None;
        for c in &f.contracts {
            let mut fr = self.open_contract(c, &args, st)?;
            for r in &c.requires {
                let message = format!("`{}` requires `{}`, which may not hold", f.name, r.text);
                let problem = Problem::new(span, message).see(r.expr.span, "required here");
                self.prove_clause(r, st, &fr, problem)?;
            }
            self.fill_olds(&c.olds, st, &mut fr)?;
            if let Some(m) = &c.modifies {
                allowed.get_or_insert(self.modified(m, st, &fr)?);
            }
            frames.push(fr);
        }
        if self.defs.is_none()
            && self.graph.together(id, self.root)
            && let Some(before) = self.measure.clone()
        {
            let declared = f.contracts.iter().zip(&frames).find(|c| c.0.decreases.is_some());
            match declared {
                Some((c, fr)) => {
                    let d = c.decreases.as_ref().unwrap();
                    let fr = fr.clone();
                    let now = self.measure(d, st, &fr, true)?;
                    self.decreased(st, d, &now, &before, span, "this call", &fr)?;
                }
                None => {
                    let message =
                        format!("this may never end, because `{}` has no `decreases`", f.name);
                    self.check(st, &no(), Problem::new(span, message));
                }
            }
        }

        let trusted = f.foreign.is_some() || self.graph.trusted(id);
        let v = if f.std && !self.graph.recursive(id) {
            match trusted {
                true => self.trust(id, st, &args, span)?,
                false => self.attempt(id, &args, st, span)?,
            }
        } else if !self.free(&f.body.ty) {
            // The reference that it gives leads somewhere that only its code knows.
            if self.graph.recursive(id) {
                return stop(span, format!("`{}`, which gives a `&mut` reference", f.name));
            }
            self.attempt(id, &args, st, span)?
        } else {
            match allowed {
                Some(places) => {
                    for p in places {
                        let old = self.read(st, &p, span)?;
                        let items = matches!(p.ty, Ty::Slice(_) | Ty::Array(..));
                        let new = self.like(st, &old, items, span)?;
                        self.write(st, &p, new, span)?;
                    }
                }
                None => args.iter().try_for_each(|v| self.change(st, v, span))?,
            }
            if f.body.ty == Ty::Never {
                self.kill(st);
                return Ok(self.dead());
            }
            self.any(st, &f.body.ty, span)?
        };
        if st.dead {
            return Ok(self.dead());
        }
        // While this group of functions is being proved, a contract cannot rely on it.
        if self.defs.is_some() && self.graph.together(id, self.root) {
            return Ok(v);
        }
        for (c, mut fr) in f.contracts.iter().zip(frames) {
            if let Some(r) = c.result {
                fr[r] = Some(self.slot(st, v.clone()));
            }
            for e in &c.ensures {
                self.assume_clause(e, st, &fr)?;
            }
        }
        // The outcome is what a contract gets when it calls the same function.
        if self.defs.is_none()
            && self.graph.recursive(id)
            && let Ok(Some(same)) = self.definition(id, &args, span)
            && let Ok(x) = self.term(&v, span)
        {
            self.assume(st, &eq(&x, &same));
        }
        Ok(v)
    }

    /// The places that a `modifies` lists.
    fn modified(&mut self, m: &'a Modifies, st: &mut State, fr: &Frame) -> Res<Vec<Place>> {
        let outer = self.defs.replace(Vec::new());
        let r = m.places.iter().map(|e| {
            let p = self.place(e, st, &mut fr.clone())?;
            // `self` stands for everything behind it.
            Ok(match self.read(st, &p, e.span)? {
                Val::Ref(to) => to,
                _ => p,
            })
        });
        let r = r.collect();
        self.defs = outer;
        r
    }

    // Functions that call themselves, inside of contracts

    fn defined_call(&mut self, id: FnId, args: Vec<Val>, st: &mut State, span: Span) -> Res {
        let f = &self.program.fns[id];
        let Some(x) = self.definition(id, &args, span)? else {
            return stop(span, format!("`{}`, which calls itself, in a contract", f.name));
        };
        for c in &f.contracts {
            let fr = self.open_contract(c, &args, st)?;
            for r in &c.requires {
                let holds = self.whole_clause(r, st, &fr)?;
                let message = format!("`{}` requires `{}`, which may not hold", f.name, r.text);
                let problem = Problem::new(span, message).see(r.expr.span, "required here");
                self.check(st, &holds, problem);
            }
        }
        // An equation only counts for calls that get closer to the end.
        if let Some((of, before)) = self.unfolding.last().cloned()
            && self.graph.together(id, of)
            && let Some(c) = f.contracts.iter().find(|c| c.decreases.is_some())
        {
            let d = c.decreases.as_ref().unwrap();
            let fr = self.open_contract(c, &args, st)?;
            let now = self.measure(d, st, &fr, true)?;
            self.decreased(st, d, &now, &before, span, "this call", &fr)?;
        }
        // Its own proof shows that what it gives fits its type.
        if !self.graph.together(id, self.root) {
            self.facts(st, &x, &f.body.ty, span)?;
        }
        Ok(Val::T(x, f.body.ty.clone()))
    }

    /// What a function that calls itself gives, in the solver's own terms.
    fn definition(&mut self, id: FnId, args: &[Val], span: Span) -> Res<Option<Term>> {
        let f = &self.program.fns[id];
        let simple = f.params.iter().all(|p| self.plain(&p.ty)) && self.plain(&f.body.ty);
        let ends = f.contracts.iter().any(|c| c.decreases.is_some());
        if !simple || !ends || f.std || !matches!(f.body.ty, Ty::Int(_) | Ty::Bool) {
            return Ok(None);
        }
        let mut terms = Vec::new();
        for v in args {
            let v = match v {
                Val::Ref(_) => return Ok(None),
                v => v,
            };
            terms.push(self.term(v, span)?);
        }
        if !self.defined.contains_key(&id) {
            let bound = std::mem::take(&mut self.bound);
            let r = self.define(id);
            self.bound = bound;
            r?;
        }
        let name = &self.defined[&id];
        Ok(Some(t(format!("({name} {})", terms.join(" ")))))
    }

    /// Tells the solver what a function does, as an equation for each call that matters.
    fn define(&mut self, id: FnId) -> Res<()> {
        let f = &self.program.fns[id];
        let span = f.body.expr.span;
        let mut sorts = Vec::new();
        for p in &f.params {
            sorts.push(self.sort(&p.ty, span)?);
        }
        let out = self.sort(&f.body.ty, span)?;
        let x = self.unknown("Int");
        let name: Term = t(format!("f{x}"));
        self.declare(&name);
        self.send(&format!("(declare-fun {name} ({}) {out})", sorts.join(" ")));
        self.defined.insert(id, name.clone());
        if let Some(rule) = self.unfolded(id, &name, &sorts)? {
            self.send(&rule);
        }
        Ok(())
    }

    /// The equation between a call and the body. The body is only read, so whatever it needs from
    /// outside of simple expressions means that nothing is said.
    fn unfolded(&mut self, id: FnId, name: &Term, sorts: &[String]) -> Res<Option<String>> {
        let f = &self.program.fns[id];
        let span = f.body.expr.span;
        let vars: Vec<Term> = (0..sorts.len()).map(|i| t(format!("p{i}_{name}"))).collect();
        let mut st = State { slots: Vec::new(), path: yes(), dead: false, turn: 0 };
        let mut args = Vec::new();
        for (p, x) in f.params.iter().zip(&vars) {
            args.push(Val::T(x.clone(), p.ty.clone()));
        }
        self.unfolding.push((id, Vec::new()));
        let before = std::mem::take(&mut self.outside);
        let outer = self.defs.replace(Vec::new());
        let r = self.unfold(f, args, &mut st);
        let defs = std::mem::replace(&mut self.defs, outer).unwrap();
        self.unfolding.pop();
        let clean = std::mem::replace(&mut self.outside, before) == 0;
        let (needs, v) = match r {
            Ok(x) if clean && !st.dead => x,
            _ => return Ok(None),
        };
        let v = self.term(&v, span)?;
        let mut when = needs;
        for (p, x) in f.params.iter().zip(&vars) {
            if let Ty::Int(ty) = bare(&p.ty) {
                when.push(self.fits(x, *ty));
            }
        }
        // It only says something where the body does not panic.
        when.extend(defs.into_iter().map(|d| d.0));
        let vars: Vec<String> = vars.iter().zip(sorts).map(|(v, s)| format!("({v} {s})")).collect();
        let names: Vec<&str> = vars.iter().map(|v| v[1..].split(' ').next().unwrap()).collect();
        let call = format!("({name} {})", names.join(" "));
        Ok(Some(format!(
            "(assert (forall ({}) (! {} :pattern ({call}))))",
            vars.join(" "),
            implies(&and(when), &t(format!("(= {call} {v})")))
        )))
    }

    /// Runs a body with the variables of its equation. Also gives what it requires.
    fn unfold(&mut self, f: &'a Fn, args: Vec<Val>, st: &mut State) -> Res<(Vec<Term>, Val)> {
        let mut needs = Vec::new();
        for c in &f.contracts {
            let fr = self.open_contract(c, &args, st)?;
            for q in &c.requires {
                needs.push(self.whole_clause(q, st, &fr)?);
            }
            if let Some(d) = &c.decreases {
                let now = self.measure(d, st, &fr, true)?;
                self.unfolding.last_mut().unwrap().1 = now;
            }
        }
        let depth = self.stack.len();
        let v = self.run(f, args, st);
        self.stack.truncate(depth);
        Ok((needs, v?))
    }

    // The function to prove

    pub fn prove(&mut self, proof: &Proof) -> Res<()> {
        let id = self.root;
        let f = &self.program.fns[id];
        let mut st = State { slots: Vec::new(), path: yes(), dead: false, turn: 0 };
        let mut args = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            // Services come after the parameters that were written.
            let name = proof.names.get(i).map_or("", String::as_str);
            let v = match &p.ty {
                Ty::Ref(true, inner) => {
                    let v = self.any(&st, inner, p.span)?;
                    self.show(&st, name, &v, inner, 0)?;
                    Val::Ref(self.temp(&mut st, v, inner))
                }
                ty => {
                    let v = self.any(&st, ty, p.span)?;
                    self.show(&st, name, &v, ty, 0)?;
                    v
                }
            };
            args.push(v);
        }
        // Whoever calls it makes sure of the invariants, and from here on they may break.
        if let Some(own) = f.own {
            for (p, v) in f.params.iter().zip(&args) {
                let holds = match self.sound(&st, v, &p.ty, own, p.span) {
                    Ok(h) => h,
                    Err(_) => continue,
                };
                self.assume(&st, &holds);
            }
            self.open.push(own);
        }
        let mut frames = Vec::new();
        let mut limits = Vec::new();
        for c in &f.contracts {
            let mut fr = self.open_contract(c, &args, &mut st)?;
            for r in &c.requires {
                self.assume_clause(r, &st, &fr)?;
            }
            self.fill_olds(&c.olds, &mut st, &mut fr)?;
            if let Some(m) = &c.modifies {
                let allowed = self.modified(m, &mut st, &fr)?;
                for (i, name) in &m.params {
                    if let Val::Ref(p) = &args[*i] {
                        let before = self.read(&st, p, m.span)?;
                        limits.push((m, name, p.clone(), before, allowed.clone()));
                    }
                }
            }
            frames.push(fr);
        }
        let nothing =
            Problem::new(proof.span, format!("no arguments fit what `{}` requires", f.name));
        let count = self.problems.len();
        self.ask(&no(), nothing.clone(), &[]);
        if self.problems.len() == count {
            self.problems.push(nothing);
            return Ok(());
        }
        self.problems.truncate(count);
        for (c, fr) in f.contracts.iter().zip(&frames) {
            if let Some(d) = &c.decreases {
                let now = self.measure(d, &st, &fr.clone(), true)?;
                self.measure.get_or_insert(now);
            }
        }

        let mut fr: Frame = vec![None; f.body.locals];
        if !f.olds.is_empty() {
            self.params(&f.params, &args, &mut st, &mut fr)?;
            self.fill_olds(&f.olds, &mut st, &mut fr)?;
        }
        self.params(&f.params, &args, &mut st, &mut fr)?;
        self.stack.push(id);
        let v = self.eval(&f.body.expr, &mut st, &mut fr)?;
        let end = last(&f.body.expr);
        let mut ways = self.returns(0, st, v, end);
        if ways.len() > 6 {
            let all = ways.into_iter().map(|x| (x.state, x.val)).collect();
            let (state, val) = self.merge(all);
            ways = vec![Exit { target: Target::Return, state, val, span: end }];
        }
        for x in ways {
            self.finish(f, x, &args, &frames, &limits)?;
        }
        Ok(())
    }

    /// Checks what a function promises at one place where it returns.
    fn finish(
        &mut self,
        f: &'a Fn,
        x: Exit,
        args: &[Val],
        frames: &[Frame],
        limits: &[(&'a Modifies, &String, Place, Val, Vec<Place>)],
    ) -> Res<()> {
        let Exit { state: mut st, val, span, .. } = x;
        if st.dead {
            return Ok(());
        }
        if let Some(own) = f.own {
            for i in &f.keeps {
                if let Val::Ref(p) = &args[*i] {
                    let now = self.read(&st, p, span)?;
                    self.keeps(&st, &now, own, Some(&f.name), span)?;
                }
            }
            for (i, (p, v)) in f.params.iter().zip(args).enumerate() {
                if matches!(p.ty, Ty::Ref(true, _)) && !f.keeps.contains(&i) {
                    let holds = self.sound(&st, v, &p.ty, own, span)?;
                    let message = "this may leave a value that breaks its invariant";
                    self.check(&st, &holds, Problem::new(span, message));
                }
            }
            self.keeps_all(&st, &val, &f.body.ty, own, &f.name, span)?;
        }
        for (c, fr) in f.contracts.iter().zip(frames) {
            let mut fr = fr.clone();
            if let Some(r) = c.result {
                fr[r] = Some(self.slot(&mut st, val.clone()));
                if let Ty::Int(_) | Ty::Bool = f.body.ty
                    && let Ok(v) = self.term(&val, span)
                {
                    self.inputs.insert(0, ("result".into(), v));
                }
            }
            for e in &c.ensures {
                let message = format!("`{}` may not ensure `{}`", f.name, e.text);
                let problem = Problem::new(e.expr.span, message).see(span, "when it returns here");
                self.prove_clause(e, &st, &fr, problem)?;
            }
            self.inputs.retain(|i| i.0 != "result");
        }
        for (m, name, p, before, allowed) in limits {
            let mut old = st.clone();
            let log = self.writes.len();
            self.write(&mut old, p, before.clone(), span)?;
            for a in allowed.iter().filter(|a| a.slot == p.slot) {
                let now = self.read(&st, a, span)?;
                self.write(&mut old, a, now, span)?;
            }
            self.writes.truncate(log);
            let (a, b) = (self.read(&old, p, span)?, self.read(&st, p, span)?);
            let same = self.same(&mut st, &a, &b, &p.ty, false, span)?;
            let message = format!(
                "`{}` may change a part of `{name}` that its `modifies` does not list",
                f.name
            );
            self.check(&st, &same, Problem::new(m.span, message).see(span, "when it returns here"));
        }
        Ok(())
    }

    /// Keeps the parts of an argument that a message can show.
    fn show(&mut self, st: &State, name: &str, v: &Val, ty: &Ty, deep: usize) -> Res<()> {
        let span = Span::default();
        let of = bare(ty).clone();
        let Val::T(x, _) = v else { return Ok(()) };
        match &of {
            Ty::Int(_) | Ty::Bool => self.inputs.push((name.to_string(), x.clone())),
            Ty::Str | Ty::String => {
                self.inputs.push((format!("{name}.len()"), t(format!("(size {x})"))));
            }
            Ty::Vec(one) | Ty::Slice(one) | Ty::Array(one, _) => {
                let len = self.len_of(x, &of, span)?;
                if !matches!(of, Ty::Array(..)) {
                    self.inputs.push((format!("{name}.len()"), len.clone()));
                }
                if let Ty::Int(_) | Ty::Bool = **one {
                    for i in 0..SHOWN_ITEMS {
                        let step = Step::Index(num(i as i128));
                        if let Val::T(x, _) = self.get(st, v, &step, span)? {
                            self.inputs.push((format!("{name}[{i}]"), x));
                        }
                    }
                }
            }
            Ty::Adt(id, _) if deep < 2 && !self.closed(*id) => {
                let program = self.program;
                if let [only] = &program.adts[*id].variants[..] {
                    for (i, (field, ty)) in only.fields.iter().enumerate() {
                        let part = self.get(st, v, &Step::Field(of.clone(), 0, i), span)?;
                        self.show(st, &format!("{name}.{field}"), &part, ty, deep + 1)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Whether two values are equal. With `asks`, types with their own `eq` are asked.
    pub fn same(
        &mut self,
        st: &mut State,
        a: &Val,
        b: &Val,
        ty: &Ty,
        asks: bool,
        span: Span,
    ) -> Res<Term> {
        if let Val::Ref(p) = a {
            let a = self.read(st, p, span)?;
            return self.same(st, &a, b, ty, asks, span);
        }
        if let Val::Ref(p) = b {
            let b = self.read(st, p, span)?;
            return self.same(st, a, &b, ty, asks, span);
        }
        let ty = bare(ty).clone();
        if asks && let Some(f) = self.glue(&ty, ahom_check::ty::Cap::Eq) {
            let v = self.call(f, vec![a.clone(), b.clone()], st, span)?;
            return if st.dead { Ok(yes()) } else { self.int(&v, span) };
        }
        if a == b && !(asks && self.has_float(&ty)) {
            return Ok(yes());
        }
        let list = |s: &Self| s.plain(&ty) && s.exact(&ty, asks);
        if list(self) {
            let (a, b) = (self.term(a, span)?, self.term(b, span)?);
            return Ok(eq(&a, &b));
        }
        match &ty {
            Ty::Float(_) => {
                let (a, b) = (self.term(a, span)?, self.term(b, span)?);
                Ok(if asks { t(format!("(fp.eq {a} {b})")) } else { eq(&a, &b) })
            }
            Ty::Tuple(ts) => {
                let mut all = Vec::new();
                for (i, f) in ts.iter().enumerate() {
                    let step = Step::Field(ty.clone(), 0, i);
                    let x = self.get(st, a, &step, span)?;
                    let y = self.get(st, b, &step, span)?;
                    all.push(self.same(st, &x, &y, f, asks, span)?);
                }
                Ok(and(all))
            }
            Ty::Adt(id, _) => {
                if self.closed(*id) || self.holds_itself(*id) {
                    return stop(span, "comparing values of a type that holds itself");
                }
                let program = self.program;
                let mut any = Vec::new();
                for (variant, v) in program.adts[*id].variants.iter().enumerate() {
                    let is = [
                        self.is_variant(a, &ty, variant, span)?,
                        self.is_variant(b, &ty, variant, span)?,
                    ];
                    let is = and(is);
                    if &*is == "false" {
                        continue;
                    }
                    let mut inside = self.when(st, &is);
                    let mut all = vec![is];
                    for (i, (_, f)) in v.fields.iter().enumerate() {
                        let step = Step::Field(ty.clone(), variant, i);
                        let x = self.get(&inside, a, &step, span)?;
                        let y = self.get(&inside, b, &step, span)?;
                        all.push(self.same(&mut inside, &x, &y, f, asks, span)?);
                    }
                    any.push(and(all));
                }
                Ok(or(any))
            }
            Ty::Vec(of) | Ty::Slice(of) | Ty::Array(of, _) => {
                let (x, y) = (self.term(a, span)?, self.term(b, span)?);
                let (n, m) = (self.len_of(&x, &ty, span)?, self.len_of(&y, &ty, span)?);
                let i = self.variable();
                let inside = and([less(&num(0), &i, true), less(&i, &n, false)]);
                self.bound.push(i.clone());
                let mut st = self.when(st, &inside);
                let step = Step::Index(i.clone());
                let r = self
                    .get(&st, &Val::T(x, ty.clone()), &step, span)
                    .and_then(|p| Ok((p, self.get(&st, &Val::T(y, ty.clone()), &step, span)?)))
                    .and_then(|(p, q)| self.same(&mut st, &p, &q, of, asks, span));
                self.bound.pop();
                let all = t(format!("(forall (({i} Int)) {})", implies(&inside, &r?)));
                Ok(and([eq(&n, &m), all]))
            }
            _ => stop(span, "comparing these values"),
        }
    }

    fn holds_itself(&self, id: AdtId) -> bool {
        let vs = &self.program.adts[id].variants;
        vs.iter().flat_map(|v| &v.fields).any(|f| self.holds(&f.1, id))
    }

    fn has_float(&self, ty: &Ty) -> bool {
        !self.exact(ty, true)
    }

    /// Whether two values of the type are equal exactly if the solver's terms for them are.
    fn exact(&self, ty: &Ty, asks: bool) -> bool {
        fn look(s: &Exec, ty: &Ty, asks: bool, seen: &mut Vec<AdtId>) -> bool {
            match ty {
                Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::String => true,
                Ty::Float(_) => !asks,
                Ty::Ref(_, t) | Ty::Box(t) => look(s, t, asks, seen),
                Ty::Tuple(ts) => ts.iter().all(|t| look(s, t, asks, seen)),
                Ty::Adt(id, _) => {
                    if seen.contains(id) {
                        return true;
                    }
                    seen.push(*id);
                    !(asks && s.glue(ty, ahom_check::ty::Cap::Eq).is_some())
                        && s.program.adts[*id]
                            .variants
                            .iter()
                            .flat_map(|v| &v.fields)
                            .all(|f| look(s, &f.1, asks, seen))
                }
                // Without `asks`, these are only compared to see whether they were left alone.
                Ty::Vec(_) | Ty::Slice(_) | Ty::Array(..) => false,
                _ => !asks,
            }
        }
        look(self, ty, asks, &mut Vec::new())
    }
}

/// Where the value of a body comes from.
fn last(e: &Expr) -> Span {
    use ahom_check::tir::ExprKind;
    match &e.kind {
        ExprKind::Block(_, Some(e)) => last(e),
        _ => e.span,
    }
}
