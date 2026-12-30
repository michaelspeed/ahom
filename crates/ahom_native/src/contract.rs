//! Contracts, which are checked while the program runs. The interpreter does the same, and says
//! the same when something is wrong.

use crate::data::param_types;
use crate::expr::Res;
use crate::frame::{At, End, Gen, Want};
use crate::layout::reg;
use crate::scan::FrameId;
use ahom_check::tir::{Bind, Clause, Expr, LocalId, LoopCheck, PatKind};
use ahom_check::ty::Ty;
use ahom_syntax::Span;
use cranelift_codegen::ir::{InstBuilder, Value, condcodes::IntCC, types};
use std::collections::HashMap;

impl Gen<'_, '_, '_> {
    fn quieter(&mut self, by: i64) {
        let id = self.cx.globals.quiet;
        let v = self.global(id);
        let v = self.b.ins().iadd_imm(v, by);
        self.set_global(id, v);
    }

    /// Computes a clause. Gives 1 if it is false.
    fn holds(&mut self, c: &Clause) -> Res<Value> {
        self.rt("witness_reset", &[]);
        self.quieter(1);
        let v = self.scalar(&c.expr, types::I8)?;
        self.quieter(-1);
        Ok(self.b.ins().icmp_imm(IntCC::Equal, v, 0))
    }

    /// Adds the values that a false condition talks about.
    fn add_shown(&mut self, out: At, c: &Clause) -> Res {
        for (text, e) in &c.shown {
            let p = self.place(e)?;
            let (at, ty) = self.whole(p, &e.ty);
            let (name, len) = self.text(text);
            let args = [name, len, self.desc(&ty), self.addr(at)];
            self.rt("show", &args);
        }
        let out = self.addr(out);
        self.rt("shown", &[out]);
        Ok(())
    }

    fn message(&mut self) -> At {
        let out = self.slot_of(&Ty::String);
        self.empty(out, 1);
        out
    }

    fn stop(&mut self, message: At, at: Value, note: &str, other: Option<Value>) {
        let message = self.addr(message);
        let (note, len) = self.text(note);
        let other = other.unwrap_or(at);
        self.rt("fail", &[message, at, note, len, other]);
    }

    /// Stops the program if a clause was false. The other place is where the clause is, or `site`.
    fn stop_if(
        &mut self,
        bad: Value,
        message: &str,
        c: &Clause,
        at: Option<Value>,
        note: &str,
        site: Option<Value>,
    ) -> Res {
        let mut done = Ok(());
        self.guard(bad, |g| {
            let out = g.message();
            g.add_text(out, message);
            done = g.add_shown(out, c);
            let here = g.loc(c.expr.span);
            g.stop(out, at.unwrap_or(here), note, Some(site.unwrap_or(here)));
        });
        done
    }

    pub fn assert(&mut self, c: &Clause, span: Span) -> Res {
        let v = self.scalar(&c.expr, types::I8)?;
        let bad = self.b.ins().icmp_imm(IntCC::Equal, v, 0);
        let message = match &c.refined {
            Some((alias, _)) => {
                let needed = c.text.rsplit("` where `").next().unwrap();
                format!("this value is not a `{alias}`, which needs `{needed}`")
            }
            None => format!("assertion failed: {}", c.text),
        };
        let mut done = Ok(());
        self.guard(bad, |g| {
            let out = g.message();
            g.add_text(out, &message);
            done = g.add_shown(out, c);
            let at = g.loc(span);
            g.stop(out, at, "", None);
        });
        done
    }

    /// Computes what a `decreases` says.
    fn measure(&mut self, c: &Clause) -> Res<(At, Ty)> {
        self.quieter(1);
        let v = self.operand(&c.expr)?;
        self.quieter(-1);
        Ok(v)
    }

    pub fn loop_check(&mut self, c: &LoopCheck) -> Res {
        let (go, done) = (self.b.create_block(), self.b.create_block());
        let quiet = self.global(self.cx.globals.quiet);
        self.b.ins().brif(quiet, done, &[], go, &[]);
        self.b.switch_to_block(go);
        for i in &c.invariants {
            let bad = self.holds(i)?;
            let message = format!("the loop broke `invariant {}`", i.text);
            self.stop_if(bad, &message, i, None, "", None)?;
        }
        if let Some(d) = &c.decreases {
            let (at, ty) = self.measure(d)?;
            let last = self.slots[&c.last];
            let args = [
                self.addr(last),
                self.name(&d.text),
                self.desc(&ty),
                self.addr(at),
                self.loc(d.expr.span),
            ];
            self.rt("loop_measure", &args);
        }
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(done);
        Ok(())
    }

    /// Remembers what `old(..)` stands for.
    pub fn fill_olds(&mut self, olds: &[(LocalId, Expr)]) -> Res {
        self.quieter(1);
        for (id, e) in olds {
            let p = self.place(e)?;
            let to = self.slot_of(&e.ty);
            let args = [self.desc(&e.ty), self.addr(p.at), self.addr(to)];
            self.rt("snapshot", &args);
            self.register(to, &e.ty, End::Release);
            self.slots.insert(*id, to);
        }
        self.quieter(-1);
        Ok(())
    }

    /// What others call instead of a function with contracts.
    pub fn watched(&mut self, i: usize) -> Res {
        let f = &self.cx.p.fns[i];
        let tys = param_types(f);
        self.returns(&f.body.ty);
        let params = std::mem::take(&mut self.params);
        let (own_id, site_id) = (self.cx.globals.own, self.cx.globals.site);
        let site = self.global(site_id);
        let caller = self.global(own_id);
        self.own = Some(caller);
        let own = self.int(f.own.map_or(0, |a| a as i64 + 1));
        self.set_global(own_id, own);
        let quiet = self.global(self.cx.globals.quiet);
        let (check, skip) = (self.b.create_block(), self.b.create_block());
        self.b.ins().brif(quiet, skip, &[], check, &[]);
        self.b.switch_to_block(skip);
        let v = self.call(self.cx.plain[i], &params, &f.body.ty, self.ret);
        let exit = self.exit;
        self.jump(exit, v);
        self.b.switch_to_block(check);

        let mut frames = Vec::new();
        let mut measured = 0;
        for (j, c) in f.contracts.iter().enumerate() {
            self.frame = FrameId::Contract(i, j);
            self.slots = HashMap::new();
            for ((p, v), ty) in c.params.iter().zip(&params).zip(&tys) {
                let at = match reg(ty) {
                    Some(r) => self.var(r, *v),
                    None => {
                        // The function may use up its arguments, so this is a copy.
                        let to = self.slot_of(ty);
                        self.read(At::Mem(*v, 0), ty, false, Want::Mem(to));
                        self.register(to, ty, End::Drop);
                        to
                    }
                };
                if let PatKind::Bind(id, Bind::Copy | Bind::Move, None) = p.kind
                    && reg(ty).is_none()
                {
                    self.slots.insert(id, at);
                } else {
                    self.bind(p, at.into(), true);
                }
            }
            for r in &c.requires {
                let bad = self.holds(r)?;
                let message = format!("`{}` requires `{}`", f.name, r.text);
                self.stop_if(bad, &message, r, Some(site), "required here", None)?;
            }
            if let Some(d) = &c.decreases {
                let (at, ty) = self.measure(d)?;
                let args = [
                    self.int(i as i64),
                    self.name(&f.name),
                    self.name(&d.text),
                    self.desc(&ty),
                    self.addr(at),
                    site,
                    self.loc(d.expr.span),
                ];
                self.rt("call_measure", &args);
                measured += 1;
            }
            self.fill_olds(&c.olds)?;
            let mut before = Vec::new();
            if let Some(m) = &c.modifies {
                for (n, name) in &m.params {
                    if !matches!(tys[*n], Ty::Ref(..)) {
                        continue;
                    }
                    let at = match reg(&tys[*n]) {
                        Some(r) => self.var(r, params[*n]),
                        None => At::Mem(params[*n], 0),
                    };
                    let args = [self.desc(&tys[*n]), self.addr(at)];
                    before.push((name.clone(), self.rt("before", &args)));
                }
                self.quieter(1);
                for e in &m.places {
                    let p = self.place(e)?;
                    let n = p.meta.unwrap_or_else(|| self.int(0));
                    let (d, a) = (self.desc(&e.ty), self.addr(p.at));
                    for (_, b) in &before {
                        self.rt("open", &[*b, d, a, n]);
                    }
                }
                self.quieter(-1);
            }
            frames.push((j, std::mem::take(&mut self.slots), before));
        }

        let result = match self.ret {
            Want::Reg(r) => {
                let v = self.call(self.cx.plain[i], &params, &f.body.ty, Want::Reg(r)).unwrap();
                let at = self.slot_of(&f.body.ty);
                self.store(at, v);
                at
            }
            Want::Mem(at) => {
                self.call(self.cx.plain[i], &params, &f.body.ty, self.ret);
                at
            }
        };

        for _ in 0..measured {
            self.rt("call_measured", &[]);
        }
        if let Some(adt) = f.own {
            // Calls between functions of the same type may see an invariant that does not hold yet.
            let same = self.b.ins().icmp(IntCC::Equal, caller, own);
            let (go, done) = (self.b.create_block(), self.b.create_block());
            self.b.ins().brif(same, done, &[], go, &[]);
            self.b.switch_to_block(go);
            let by = self.name(&f.name);
            let invariant = self.cx.invariants[adt].expect("it has some");
            for k in &f.keeps {
                let func = self.func(invariant);
                self.b.ins().call(func, &[params[*k], by, site]);
            }
            let own = self.desc(&Ty::Adt(adt, Vec::new()));
            let args = [self.desc(&f.body.ty), self.addr(result), own, by, site];
            self.rt("keeps", &args);
            self.b.ins().jump(done, &[]);
            self.b.switch_to_block(done);
        }
        for (j, slots, before) in frames {
            let c = &f.contracts[j];
            self.frame = FrameId::Contract(i, j);
            self.slots = slots;
            if let Some(id) = c.result {
                self.slots.insert(id, result);
            }
            for e in &c.ensures {
                let bad = self.holds(e)?;
                let message = format!("`{}` did not ensure `{}`", f.name, e.text);
                self.stop_if(bad, &message, e, None, "called here", Some(site))?;
            }
            for (name, b) in before {
                let path = self.message();
                let p = self.addr(path);
                let changed = self.rt("changed", &[b, p]);
                self.guard(changed, |g| {
                    let out = g.message();
                    g.add_text(out, &format!("`{}` changed `{name}", f.name));
                    g.add_value(out, (path, Ty::String), false, Span::default());
                    g.add_text(out, "`, which its `modifies` does not list");
                    let at = g.loc(c.modifies.as_ref().unwrap().span);
                    g.stop(out, at, "called here", Some(site));
                });
            }
        }
        // The runtime calls functions one after the other from the same place.
        self.set_global(site_id, site);
        let v = match self.ret {
            Want::Reg(r) => Some(self.load(result, r)),
            Want::Mem(_) => None,
        };
        self.finish(v);
        Ok(())
    }

    /// Checks the invariants of the struct whose address comes first. The others are the name of
    /// the function that changed it, which is empty for a new one, and the place to report.
    pub fn invariant(&mut self, adt: usize) -> Res {
        let c = self.cx.p.adts[adt].invariant.as_ref().expect("has some");
        self.frame = FrameId::Invariant(adt);
        self.ret = Want::Mem(At::Mem(self.params[0], 0));
        let [p, by, loc] = self.params[..] else { unreachable!() };
        let at = self.var(types::I64, p);
        self.bind(&c.params[0], at.into(), true);
        for i in &c.requires {
            let bad = self.holds(i)?;
            let mut done = Ok(());
            self.guard(bad, |g| {
                let out = g.message();
                let len = g.load(At::Mem(by, 8), types::I64);
                let (some, none, rest) =
                    (g.b.create_block(), g.b.create_block(), g.b.create_block());
                g.b.ins().brif(len, some, &[], none, &[]);
                g.b.switch_to_block(some);
                g.add_text(out, "`");
                let text = g.load(At::Mem(by, 0), types::I64);
                let o = g.addr(out);
                g.rt("push_str", &[o, text, len]);
                g.add_text(out, &format!("` left a `{}` that", c.name));
                g.b.ins().jump(rest, &[]);
                g.b.switch_to_block(none);
                g.add_text(out, &format!("this `{}`", c.name));
                g.b.ins().jump(rest, &[]);
                g.b.switch_to_block(rest);
                g.add_text(out, &format!(" breaks `invariant {}`", i.text));
                done = g.add_shown(out, i);
                let other = g.loc(i.expr.span);
                g.stop(out, loc, "declared here", Some(other));
            });
            done?;
        }
        self.finish(None);
        Ok(())
    }

    /// Whether a function holds for every item, or for one.
    pub fn quantify(&mut self, all: bool, items: &Expr, f: &Expr) -> Res<Value> {
        let (f_at, f_ty) = self.operand(f)?;
        let start = self.rt("witnesses", &[]);
        let start = self.b.ins().iadd_imm(start, 0);
        let none = self.b.ins().iconst(types::I8, 0);
        let found = self.var(types::I8, none);
        let (params, ret) = self.callable(&f_ty)?;
        let ty = params[0].clone();
        self.walk(items, &mut |g, item, _, exit| {
            // The function gets a copy, because the item may be shown afterwards.
            let arg = match reg(&ty) {
                Some(r) => g.load(item.at, r),
                None => {
                    let to = g.slot_of(&ty);
                    g.read(item.at, &ty, false, Want::Mem(to));
                    g.addr(to)
                }
            };
            g.site(items.span, true);
            let v = g
                .call_on(f_at.into(), &f_ty, &[arg], &params, &ret, Want::Reg(types::I8))?
                .unwrap();
            let hit = g.b.ins().icmp_imm(IntCC::Equal, v, !all as i64);
            let (yes, no) = (g.b.create_block(), g.b.create_block());
            g.b.ins().brif(hit, yes, &[], no, &[]);
            g.b.switch_to_block(yes);
            if all {
                let args = [g.desc(&ty), g.addr(item.at)];
                g.rt("witness", &args);
            } else {
                g.rt("witness_cut", &[start]);
            }
            let one = g.b.ins().iconst(types::I8, 1);
            g.store(found, one);
            g.leave(g.depth() - 1);
            g.b.ins().jump(exit, &[]);
            g.b.switch_to_block(no);
            g.rt("witness_cut", &[start]);
            Ok(())
        })?;
        let v = self.load(found, types::I8);
        Ok(if all { self.b.ins().bxor_imm(v, 1) } else { v })
    }
}
