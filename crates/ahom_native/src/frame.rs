//! The code of one function: its memory, its variables, and what happens when it ends.
//!
//! Values that fit in a register are kept there. All others are in memory, and each expression
//! writes its value to an address that is given to it. A value that has to be dropped is zeroed
//! when it moves away, so dropping what is left never does harm. That is why every slot for such
//! values starts as zeros, and why a `return` can simply drop all of them.

use crate::data::{Cx, fail, param_types};
use crate::debug::Spot;
use crate::layout::{is_nothing, reg};
use crate::scan::FrameId;
use ahom_check::tir::{Bind, LocalId, LoopId, Pat, PatKind};
use ahom_check::ty::{IntTy, Ty};
use ahom_syntax::Span;
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, FuncRef, Function, GlobalValue, InstBuilder, MemFlags, SigRef,
    SourceLoc, StackSlot, StackSlotData, StackSlotKind, Type, Value, condcodes::IntCC, types,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{DataId, FuncId, Module};
use std::collections::HashMap;

/// An address, or a variable that is kept in a register.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum At {
    Stack(StackSlot, i32),
    /// Too large for the stack. The slot holds its address.
    Heap(StackSlot, i32),
    Mem(Value, i32),
    Var(Variable),
}

impl At {
    pub fn add(self, n: u64) -> At {
        match self {
            At::Stack(s, o) => At::Stack(s, o + n as i32),
            At::Heap(s, o) => At::Heap(s, o + n as i32),
            At::Mem(v, o) => At::Mem(v, o + n as i32),
            At::Var(_) => self,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub at: At,
    /// The length of a list or text, or the table of a `dyn Trait`.
    pub meta: Option<Value>,
}

impl From<At> for Place {
    fn from(at: At) -> Place {
        Place { at, meta: None }
    }
}

/// Where the value of an expression goes.
#[derive(Clone, Copy, Debug)]
pub enum Want {
    Reg(Type),
    Mem(At),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum End {
    Drop,
    /// For snapshots, which own what their references lead to.
    Release,
    /// What a loop remembers for its `decreases`.
    Measure,
}

pub struct Loop {
    pub id: LoopId,
    pub want: Want,
    pub exit: Block,
    pub next: Block,
    /// How many scopes there are around its turns.
    pub depth: usize,
}

/// Calls make sure of some room for the function that they call, so it cannot take a lot.
const LARGEST: u64 = 1 << 16;

type Ending = (At, Ty, End);

pub struct Gen<'a, 'f, 'p> {
    pub cx: &'a mut Cx<'p>,
    pub b: FunctionBuilder<'f>,
    pub params: Vec<Value>,
    pub frame: FrameId,
    pub slots: HashMap<LocalId, At>,
    scopes: Vec<Vec<Ending>>,
    /// Everything that a `return` has to end.
    all: Vec<Ending>,
    zeroed: Vec<(At, u64)>,
    heap: Vec<(StackSlot, u64, u64)>,
    pub loops: Vec<Loop>,
    pub ret: Want,
    prologue: Block,
    body: Block,
    /// Ends what is left, for a `return`.
    pub exit: Block,
    done: Block,
    /// Runs once the result is there.
    pub own: Option<Value>,
    funcs: HashMap<FuncId, FuncRef>,
    datas: HashMap<DataId, GlobalValue>,
    bytes: u64,
    trusted: MemFlags,
    /// Holds the address of what the runtime knows about this task, if that is used.
    task: Option<StackSlot>,
}

/// What the runtime knows about each task, in the order of its fields.
#[derive(Clone, Copy)]
pub enum Known {
    Quiet,
    Own,
    Site,
    Floor,
}

impl<'a, 'f, 'p> Gen<'a, 'f, 'p> {
    pub fn new(
        cx: &'a mut Cx<'p>,
        func: &'f mut Function,
        fctx: &'f mut FunctionBuilderContext,
    ) -> Gen<'a, 'f, 'p> {
        let mut b = FunctionBuilder::new(func, fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        let (prologue, body) = (b.create_block(), b.create_block());
        let (exit, done) = (b.create_block(), b.create_block());
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        b.ins().jump(prologue, &[]);
        b.switch_to_block(body);
        let mut trusted = MemFlags::new();
        trusted.set_notrap();
        Gen {
            cx,
            b,
            params,
            frame: FrameId::None,
            slots: HashMap::new(),
            scopes: vec![Vec::new()],
            all: Vec::new(),
            zeroed: Vec::new(),
            heap: Vec::new(),
            loops: Vec::new(),
            ret: Want::Reg(types::I64),
            prologue,
            body,
            exit,
            done,
            own: None,
            funcs: HashMap::new(),
            datas: HashMap::new(),
            bytes: 0,
            trusted,
            task: None,
        }
    }

    /// Takes the address for the result from the parameters, if there is one.
    pub fn returns(&mut self, ty: &Ty) {
        self.ret = match reg(ty) {
            Some(r) => {
                self.b.append_block_param(self.exit, r);
                self.b.append_block_param(self.done, r);
                Want::Reg(r)
            }
            None if is_nothing(ty) => Want::Mem(self.raw_slot(0, 1)),
            None => Want::Mem(At::Mem(self.params.remove(0), 0)),
        };
    }

    /// Ends the function with a value that is there already.
    pub fn finish(&mut self, v: Option<Value>) {
        for (at, ty, end) in self.scopes[0].clone().into_iter().rev() {
            self.finish_value(at, &ty, end, false);
        }
        let done = self.done;
        self.jump(done, v);
        self.b.switch_to_block(self.exit);
        let v = self.b.block_params(self.exit).first().copied();
        for (at, ty, end) in std::mem::take(&mut self.all).into_iter().rev() {
            self.finish_value(at, &ty, end, false);
        }
        self.jump(done, v);
        self.b.switch_to_block(done);
        if let Some(own) = self.own {
            self.set_known(Known::Own, own);
        }
        for (slot, size, align) in self.heap.clone() {
            let p = self.b.ins().stack_load(types::I64, slot, 0);
            let (size, align) = (self.int(size as i64), self.int(align as i64));
            self.rt("free", &[p, size, align]);
        }
        let v: Vec<Value> = self.b.block_params(done).to_vec();
        self.b.ins().return_(&v);
    }

    pub fn end(mut self) -> Result<(), String> {
        self.b.switch_to_block(self.prologue);
        if let Some(slot) = self.task {
            let p = self.rt("task", &[]);
            self.b.ins().stack_store(p, slot, 0);
        }
        for (slot, size, align) in std::mem::take(&mut self.heap) {
            let (size, align) = (self.int(size as i64), self.int(align as i64));
            let p = self.rt("alloc", &[size, align]);
            self.b.ins().stack_store(p, slot, 0);
        }
        for (at, size) in std::mem::take(&mut self.zeroed) {
            self.zero(at, size);
        }
        let body = self.body;
        self.b.ins().jump(body, &[]);
        self.b.seal_all_blocks();
        self.b.finalize();
        if self.bytes > 1 << 30 { Err(fail("a function needs too much memory")) } else { Ok(()) }
    }

    // Functions

    pub fn function(&mut self, i: usize) -> Result<(), String> {
        let f = &self.cx.p.fns[i];
        self.frame = FrameId::Fn(i);
        self.debugged(&f.name, f.std, f.body.expr.span, &f.body.ty);
        self.returns(&f.body.ty);
        if self.cx.has_invariants && self.cx.fns[i] == self.cx.plain[i] {
            self.own = Some(self.known(Known::Own));
            let none = self.int(0);
            self.set_known(Known::Own, none);
        }
        let params = std::mem::take(&mut self.params);
        if let Some(symbol) = &f.foreign {
            let v = self.foreign(symbol, &param_types(f), &params, &f.body.ty)?;
            self.finish(v);
            return Ok(());
        }
        self.enter(&f.params, &params);
        if !f.olds.is_empty() {
            let (go, skip) = (self.b.create_block(), self.b.create_block());
            let quiet = self.known(Known::Quiet);
            self.b.ins().brif(quiet, skip, &[], go, &[]);
            self.b.switch_to_block(go);
            self.fill_olds(&f.olds)?;
            self.b.ins().jump(skip, &[]);
            self.b.switch_to_block(skip);
        }
        let v = self.expr(&f.body.expr, self.ret)?;
        self.finish(v);
        Ok(())
    }

    /// What C calls instead of the function itself.
    pub fn export(&mut self, i: usize) -> Result<(), String> {
        let ty = self.cx.p.fns[i].body.ty.clone();
        self.returns(&ty);
        let params = std::mem::take(&mut self.params);
        let v = self.call(self.cx.fns[i], &params, &ty, self.ret);
        self.finish(v);
        Ok(())
    }

    fn foreign(
        &mut self,
        symbol: &str,
        params: &[Ty],
        args: &[Value],
        ret: &Ty,
    ) -> Result<Option<Value>, String> {
        let mut sig = self.cx.module.make_signature();
        sig.params.extend(params.iter().map(Cx::c_abi));
        sig.returns.extend(reg(ret).map(AbiParam::new));
        let sig = self.b.import_signature(sig);
        let code = match self.cx.exports.get(symbol).copied() {
            Some(id) => {
                let f = self.func(id);
                self.b.ins().func_addr(types::I64, f)
            }
            None => {
                let id = self.cx.foreign(symbol)?;
                self.data(id)
            }
        };
        Ok(self.call_address(code, sig, args, ret, self.ret))
    }

    pub fn constant(&mut self, i: usize) -> Result<(), String> {
        let c = &self.cx.p.consts[i];
        self.frame = FrameId::Const(i);
        self.returns(&c.ty);
        let v = self.expr(&c.expr, self.ret)?;
        self.finish(v);
        Ok(())
    }

    /// Gives the address of a `static`, after computing its value if that did not happen yet.
    pub fn getter(&mut self, i: usize) -> Result<(), String> {
        let ty = &self.cx.p.consts[i].ty;
        self.frame = FrameId::Const(i);
        self.returns(&Ty::Int(IntTy::I64));
        let l = self.cx.layouts.of(ty);
        let (value, ready) = (self.cx.room(l.size, l.align)?, self.cx.room(8, 8)?);
        let (make, done) = (self.b.create_block(), self.b.create_block());
        let at = self.data(ready);
        let known = self.b.ins().atomic_load(types::I64, self.trusted, at);
        if self.cx.has_tasks {
            // Another task may be about to compute it, or do so while this one waits.
            let first = self.b.create_block();
            self.b.ins().brif(known, done, &[], first, &[]);
            self.b.switch_to_block(first);
            self.rt("static_enter", &[]);
            let known = self.global(ready);
            let late = self.b.create_block();
            self.b.ins().brif(known, late, &[], make, &[]);
            self.b.switch_to_block(late);
            self.rt("static_leave", &[]);
            self.b.ins().jump(done, &[]);
        } else {
            self.b.ins().brif(known, done, &[], make, &[]);
        }
        self.b.switch_to_block(make);
        let before = self.rt("static_start", &[]);
        let at = At::Mem(self.data(value), 0);
        self.call(self.cx.consts[i], &[], ty, Want::Mem(at));
        self.rt("static_end", &[before]);
        let one = self.int(1);
        let at = self.data(ready);
        self.b.ins().atomic_store(self.trusted, one, at);
        if self.cx.has_tasks {
            self.rt("static_leave", &[]);
        }
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(done);
        let v = self.data(value);
        self.finish(Some(v));
        Ok(())
    }

    pub fn closure(&mut self, i: usize) -> Result<(), String> {
        let c = &self.cx.p.closures[i];
        self.frame = FrameId::Closure(i);
        self.debugged("closure", false, c.body.span, &c.ret);
        self.returns(&c.ret);
        let env = self.params.remove(0);
        let ty = Ty::Closure(i, Vec::new());
        let l = self.cx.layouts.of(&ty);
        let captures = self.cx.layouts.captures.get(&i).cloned().unwrap_or_default();
        for (j, c) in captures.iter().enumerate() {
            let at = At::Mem(env, l.fields[0][j] as i32);
            let at = match c.how {
                Bind::Ref(_) => At::Mem(self.load(at, types::I64), 0),
                _ => at,
            };
            self.slots.insert(c.local, at);
            self.spot(c.local, &c.ty, at);
        }
        let params = std::mem::take(&mut self.params);
        self.enter(&c.params, &params);
        let v = self.expr(&c.body, self.ret)?;
        self.finish(v);
        Ok(())
    }

    /// Calls the value of type `ty` whose address comes first.
    pub fn thunk(&mut self, ty: &Ty, params: &[Ty], ret: &Ty) -> Result<(), String> {
        self.returns(ret);
        let args = std::mem::take(&mut self.params);
        let at = At::Mem(args[0], 0);
        let v = self.call_on(at.into(), ty, &args[1..], params, ret, self.ret)?;
        self.finish(v);
        Ok(())
    }

    /// Calls a closure that captures nothing.
    pub fn bare(&mut self, i: usize) -> Result<(), String> {
        let ret = self.cx.p.closures[i].ret.clone();
        self.returns(&ret);
        let mut args = std::mem::take(&mut self.params);
        args.insert(0, self.int(8));
        let v = self.call(self.cx.closures[i], &args, &ret, self.ret);
        self.finish(v);
        Ok(())
    }

    /// What the runtime calls first.
    pub fn start(&mut self, tests: &[usize]) -> Result<(), String> {
        let main = self.cx.p.main;
        if !tests.is_empty() {
            self.returns(&Ty::Int(IntTy::I64));
            let picked = self.rt("picked", &[]);
            let zero = self.int(0);
            for (i, t) in tests.iter().enumerate() {
                let (this, next) = (self.b.create_block(), self.b.create_block());
                let here = self.b.ins().icmp_imm(IntCC::Equal, picked, i as i64);
                self.b.ins().brif(here, this, &[], next, &[]);
                self.b.switch_to_block(this);
                let want = Want::Mem(self.slot_of(&Ty::unit()));
                self.call(self.cx.fns[*t], &[], &Ty::unit(), want);
                self.b.ins().return_(&[zero]);
                self.b.switch_to_block(next);
            }
            self.finish(Some(zero));
            return Ok(());
        }
        let ty = self.cx.p.fns[main].body.ty.clone();
        self.returns(&Ty::Int(IntTy::I64));
        let want = match reg(&ty) {
            Some(r) => Want::Reg(r),
            None => Want::Mem(self.slot_of(&ty)),
        };
        let v = self.call(self.cx.fns[main], &[], &ty, want);
        let v = match v {
            Some(v) if self.b.func.dfg.value_type(v).bits() < 64 => {
                self.b.ins().uextend(types::I64, v)
            }
            Some(v) => v,
            None => self.int(0),
        };
        self.finish(Some(v));
        Ok(())
    }

    /// Gives names to the arguments of a function.
    pub fn enter(&mut self, params: &[Pat], values: &[Value]) {
        for (p, v) in params.iter().zip(values) {
            let at = match reg(&p.ty) {
                Some(r) => self.var(r, *v),
                None => {
                    let at = At::Mem(*v, 0);
                    self.register(at, &p.ty, End::Drop);
                    at
                }
            };
            match p.kind {
                PatKind::Bind(id, Bind::Copy | Bind::Move, None) if !self.pinned(id, &p.ty) => {
                    self.named(id, p.span);
                    self.spot(id, &p.ty, at);
                    self.slots.insert(id, at);
                }
                _ => self.bind(p, at.into(), true),
            }
        }
    }

    // Memory

    pub fn size(&self, ty: &Ty) -> u64 {
        self.cx.layouts.of(ty).size
    }

    pub fn drops(&self, ty: &Ty) -> bool {
        self.cx.layouts.of(ty).drops
    }

    pub fn int(&mut self, v: i64) -> Value {
        self.b.ins().iconst(types::I64, v)
    }

    pub fn none(&mut self, r: Type) -> Value {
        match r {
            types::F32 => self.b.ins().f32const(0.0),
            types::F64 => self.b.ins().f64const(0.0),
            _ => self.b.ins().iconst(r, 0),
        }
    }

    pub fn raw_slot(&mut self, size: u64, align: u64) -> At {
        self.bytes = self.bytes.saturating_add(size);
        if size > LARGEST {
            let data = StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3);
            let slot = self.b.create_sized_stack_slot(data);
            self.heap.push((slot, size.min(1 << 30), align));
            return At::Heap(slot, 0);
        }
        let size = size.max(1) as u32;
        let shift = align.max(1).trailing_zeros() as u8;
        let data = StackSlotData::new(StackSlotKind::ExplicitSlot, size, shift);
        At::Stack(self.b.create_sized_stack_slot(data), 0)
    }

    pub fn slot_of(&mut self, ty: &Ty) -> At {
        let l = self.cx.layouts.of(ty);
        self.raw_slot(l.size, l.align)
    }

    /// Memory whose value ends with the scope around it.
    pub fn temp(&mut self, ty: &Ty) -> At {
        let at = self.slot_of(ty);
        self.register(at, ty, End::Drop);
        at
    }

    pub fn var(&mut self, r: Type, v: Value) -> At {
        let var = self.b.declare_var(r);
        self.b.def_var(var, v);
        At::Var(var)
    }

    pub fn register(&mut self, at: At, ty: &Ty, end: End) {
        if end == End::Drop && !self.drops(ty) {
            return;
        }
        if matches!(at, At::Stack(..) | At::Heap(..)) {
            let size = if end == End::Measure { 8 } else { self.size(ty) };
            self.zeroed.push((at, size));
        }
        self.scopes.last_mut().unwrap().push((at, ty.clone(), end));
        self.all.push((at, ty.clone(), end));
    }

    fn finish_value(&mut self, at: At, ty: &Ty, end: End, again: bool) {
        if self.b.is_unreachable() {
            return;
        }
        let a = self.addr(at);
        match end {
            End::Measure => drop(self.rt("loop_start", &[a])),
            _ => {
                let d = self.desc(ty);
                self.rt(if end == End::Drop { "drop" } else { "release" }, &[d, a]);
                if again {
                    self.zero(at, self.size(ty));
                }
            }
        }
    }

    pub fn drop_value(&mut self, at: At, ty: &Ty) {
        if self.drops(ty) {
            self.finish_value(at, ty, End::Drop, false);
        }
    }

    pub fn push(&mut self) {
        self.scopes.push(Vec::new());
    }

    pub fn depth(&self) -> usize {
        self.scopes.len()
    }

    /// Ends the values of all scopes but the first ones, which stay open.
    pub fn leave(&mut self, keep: usize) {
        for i in (keep..self.scopes.len()).rev() {
            for (at, ty, end) in self.scopes[i].clone().into_iter().rev() {
                self.finish_value(at, &ty, end, true);
            }
        }
    }

    pub fn pop(&mut self) {
        self.leave(self.scopes.len() - 1);
        self.scopes.pop();
    }

    pub fn addr(&mut self, at: At) -> Value {
        match at {
            At::Stack(s, o) => self.b.ins().stack_addr(types::I64, s, o),
            At::Heap(s, o) => {
                let p = self.b.ins().stack_load(types::I64, s, 0);
                self.addr(At::Mem(p, o))
            }
            At::Mem(v, 0) => v,
            At::Mem(v, o) => self.b.ins().iadd_imm(v, o as i64),
            At::Var(v) => {
                let v = self.b.use_var(v);
                let r = self.b.func.dfg.value_type(v);
                let at = self.raw_slot(r.bytes() as u64, r.bytes() as u64);
                self.store(at, v);
                self.addr(at)
            }
        }
    }

    pub fn load(&mut self, at: At, r: Type) -> Value {
        match at {
            At::Stack(s, o) => self.b.ins().stack_load(r, s, o),
            At::Heap(s, o) => {
                let p = self.b.ins().stack_load(types::I64, s, 0);
                self.load(At::Mem(p, o), r)
            }
            At::Mem(v, o) => self.b.ins().load(r, self.trusted, v, o),
            At::Var(v) => self.b.use_var(v),
        }
    }

    pub fn store(&mut self, at: At, v: Value) {
        match at {
            At::Stack(s, o) => drop(self.b.ins().stack_store(v, s, o)),
            At::Heap(s, o) => {
                let p = self.b.ins().stack_load(types::I64, s, 0);
                self.store(At::Mem(p, o), v);
            }
            At::Mem(p, o) => drop(self.b.ins().store(self.trusted, v, p, o)),
            At::Var(var) => self.b.def_var(var, v),
        }
    }

    /// The pieces that `size` bytes are moved in.
    fn pieces(size: u64) -> impl Iterator<Item = (u64, Type)> {
        let mut at = 0;
        std::iter::from_fn(move || {
            let (n, r) = match size - at {
                0 => return None,
                1 => (1, types::I8),
                2..4 => (2, types::I16),
                4..8 => (4, types::I32),
                _ => (8, types::I64),
            };
            at += n;
            Some((at - n, r))
        })
    }

    pub fn copy(&mut self, from: At, to: At, size: u64) {
        if from == to {
            return;
        }
        if size <= 64 {
            // All of it is read first, because the two may overlap.
            let all: Vec<_> =
                Self::pieces(size).map(|(o, r)| (o, self.load(from.add(o), r))).collect();
            all.into_iter().for_each(|(o, v)| self.store(to.add(o), v));
            return;
        }
        let (to, from, n) = (self.addr(to), self.addr(from), self.int(size as i64));
        let config = self.cx.module.target_config();
        self.b.call_memmove(config, to, from, n);
    }

    pub fn zero(&mut self, at: At, size: u64) {
        if size <= 64 {
            for (o, r) in Self::pieces(size) {
                let v = self.b.ins().iconst(r, 0);
                self.store(at.add(o), v);
            }
            return;
        }
        let (to, n) = (self.addr(at), self.int(size as i64));
        let v = self.b.ins().iconst(types::I8, 0);
        let config = self.cx.module.target_config();
        self.b.call_memset(config, to, v, n);
    }

    /// Takes a value out of its place, and leaves nothing there.
    pub fn take(&mut self, from: At, to: At, ty: &Ty) {
        self.copy(from, to, self.size(ty));
        if self.drops(ty) {
            self.zero(from, self.size(ty));
        }
    }

    // Variables

    fn pinned(&self, id: LocalId, ty: &Ty) -> bool {
        // Only memory has a place that a debugger can look at.
        reg(ty).is_some()
            && (self.cx.debug.now.is_some() || self.cx.infos[&self.frame].pinned.contains(&id))
    }

    /// Where the variable lives. Its value ends with the scope that is open now.
    pub fn declare(&mut self, id: LocalId, ty: &Ty, tracked: bool) -> At {
        if let Some(at) = self.slots.get(&id) {
            let at = *at;
            if tracked && !self.all.iter().any(|a| a.0 == at) {
                self.register(at, ty, End::Drop);
            }
            return at;
        }
        let at = match reg(ty) {
            Some(r) if !self.pinned(id, ty) => At::Var(self.b.declare_var(r)),
            _ => self.slot_of(ty),
        };
        if tracked {
            self.register(at, ty, End::Drop);
        }
        self.slots.insert(id, at);
        self.spot(id, ty, at);
        at
    }

    // Debugging

    /// Says which function this is, if a debugger should know.
    fn debugged(&mut self, name: &str, std: bool, span: Span, ret: &Ty) {
        // Files of `std` are not on the disk.
        let real = |s: Span| !self.cx.map.file(s.file).name.starts_with('<');
        if self.cx.debug.on && !std && real(span) {
            self.cx.debug.now = Some((name.to_string(), span, ret.clone()));
        }
    }

    /// The code that follows belongs to this place. Gives the one before.
    pub fn from_source(&mut self, span: Span) -> SourceLoc {
        let old = self.b.srcloc();
        if self.cx.debug.now.is_some() && span != Span::default() {
            let n = self.cx.debug.number(span);
            self.b.set_srcloc(SourceLoc::new(n));
        }
        old
    }

    pub fn named(&mut self, id: LocalId, span: Span) {
        if self.cx.debug.now.is_some() && span != Span::default() {
            self.cx.debug.names.insert(id, span);
        }
    }

    fn spot(&mut self, id: LocalId, ty: &Ty, at: At) {
        if self.cx.debug.now.is_none() {
            return;
        }
        let spot = match at {
            At::Stack(s, o) => Spot::Slot(s, o),
            At::Heap(s, o) => Spot::Behind(s, o),
            At::Mem(v, o) => {
                let data = StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3);
                let slot = self.b.create_sized_stack_slot(data);
                self.b.ins().stack_store(v, slot, 0);
                Spot::Behind(slot, o)
            }
            At::Var(_) => return,
        };
        self.cx.debug.spots.push((id, ty.clone(), spot));
    }

    // Control flow

    pub fn jump(&mut self, to: Block, v: Option<Value>) {
        let args: Vec<BlockArg> = v.into_iter().map(BlockArg::Value).collect();
        self.b.ins().jump(to, &args);
    }

    /// A block where ways come together again, with the value that they give.
    pub fn merge(&mut self, want: Want) -> Block {
        let b = self.b.create_block();
        if let Want::Reg(r) = want {
            self.b.append_block_param(b, r);
        }
        b
    }

    pub fn at_merge(&mut self, b: Block) -> Option<Value> {
        self.b.switch_to_block(b);
        self.b.block_params(b).first().copied()
    }

    /// Goes on after code that never gets here.
    pub fn dead(&mut self, want: Want) -> Option<Value> {
        let b = self.b.create_block();
        self.b.switch_to_block(b);
        self.b.seal_block(b);
        match want {
            Want::Reg(r) => Some(self.none(r)),
            Want::Mem(_) => None,
        }
    }

    /// Runs `bad` if a condition holds. It must not come back.
    pub fn guard(&mut self, bad: Value, f: impl FnOnce(&mut Self)) {
        let (no, ok) = (self.b.create_block(), self.b.create_block());
        self.b.ins().brif(bad, no, &[], ok, &[]);
        self.b.set_cold_block(no);
        self.b.switch_to_block(no);
        f(self);
        self.unreachable();
        self.b.switch_to_block(ok);
    }

    pub fn unreachable(&mut self) {
        self.b.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
    }

    pub fn panic_if(&mut self, bad: Value, message: &str, span: Span) {
        self.guard(bad, |g| g.panic(message, span));
    }

    pub fn panic(&mut self, message: &str, span: Span) {
        let (p, n) = self.text(message);
        let loc = self.loc(span);
        self.rt("panic", &[p, n, loc]);
    }

    // Data

    pub fn data(&mut self, id: DataId) -> Value {
        let func = &mut self.b.func;
        let module = &mut self.cx.module;
        let gv = *self.datas.entry(id).or_insert_with(|| module.declare_data_in_func(id, func));
        self.b.ins().symbol_value(types::I64, gv)
    }

    pub fn text(&mut self, s: &str) -> (Value, Value) {
        let id = self.cx.text(s);
        (self.data(id), self.int(s.len() as i64))
    }

    pub fn name(&mut self, s: &str) -> Value {
        let id = self.cx.name(s);
        self.data(id)
    }

    pub fn loc(&mut self, span: Span) -> Value {
        let id = self.cx.loc(span);
        self.data(id)
    }

    pub fn desc(&mut self, ty: &Ty) -> Value {
        let id = self.cx.desc(ty);
        self.data(id)
    }

    /// Where the record of this task is.
    fn task(&mut self) -> Value {
        if !self.cx.has_tasks {
            return self.data(self.cx.globals.first);
        }
        if self.task.is_none() {
            let data = StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3);
            self.task = Some(self.b.create_sized_stack_slot(data));
        }
        self.b.ins().stack_load(types::I64, self.task.unwrap(), 0)
    }

    /// What the runtime knows about this task.
    pub fn known(&mut self, k: Known) -> Value {
        let p = self.task();
        self.b.ins().load(types::I64, self.trusted, p, k as i32 * 8)
    }

    pub fn set_known(&mut self, k: Known, v: Value) {
        let p = self.task();
        self.b.ins().store(self.trusted, v, p, k as i32 * 8);
    }

    pub fn global(&mut self, id: DataId) -> Value {
        let p = self.data(id);
        self.b.ins().load(types::I64, self.trusted, p, 0)
    }

    // Calls

    pub fn func(&mut self, id: FuncId) -> FuncRef {
        let func = &mut self.b.func;
        let module = &mut self.cx.module;
        *self.funcs.entry(id).or_insert_with(|| module.declare_func_in_func(id, func))
    }

    /// Calls the runtime. Gives 0 if there is no result.
    pub fn rt(&mut self, name: &str, args: &[Value]) -> Value {
        let f = self.func(self.cx.rt[name]);
        let i = self.b.ins().call(f, args);
        match self.b.inst_results(i) {
            [v, ..] => *v,
            [] => args.first().copied().unwrap_or(Value::from_u32(0)),
        }
    }

    /// Before a call: tells the function where it is called, and stops if the stack is full.
    pub fn site(&mut self, span: Span, deep: bool) {
        if self.cx.has_watched {
            let loc = self.loc(span);
            self.set_known(Known::Site, loc);
        }
        if deep {
            let sp = self.b.ins().get_stack_pointer(types::I64);
            let floor = self.known(Known::Floor);
            let full = self.b.ins().icmp(IntCC::UnsignedLessThan, sp, floor);
            self.panic_if(full, "the stack is full; this recursion is too deep", span);
        }
    }

    /// Before the runtime does something with such a value that may run functions of the program.
    pub fn glue_site(&mut self, ty: &Ty, span: Span) {
        if crate::data::has_glue(ty, &self.cx.glued) {
            self.site(span, true);
        }
    }

    /// Calls a function with arguments that are ready.
    pub fn call(&mut self, id: FuncId, args: &[Value], ret: &Ty, want: Want) -> Option<Value> {
        let f = self.func(id);
        self.call_with(args, ret, want, |g, args| g.b.ins().call(f, args))
    }

    pub fn call_address(
        &mut self,
        code: Value,
        sig: SigRef,
        args: &[Value],
        ret: &Ty,
        want: Want,
    ) -> Option<Value> {
        self.call_with(args, ret, want, |g, args| g.b.ins().call_indirect(sig, code, args))
    }

    fn call_with(
        &mut self,
        args: &[Value],
        ret: &Ty,
        want: Want,
        call: impl FnOnce(&mut Self, &[Value]) -> cranelift_codegen::ir::Inst,
    ) -> Option<Value> {
        let mut all = Vec::new();
        if reg(ret).is_none() && !is_nothing(ret) {
            let at = match want {
                Want::Mem(at) => at,
                Want::Reg(_) => self.slot_of(ret),
            };
            all.push(self.addr(at));
        }
        all.extend_from_slice(args);
        let i = call(self, &all);
        let v = self.b.inst_results(i).first().copied();
        if *ret == Ty::Never {
            self.unreachable();
            return self.dead(want);
        }
        match (v, want) {
            (Some(v), Want::Mem(at)) => {
                self.store(at, v);
                None
            }
            (v, _) => v,
        }
    }
}
