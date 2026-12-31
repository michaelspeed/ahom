//! The parts of an object file: functions, texts, places in the source, and descriptions of types.

use crate::debug::{self, Debug};
use crate::frame::Gen;
use crate::layout::{Layouts, captured, is_nothing, is_unsized, reg};
use crate::scan::{FrameId, Info, Scan, circles};
use ahom_check::tir::{Adt, Expr, Program, Shape};
use ahom_check::ty::{Cap, FN, FN_MUT, FN_ONCE, IntTy, Ty};
use ahom_syntax::{SourceMap, Span};
use cranelift_codegen::ir::{AbiParam, Signature, types};
use cranelift_codegen::isa::OwnedTargetIsa;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};
use cranelift_object::{ObjectModule, ObjectProduct};
use std::collections::{HashMap, HashSet};

/// The functions of the runtime, with their parameters and result: `p` for an address or a size,
/// `i` for 32 bits, `b` for 8 bits and `d` for a float.
const RUNTIME: &[(&str, &str, &str)] = &[
    ("panic", "ppp", ""),
    ("picked", "", "p"),
    ("task", "", "p"),
    ("layer_enter", "p", ""),
    ("layer_leave", "p", ""),
    ("static_enter", "", ""),
    ("static_leave", "", ""),
    ("static_start", "", "p"),
    ("static_end", "p", ""),
    ("fail", "ppppp", ""),
    ("bounds", "ppp", ""),
    ("alloc", "pp", "p"),
    ("free", "ppp", ""),
    ("drop", "pp", ""),
    ("release", "pp", ""),
    ("clone", "ppp", ""),
    ("dup", "ppp", ""),
    ("snapshot", "ppp", ""),
    ("text", "ppbp", ""),
    ("push_str", "ppp", ""),
    ("push", "pi", ""),
    ("print", "ppbp", ""),
    ("float", "ppp", "b"),
    ("utf8", "ppp", "b"),
    ("hash", "ppp", "p"),
    ("seed", "", "p"),
    ("order", "ppppb", "i"),
    ("has", "ppppp", "b"),
    ("sort", "ppp", ""),
    ("int", "ippppp", "b"),
    ("pow", "ppip", "b"),
    ("to_float", "ppi", "d"),
    ("from_float", "dpp", "b"),
    ("rem", "dd", "d"),
    ("round", "d", "d"),
    ("least", "ddb", "d"),
    ("misfit", "ppppp", ""),
    ("is", "ii", "b"),
    ("vec_push", "ppp", ""),
    ("vec_pop", "ppp", "b"),
    ("vec_insert", "ppppp", ""),
    ("vec_remove", "ppppp", ""),
    ("vec_truncate", "ppp", ""),
    ("vec_reserve", "ppp", ""),
    ("vec_from", "pppbp", ""),
    ("swap", "pppppp", ""),
    ("reverse", "ppp", ""),
    ("pieces", "ppip", ""),
    ("match", "ppppi", "b"),
    ("find", "pppp", "p"),
    ("trim", "ppp", ""),
    ("part", "pppbppp", ""),
    ("next", "ppp", "b"),
    ("left", "p", "p"),
    ("range_next", "pppp", "b"),
    ("range_back", "pppp", "b"),
    ("range_end", "pp", ""),
    ("witness_reset", "", ""),
    ("witnesses", "", "p"),
    ("witness_cut", "p", ""),
    ("witness", "pp", ""),
    ("show", "pppp", ""),
    ("shown", "p", ""),
    ("before", "pp", "p"),
    ("open", "pppp", ""),
    ("changed", "pp", "b"),
    ("call_measure", "ppppppp", ""),
    ("call_measured", "", ""),
    ("loop_measure", "ppppp", ""),
    ("loop_start", "p", ""),
    ("keeps", "ppppp", ""),
];

pub struct Globals {
    /// What the runtime knows about the first task.
    pub first: DataId,
}

/// A piece of data that is put together from bytes and addresses.
#[derive(Default)]
struct Blob {
    bytes: Vec<u8>,
    data: Vec<(u32, DataId)>,
    funcs: Vec<(u32, FuncId)>,
}

impl Blob {
    fn word(&mut self, v: u64) {
        self.bytes.extend_from_slice(&v.to_le_bytes());
    }

    fn data(&mut self, id: Option<DataId>) {
        self.data.extend(id.map(|id| (self.bytes.len() as u32, id)));
        self.word(0);
    }

    fn func(&mut self, id: Option<FuncId>) {
        self.funcs.extend(id.map(|id| (self.bytes.len() as u32, id)));
        self.word(0);
    }
}

pub struct Cx<'p> {
    pub p: &'p Program,
    pub map: &'p SourceMap,
    pub module: ObjectModule,
    isa: OwnedTargetIsa,
    pub layouts: Layouts<'p>,
    pub infos: HashMap<FrameId, Info>,
    jumps: HashSet<*const Expr>,
    /// The group of functions that call each other, for each function.
    pub groups: Vec<usize>,
    pub circular: Vec<bool>,
    /// The code of each function, and what others call, which checks contracts first.
    pub plain: Vec<FuncId>,
    pub fns: Vec<FuncId>,
    pub consts: Vec<FuncId>,
    pub closures: Vec<FuncId>,
    pub invariants: Vec<Option<FuncId>>,
    pub rt: HashMap<&'static str, FuncId>,
    pub globals: Globals,
    /// Whether there are structs with invariants, functions with contracts, and functions that the
    /// runtime calls.
    pub has_invariants: bool,
    pub has_watched: bool,
    /// Whether the runtime may call functions of the program for values of each struct and enum.
    pub glued: Vec<bool>,
    /// Whether anything runs at the same time as something else.
    pub has_tasks: bool,
    texts: HashMap<Vec<u8>, DataId>,
    names: HashMap<String, DataId>,
    foreign: HashMap<String, DataId>,
    /// Functions that C can call, by their names there.
    pub exports: HashMap<String, FuncId>,
    locs: HashMap<Span, DataId>,
    descs: HashMap<Ty, DataId>,
    new_descs: Vec<(Ty, DataId)>,
    tables: HashMap<(usize, Ty), DataId>,
    thunks: HashMap<Ty, FuncId>,
    new_thunks: Vec<(Ty, FuncId, Vec<Ty>, Ty)>,
    getters: HashMap<usize, FuncId>,
    new_getters: Vec<(usize, FuncId)>,
    bares: HashMap<usize, FuncId>,
    new_bares: Vec<(usize, FuncId)>,
    pub debug: Debug,
}

pub fn fail(e: impl std::fmt::Display) -> String {
    format!("this program cannot be turned into native code: {e}")
}

/// What a call of a `dyn Fn(..)` takes and gives.
pub fn dyn_call(ty: &Ty) -> Option<(Vec<Ty>, Ty)> {
    let Ty::Dyn(tr, assoc) = ty else { return None };
    if ![FN, FN_MUT, FN_ONCE].contains(&tr.id) {
        return None;
    }
    let Some(Ty::Tuple(params)) = tr.args.first() else { return None };
    let ret = assoc.iter().find(|a| a.0 == "Output").map_or(Ty::unit(), |a| a.1.clone());
    Some((params.clone(), ret))
}

impl<'p> Cx<'p> {
    pub fn new(
        p: &'p Program,
        map: &'p SourceMap,
        mut module: ObjectModule,
        isa: OwnedTargetIsa,
        s: Scan,
    ) -> Cx<'p> {
        let mut global =
            |name| module.declare_data(name, Linkage::Import, true, false).expect("declared once");
        let globals = Globals { first: global("ahom_first") };
        let groups = circles(&s.calls);
        let mut sizes = HashMap::new();
        groups.iter().for_each(|g| *sizes.entry(*g).or_insert(0) += 1);
        let circular =
            s.calls.iter().enumerate().map(|(i, c)| c.contains(&i) || sizes[&groups[i]] > 1);
        Cx {
            p,
            map,
            module,
            isa,
            debug: Debug::default(),
            circular: circular.collect(),
            groups,
            layouts: Layouts::new(p, s.captures),
            infos: s.infos,
            jumps: s.jumps,
            plain: Vec::new(),
            fns: Vec::new(),
            consts: Vec::new(),
            closures: Vec::new(),
            invariants: Vec::new(),
            rt: HashMap::new(),
            globals,
            has_invariants: p.adts.iter().any(|a| a.invariant.is_some()),
            has_watched: p.fns.iter().any(|f| !f.contracts.is_empty() || f.own.is_some()),
            glued: glued(p),
            has_tasks: p.fns.iter().any(|f| f.foreign.as_deref() == Some("ahom_sync_spawn")),
            texts: HashMap::new(),
            names: HashMap::new(),
            foreign: HashMap::new(),
            exports: HashMap::new(),
            locs: HashMap::new(),
            descs: HashMap::new(),
            new_descs: Vec::new(),
            tables: HashMap::new(),
            thunks: HashMap::new(),
            new_thunks: Vec::new(),
            getters: HashMap::new(),
            new_getters: Vec::new(),
            bares: HashMap::new(),
            new_bares: Vec::new(),
        }
    }

    pub fn jumps(&self, e: &Expr) -> bool {
        self.jumps.contains(&(e as *const Expr))
    }

    /// Values in registers are passed as they are. For others, the address is passed, and the
    /// function that is called takes the value from there. The result is written to an address
    /// that comes first.
    pub fn sig(&self, env: bool, params: &[Ty], ret: &Ty) -> Signature {
        let mut s = self.module.make_signature();
        if let Some(r) = reg(ret) {
            s.returns.push(abi(r));
        } else if !is_nothing(ret) {
            s.params.push(AbiParam::new(types::I64));
        }
        if env {
            s.params.push(AbiParam::new(types::I64));
        }
        s.params.extend(params.iter().map(|t| abi(reg(t).unwrap_or(types::I64))));
        s
    }

    fn declare(&mut self, name: &str, sig: &Signature) -> Result<FuncId, String> {
        self.module.declare_function(name, Linkage::Local, sig).map_err(fail)
    }

    fn export_sig(&self, i: usize) -> Signature {
        let f = &self.p.fns[i];
        let mut sig = self.module.make_signature();
        sig.params.extend(param_types(f).iter().map(Self::c_abi));
        if !is_nothing(&f.body.ty) {
            sig.returns.push(Self::c_abi(&f.body.ty));
        }
        sig
    }

    /// Makes everything.
    pub fn program(&mut self, start: &str, tests: &[usize]) -> Result<(), String> {
        let p = self.p;
        let ty = |c| match c {
            'p' => types::I64,
            'i' => types::I32,
            'b' => types::I8,
            _ => types::F64,
        };
        for (name, params, ret) in RUNTIME {
            let mut s = self.module.make_signature();
            s.params.extend(params.chars().map(|c| abi(ty(c))));
            s.returns.extend(ret.chars().map(|c| abi(ty(c))));
            let full = format!("ahom_{name}");
            let id = self.module.declare_function(&full, Linkage::Import, &s).map_err(fail)?;
            self.rt.insert(name, id);
        }
        for (i, f) in p.fns.iter().enumerate() {
            let sig = self.sig(false, &param_types(f), &f.body.ty);
            let id = self.declare(&format!("{}.{i}", f.name), &sig)?;
            self.plain.push(id);
            let watched = !f.contracts.is_empty() || f.own.is_some();
            let outer =
                if watched { self.declare(&format!("{}.{i}.checked", f.name), &sig)? } else { id };
            self.fns.push(outer);
        }
        for (i, f) in p.fns.iter().enumerate() {
            let Some(name) = &f.export else { continue };
            let id = self
                .module
                .declare_function(name, Linkage::Export, &self.export_sig(i))
                .map_err(|_| format!("`{name}` is a name that only the compiler can use"))?;
            self.exports.insert(name.clone(), id);
        }
        for (i, c) in p.consts.iter().enumerate() {
            let sig = self.sig(false, &[], &c.ty);
            let id = self.declare(&format!("const.{i}"), &sig)?;
            self.consts.push(id);
        }
        for (i, c) in p.closures.iter().enumerate() {
            let params: Vec<Ty> = c.params.iter().map(|p| p.ty.clone()).collect();
            let sig = self.sig(true, &params, &c.ret);
            let id = self.declare(&format!("closure..{i}"), &sig)?;
            self.closures.push(id);
        }
        for (i, a) in p.adts.iter().enumerate() {
            let mut sig = self.module.make_signature();
            sig.params.extend([AbiParam::new(types::I64); 3]);
            let id = match &a.invariant {
                Some(_) => Some(self.declare(&format!("{}.{i}.invariant", a.name), &sig)?),
                None => None,
            };
            self.invariants.push(id);
        }

        for (i, f) in p.fns.iter().enumerate() {
            let sig = self.sig(false, &param_types(f), &f.body.ty);
            self.define(self.plain[i], sig.clone(), &mut |g| g.function(i))?;
            if self.fns[i] != self.plain[i] {
                self.define(self.fns[i], sig, &mut |g| g.watched(i))?;
            }
        }
        for (i, c) in p.consts.iter().enumerate() {
            let sig = self.sig(false, &[], &c.ty);
            self.define(self.consts[i], sig, &mut |g| g.constant(i))?;
        }
        for (i, c) in p.closures.iter().enumerate() {
            let params: Vec<Ty> = c.params.iter().map(|p| p.ty.clone()).collect();
            let sig = self.sig(true, &params, &c.ret);
            self.define(self.closures[i], sig, &mut |g| g.closure(i))?;
        }
        for (i, f) in p.fns.iter().enumerate() {
            let Some(id) = f.export.as_ref().and_then(|n| self.exports.get(n)).copied() else {
                continue;
            };
            let sig = self.export_sig(i);
            self.define(id, sig, &mut |g| g.export(i))?;
        }
        for i in 0..p.adts.len() {
            if let Some(id) = self.invariants[i] {
                let mut sig = self.module.make_signature();
                sig.params.extend([AbiParam::new(types::I64); 3]);
                self.define(id, sig, &mut |g| g.invariant(i))?;
            }
        }
        let mut sig = self.module.make_signature();
        sig.returns.push(AbiParam::new(types::I64));
        let start = self.module.declare_function(start, Linkage::Export, &sig).map_err(fail)?;
        self.define(start, sig, &mut |g| g.start(tests))?;

        // Each of these may need more of the others.
        loop {
            if let Some((ty, id, params, ret)) = self.new_thunks.pop() {
                let sig = self.sig(true, &params, &ret);
                self.define(id, sig, &mut |g| g.thunk(&ty, &params, &ret))?;
            } else if let Some((i, id)) = self.new_bares.pop() {
                let sig = self.bare_sig(i);
                self.define(id, sig, &mut |g| g.bare(i))?;
            } else if let Some((i, id)) = self.new_getters.pop() {
                let sig = self.getter_sig();
                self.define(id, sig, &mut |g| g.getter(i))?;
            } else if let Some((ty, id)) = self.new_descs.pop() {
                self.describe(&ty, id)?;
            } else {
                return Ok(());
            }
        }
    }

    fn define(
        &mut self,
        id: FuncId,
        sig: Signature,
        body: &mut dyn FnMut(&mut Gen<'_, '_, 'p>) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut ctx = self.module.make_context();
        ctx.func.signature = sig;
        let mut fctx = FunctionBuilderContext::new();
        self.debug.start();
        let mut g = Gen::new(self, &mut ctx.func, &mut fctx);
        body(&mut g)?;
        g.end()?;
        if std::env::var_os("AHOM_SHOW_CODE").is_some() {
            eprintln!("{}", ctx.func.display());
        }
        self.module.define_function(id, &mut ctx).map_err(|e| {
            if cfg!(debug_assertions) {
                eprintln!("{}\n{e:#?}", ctx.func.display());
            }
            fail(format!("{e:?}"))
        })?;
        if let Some(code) = ctx.compiled_code() {
            self.debug.done(id, code, self.module.isa(), self.map);
        }
        Ok(())
    }

    /// Gives the object file.
    pub fn finish(mut self) -> Result<ObjectProduct, String> {
        if !self.debug.on {
            return Ok(self.module.finish());
        }
        let isa = self.isa.clone();
        let mut made = self.module.finish();
        let (p, map) = (self.p, self.map);
        debug::write(&mut self.debug, p, &self.layouts, map, &*isa, &mut made)?;
        Ok(made)
    }

    fn put(&mut self, id: DataId, b: Blob) -> Result<(), String> {
        let mut d = DataDescription::new();
        d.set_align(8);
        for (at, id) in b.data {
            let v = self.module.declare_data_in_data(id, &mut d);
            d.write_data_addr(at, v, 0);
        }
        for (at, id) in b.funcs {
            let v = self.module.declare_func_in_data(id, &mut d);
            d.write_function_addr(at, v);
        }
        d.define(b.bytes.into());
        self.module.define_data(id, &d).map_err(fail)
    }

    fn fresh(&mut self) -> DataId {
        self.module.declare_anonymous_data(false, false).expect("has no name to clash")
    }

    fn getter_sig(&self) -> Signature {
        let mut sig = self.module.make_signature();
        sig.returns.push(AbiParam::new(types::I64));
        sig
    }

    /// A function that gives the address of a `static`, and computes its value the first time.
    pub fn getter(&mut self, i: usize) -> Result<FuncId, String> {
        if let Some(id) = self.getters.get(&i) {
            return Ok(*id);
        }
        let id = self.declare(&format!("static.{i}"), &self.getter_sig())?;
        self.getters.insert(i, id);
        self.new_getters.push((i, id));
        Ok(id)
    }

    /// Memory that is all zeros at the start.
    pub fn room(&mut self, size: u64, align: u64) -> Result<DataId, String> {
        let id = self.module.declare_anonymous_data(true, false).map_err(fail)?;
        let mut d = DataDescription::new();
        d.set_align(align.max(1));
        d.define_zeroinit(size.max(1) as usize);
        self.module.define_data(id, &d).map_err(fail)?;
        Ok(id)
    }

    /// The address of a function of C. It has no type here, so one name can be declared with
    /// different ones.
    pub fn foreign(&mut self, symbol: &str) -> Result<DataId, String> {
        if let Some(id) = self.foreign.get(symbol) {
            return Ok(*id);
        }
        let id = self
            .module
            .declare_data(symbol, Linkage::Import, false, false)
            .map_err(|_| format!("`{symbol}` is a name that only the compiler can use"))?;
        self.foreign.insert(symbol.to_string(), id);
        Ok(id)
    }

    /// How C passes such a value. Small ones fill their registers.
    pub fn c_abi(ty: &Ty) -> AbiParam {
        let r = reg(ty).unwrap_or(types::I64);
        match ty {
            Ty::Int(t) if t.bits() < 64 && t.signed() => AbiParam::new(r).sext(),
            Ty::Int(t) if t.bits() < 64 => AbiParam::new(r).uext(),
            Ty::Bool => AbiParam::new(r).uext(),
            _ => AbiParam::new(r),
        }
    }

    pub fn text(&mut self, s: &str) -> DataId {
        if let Some(id) = self.texts.get(s.as_bytes()) {
            return *id;
        }
        let id = self.fresh();
        // Data without bytes has no address.
        let bytes = if s.is_empty() { vec![0] } else { s.as_bytes().to_vec() };
        self.put(id, Blob { bytes, ..Blob::default() }).expect("defined once");
        self.texts.insert(s.as_bytes().to_vec(), id);
        id
    }

    /// The address and the length of a text, as the runtime likes them.
    pub fn name(&mut self, s: &str) -> DataId {
        if let Some(id) = self.names.get(s) {
            return *id;
        }
        let mut b = Blob::default();
        self.name_in(&mut b, s);
        let id = self.fresh();
        self.put(id, b).expect("defined once");
        self.names.insert(s.to_string(), id);
        id
    }

    fn name_in(&mut self, b: &mut Blob, s: &str) {
        let text = self.text(s);
        b.data(Some(text));
        b.word(s.len() as u64);
    }

    pub fn loc(&mut self, span: Span) -> DataId {
        if let Some(id) = self.locs.get(&span) {
            return *id;
        }
        let at = self.map.position(span.file, span.lo);
        let (file, line, column) = (at.file.to_string(), at.line, at.column);
        let mut b = Blob::default();
        self.name_in(&mut b, &file);
        b.word(line as u64);
        b.word(column as u64);
        let id = self.fresh();
        self.put(id, b).expect("defined once");
        self.locs.insert(span, id);
        id
    }

    pub fn desc(&mut self, ty: &Ty) -> DataId {
        // Both kinds of references look the same.
        let ty = &match ty {
            Ty::Ref(true, to) => Ty::Ref(false, to.clone()),
            // Pointers are numbers here.
            Ty::Ptr(..) => Ty::Int(IntTy::Usize),
            _ => ty.clone(),
        };
        if let Some(id) = self.descs.get(ty) {
            return *id;
        }
        let id = self.fresh();
        self.descs.insert(ty.clone(), id);
        self.new_descs.push((ty.clone(), id));
        id
    }

    fn describe(&mut self, ty: &Ty, id: DataId) -> Result<(), String> {
        let p = self.p;
        let l = self.layouts.of(ty);
        let (mut of, mut n) = (None, 0);
        type Fields = Vec<(String, Ty)>;
        let mut variants: Vec<(String, Shape, Fields)> = Vec::new();
        let mut adt = None;
        let kind = match ty {
            Ty::Int(t) => {
                n = t.bits() as u64;
                variants.push((t.name().to_string(), Shape::Unit, Vec::new()));
                if t.signed() { 0 } else { 1 }
            }
            Ty::Float(b) => {
                n = *b as u64;
                2
            }
            Ty::Bool => 3,
            Ty::Char => 4,
            Ty::Str => 5,
            Ty::String => 6,
            Ty::Adt(id, _) => {
                let a = &p.adts[*id];
                adt = Some(*id);
                n = a.is_enum as u64;
                let all = a.variants.iter();
                variants.extend(all.map(|v| (v.name.clone(), v.shape, v.fields.clone())));
                7
            }
            Ty::Tuple(tys) => {
                let fields = tys.iter().enumerate().map(|(i, t)| (i.to_string(), t.clone()));
                variants.push((String::new(), Shape::Tuple, fields.collect()));
                8
            }
            Ty::Array(t, len) => {
                (of, n) = (Some(t), len.len().unwrap());
                9
            }
            Ty::Slice(t) => {
                of = Some(t);
                10
            }
            Ty::Vec(t) => {
                of = Some(t);
                11
            }
            Ty::Box(t) => {
                of = Some(t);
                12
            }
            Ty::Range(t) => {
                of = Some(t);
                13
            }
            Ty::Iter(t) => {
                of = Some(t);
                14
            }
            Ty::Ref(_, t) => {
                of = Some(t);
                15
            }
            Ty::Fn(..) => 16,
            Ty::Closure(c, _) => {
                let all = self.layouts.captures.get(c).map_or(&[][..], |c| c);
                let fields = all.iter().map(|c| (String::new(), captured(c)));
                variants.push((String::new(), Shape::Tuple, fields.collect()));
                17
            }
            Ty::Dyn(..) => 18,
            _ => 19,
        };
        let mut list = Blob::default();
        for (i, (name, shape, fields)) in variants.iter().enumerate() {
            let mut parts = Blob::default();
            for (j, (name, t)) in fields.iter().enumerate() {
                self.name_in(&mut parts, name);
                let d = self.desc(t);
                parts.data(Some(d));
                parts.word(l.fields[i][j]);
            }
            self.name_in(&mut list, name);
            list.word(*shape as u64);
            if fields.is_empty() {
                list.word(0);
            } else {
                let id = self.fresh();
                self.put(id, parts)?;
                list.data(Some(id));
            }
            list.word(fields.len() as u64);
        }
        let variants_id = if variants.is_empty() {
            None
        } else {
            let id = self.fresh();
            self.put(id, list)?;
            Some(id)
        };
        let mut b = Blob::default();
        [kind, l.size, l.align, l.drops as u64].into_iter().for_each(|v| b.word(v));
        let of = of.map(|t| self.desc(t));
        b.data(of);
        b.word(n);
        b.data(variants_id);
        b.word(variants.len() as u64);
        for (_, cap) in Cap::ALL {
            let f = adt.and_then(|a| p.adts[a].glue[cap as usize]);
            b.func(f.map(|f| self.fns[f]));
        }
        b.func(adt.and_then(|a| self.invariants[a]));
        b.func(adt.and_then(|a| p.adts[a].destructor).map(|f| self.fns[f]));
        b.word(l.alive.unwrap_or(0));
        self.put(id, b)
    }

    /// What a `&dyn Trait` carries: the type behind it, how to call it, and the functions.
    pub fn table(&mut self, at: usize, from: &Ty, to: &Ty) -> Result<DataId, String> {
        let key = (at, from.clone());
        if let Some(id) = self.tables.get(&key) {
            return Ok(*id);
        }
        if is_unsized(from) {
            return Err(fail("a `dyn` made from a type without a known size"));
        }
        let mut b = Blob::default();
        let desc = self.desc(from);
        b.data(Some(desc));
        let call = match dyn_call(to) {
            Some((params, ret)) => Some(self.thunk(from, params, ret)?),
            None => None,
        };
        b.func(call);
        for f in &self.p.tables[at] {
            b.func(Some(self.fns[*f]));
        }
        let id = self.fresh();
        self.put(id, b)?;
        self.tables.insert(key, id);
        Ok(id)
    }

    fn bare_sig(&self, i: usize) -> Signature {
        let c = &self.p.closures[i];
        let params: Vec<Ty> = c.params.iter().map(|p| p.ty.clone()).collect();
        self.sig(false, &params, &c.ret)
    }

    /// The code of a closure that captures nothing, as a plain function.
    pub fn bare(&mut self, i: usize) -> Result<FuncId, String> {
        if let Some(id) = self.bares.get(&i) {
            return Ok(*id);
        }
        let id = self.declare(&format!("closure..{i}.plain"), &self.bare_sig(i))?;
        self.bares.insert(i, id);
        self.new_bares.push((i, id));
        Ok(id)
    }

    /// A function that calls the value at the address that it gets first.
    fn thunk(&mut self, ty: &Ty, params: Vec<Ty>, ret: Ty) -> Result<FuncId, String> {
        if let Ty::Closure(id, _) = ty {
            return Ok(self.closures[*id]);
        }
        if let Some(id) = self.thunks.get(ty) {
            return Ok(*id);
        }
        let sig = self.sig(true, &params, &ret);
        let id = self.declare(&format!("call.{}", self.thunks.len()), &sig)?;
        self.thunks.insert(ty.clone(), id);
        self.new_thunks.push((ty.clone(), id, params, ret));
        Ok(id)
    }
}

pub fn param_types(f: &ahom_check::tir::Fn) -> Vec<Ty> {
    f.params.iter().map(|p| p.ty.clone()).collect()
}

fn abi(t: cranelift_codegen::ir::Type) -> AbiParam {
    // Small values fill their registers, as functions of C expect.
    if t == types::I8 || t == types::I16 { AbiParam::new(t).uext() } else { AbiParam::new(t) }
}

/// Finds the structs and enums with functions that the runtime calls, or with such a part.
fn glued(p: &Program) -> Vec<bool> {
    let own = |a: &Adt| a.destructor.is_some() || a.glue.iter().any(Option::is_some);
    let mut out: Vec<bool> = p.adts.iter().map(own).collect();
    let mut more = true;
    while more {
        more = false;
        for (i, a) in p.adts.iter().enumerate() {
            let mut fields = a.variants.iter().flat_map(|v| v.fields.iter());
            if !out[i] && fields.any(|f| has_glue(&f.1, &out)) {
                out[i] = true;
                more = true;
            }
        }
    }
    out
}

/// Whether the runtime may call functions of the program for a value of this type.
pub fn has_glue(ty: &Ty, glued: &[bool]) -> bool {
    ty.any(|t| match t {
        Ty::Adt(id, _) => glued[*id],
        Ty::Dyn(..) | Ty::Closure(..) => true,
        _ => false,
    })
}
