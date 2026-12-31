//! What a debugger wants to know, in the format DWARF: which code belongs to which line, where
//! variables are, and how their types are laid out. Only functions of the program have it, so a
//! debugger steps over those of `std`.

use crate::layout::{Layouts, captured, is_unsized};
use ahom_check::tir::{LocalId, Program};
use ahom_check::ty::Ty;
use ahom_syntax::{FileId, SourceMap, Span};
use cranelift_codegen::ir::{Endianness, StackSlot};
use cranelift_codegen::isa::TargetIsa;
use cranelift_codegen::{CompiledCode, isa::unwind::UnwindInfo};
use cranelift_module::FuncId;
use cranelift_object::ObjectProduct;
use cranelift_object::object::write::{Relocation as Reloc, StandardSegment, SymbolId};
use cranelift_object::object::{
    BinaryFormat, RelocationEncoding, RelocationFlags, RelocationKind, SectionKind,
};
use gimli::write::{
    Address, AttributeValue as Attr, DwarfUnit, EndianVec, Expression, FrameTable, LineProgram,
    LineString, RelocateWriter, Relocation, RelocationTarget, Sections, UnitEntryId,
};
use gimli::{Encoding, Format, LineEncoding, LittleEndian, Register, SectionId, constants as dw};
use std::collections::{BTreeMap, HashMap};

/// Where a variable is, seen from the frame of its function.
#[derive(Clone, Copy)]
pub enum Spot {
    Slot(StackSlot, i32),
    /// The slot holds the address that this many bytes are added to.
    Behind(StackSlot, i32),
}

struct Var {
    name: String,
    span: Span,
    ty: Ty,
    /// From the frame pointer, and then from the address there.
    at: i64,
    then: Option<i64>,
}

struct Func {
    id: FuncId,
    name: String,
    span: Span,
    ret: Ty,
    size: u32,
    /// Where code starts, and the place in the source that it belongs to.
    lines: Vec<(u32, Span)>,
    vars: Vec<Var>,
    frame: Option<UnwindInfo>,
}

#[derive(Default)]
pub struct Debug {
    pub on: bool,
    /// The function that is being written, if it is one that people debug.
    pub now: Option<(String, Span, Ty)>,
    spans: Vec<Span>,
    numbers: HashMap<Span, u32>,
    pub names: HashMap<LocalId, Span>,
    pub spots: Vec<(LocalId, Ty, Spot)>,
    funcs: Vec<Func>,
}

impl Debug {
    pub fn start(&mut self) {
        self.now = None;
        self.names.clear();
        self.spots.clear();
    }

    /// The number that stands for a place in the source.
    pub fn number(&mut self, span: Span) -> u32 {
        let next = self.spans.len() as u32;
        let n = *self.numbers.entry(span).or_insert(next);
        if n == next {
            self.spans.push(span);
        }
        n
    }

    /// Keeps what is known about a function once its code is there.
    pub fn done(&mut self, id: FuncId, code: &CompiledCode, isa: &dyn TargetIsa, map: &SourceMap) {
        let Some((name, span, ret)) = self.now.take() else { return };
        let mut lines: Vec<(u32, Span)> = Vec::new();
        for l in code.buffer.get_srclocs_sorted() {
            let to = if l.loc.is_default() { span } else { self.spans[l.loc.bits() as usize] };
            if lines.last().is_none_or(|last| last.1 != to) {
                lines.push((l.start, to));
            }
        }
        let mut vars = Vec::new();
        if let Some(frame) = code.buffer.frame_layout() {
            for (local, ty, spot) in &self.spots {
                let Some(&span) = self.names.get(local) else { continue };
                let text = &map.file(span.file).text[span.lo as usize..span.hi as usize];
                let name = text.trim_start_matches("ref ").trim_start_matches("mut ");
                let end = name.find(|c: char| !c.is_alphanumeric() && c != '_');
                let name = &name[..end.unwrap_or(name.len())];
                if name.is_empty() {
                    continue;
                }
                let (slot, add, then) = match spot {
                    Spot::Slot(s, o) => (s, *o as i64, None),
                    Spot::Behind(s, o) => (s, 0, Some(*o as i64)),
                };
                let at = frame.stackslots[*slot].offset as i64 - frame.frame_to_fp_offset as i64;
                vars.push(Var { name: name.into(), span, ty: ty.clone(), at: at + add, then });
            }
        }
        let frame = code.create_unwind_info(isa).ok().flatten();
        let size = code.buffer.data().len() as u32;
        self.funcs.push(Func { id, name, span, ret, size, lines, vars, frame });
    }
}

struct Out {
    bytes: EndianVec<LittleEndian>,
    relocs: Vec<Relocation>,
}

impl RelocateWriter for Out {
    type Writer = EndianVec<LittleEndian>;

    fn writer(&self) -> &Self::Writer {
        &self.bytes
    }

    fn writer_mut(&mut self) -> &mut Self::Writer {
        &mut self.bytes
    }

    fn relocate(&mut self, r: Relocation) {
        self.relocs.push(r);
    }
}

impl Clone for Out {
    fn clone(&self) -> Out {
        Out { bytes: EndianVec::new(LittleEndian), relocs: Vec::new() }
    }
}

struct Types<'c, 'p> {
    p: &'p Program,
    layouts: &'c Layouts<'p>,
    known: HashMap<Ty, UnitEntryId>,
}

impl Types<'_, '_> {
    fn base(&self, d: &mut DwarfUnit, name: &str, how: dw::DwAte, size: u64) -> UnitEntryId {
        let root = d.unit.root();
        let id = d.unit.add(root, dw::DW_TAG_base_type);
        let name = d.strings.add(name);
        let e = d.unit.get_mut(id);
        e.set(dw::DW_AT_name, Attr::StringRef(name));
        e.set(dw::DW_AT_encoding, Attr::Encoding(how));
        e.set(dw::DW_AT_byte_size, Attr::Udata(size));
        id
    }

    fn pointer(&mut self, d: &mut DwarfUnit, name: &str, to: &Ty) -> UnitEntryId {
        let root = d.unit.root();
        let id = d.unit.add(root, dw::DW_TAG_pointer_type);
        // It is known before what it leads to, which may hold such pointers.
        self.known.insert(Ty::Ptr(false, Box::new(to.clone())), id);
        let to = self.of(d, to);
        let name = d.strings.add(name);
        let e = d.unit.get_mut(id);
        e.set(dw::DW_AT_name, Attr::StringRef(name));
        e.set(dw::DW_AT_byte_size, Attr::Udata(8));
        e.set(dw::DW_AT_type, Attr::UnitRef(to));
        id
    }

    fn block(&self, d: &mut DwarfUnit, name: &str, size: u64) -> UnitEntryId {
        let root = d.unit.root();
        let id = d.unit.add(root, dw::DW_TAG_structure_type);
        let name = d.strings.add(name);
        let e = d.unit.get_mut(id);
        e.set(dw::DW_AT_name, Attr::StringRef(name));
        e.set(dw::DW_AT_byte_size, Attr::Udata(size));
        id
    }

    fn member(&self, d: &mut DwarfUnit, of: UnitEntryId, name: &str, ty: UnitEntryId, at: u64) {
        let id = d.unit.add(of, dw::DW_TAG_member);
        let name = d.strings.add(name);
        let e = d.unit.get_mut(id);
        e.set(dw::DW_AT_name, Attr::StringRef(name));
        e.set(dw::DW_AT_type, Attr::UnitRef(ty));
        e.set(dw::DW_AT_data_member_location, Attr::Udata(at));
    }

    fn show(&self, ty: &Ty) -> String {
        let list = |ts: &[Ty]| ts.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(", ");
        match ty {
            Ty::Int(t) => t.name().into(),
            Ty::Float(b) => format!("f{b}"),
            Ty::Bool => "bool".into(),
            Ty::Char => "char".into(),
            Ty::Str => "str".into(),
            Ty::String => "String".into(),
            Ty::Vec(t) => format!("Vec<{}>", self.show(t)),
            Ty::Box(t) => format!("Box<{}>", self.show(t)),
            Ty::Ref(m, t) => format!("&{}{}", if *m { "mut " } else { "" }, self.show(t)),
            Ty::Ptr(m, t) => format!("*{} {}", if *m { "mut" } else { "const" }, self.show(t)),
            Ty::Slice(t) => format!("[{}]", self.show(t)),
            Ty::Array(t, n) => format!("[{}; {}]", self.show(t), n.len().unwrap_or(0)),
            Ty::Tuple(ts) => format!("({})", list(ts)),
            Ty::Range(t) => format!("Range<{}>", self.show(t)),
            Ty::Adt(id, args) if args.is_empty() => self.p.adts[*id].name.clone(),
            Ty::Adt(id, args) => {
                let name = &self.p.adts[*id].name;
                if name.contains('<') { name.clone() } else { format!("{name}<{}>", list(args)) }
            }
            Ty::Closure(..) => "closure".into(),
            Ty::Fn(..) => "fn".into(),
            Ty::Dyn(..) => "dyn".into(),
            _ => "value".into(),
        }
    }

    /// The entry of a type, which is made the first time.
    fn of(&mut self, d: &mut DwarfUnit, ty: &Ty) -> UnitEntryId {
        if let Some(id) = self.known.get(ty) {
            return *id;
        }
        let name = self.show(ty);
        let usize_ty = Ty::Int(ahom_check::ty::IntTy::Usize);
        let id = match ty {
            Ty::Int(t) => {
                let how = if t.signed() { dw::DW_ATE_signed } else { dw::DW_ATE_unsigned };
                self.base(d, &name, how, t.bits() as u64 / 8)
            }
            Ty::Float(b) => self.base(d, &name, dw::DW_ATE_float, *b as u64 / 8),
            Ty::Bool => self.base(d, &name, dw::DW_ATE_boolean, 1),
            Ty::Char => self.base(d, &name, dw::DW_ATE_UTF, 4),
            Ty::Ref(_, to) | Ty::Ptr(_, to) | Ty::Box(to) if !is_unsized(to) => {
                self.pointer(d, &name, to)
            }
            Ty::Ref(_, to) | Ty::Box(to) if matches!(**to, Ty::Str | Ty::Slice(_)) => {
                let id = self.block(d, &name, 16);
                self.known.insert(ty.clone(), id);
                let ptr = self.elements(d, to);
                let len = self.of(d, &usize_ty);
                self.member(d, id, "data", ptr, 0);
                self.member(d, id, "len", len, 8);
                id
            }
            Ty::String | Ty::Vec(_) => {
                let id = self.block(d, &name, 24);
                self.known.insert(ty.clone(), id);
                let ptr = self.elements(d, ty);
                let len = self.of(d, &usize_ty);
                self.member(d, id, "data", ptr, 0);
                self.member(d, id, "len", len, 16);
                id
            }
            Ty::Array(of, n) => {
                let root = d.unit.root();
                let id = d.unit.add(root, dw::DW_TAG_array_type);
                self.known.insert(ty.clone(), id);
                let (of, index) = (self.of(d, of), self.of(d, &usize_ty));
                d.unit.get_mut(id).set(dw::DW_AT_type, Attr::UnitRef(of));
                let range = d.unit.add(id, dw::DW_TAG_subrange_type);
                let e = d.unit.get_mut(range);
                e.set(dw::DW_AT_type, Attr::UnitRef(index));
                e.set(dw::DW_AT_count, Attr::Udata(n.len().unwrap_or(0)));
                id
            }
            Ty::Tuple(tys) => {
                let l = self.layouts.of(ty);
                let id = self.block(d, &name, l.size);
                self.known.insert(ty.clone(), id);
                for (i, t) in tys.iter().enumerate() {
                    let t = self.of(d, t);
                    self.member(d, id, &i.to_string(), t, l.fields[0][i]);
                }
                id
            }
            Ty::Closure(c, _) => {
                let l = self.layouts.of(ty);
                let id = self.block(d, &name, l.size);
                self.known.insert(ty.clone(), id);
                let all = self.layouts.captures.get(c).cloned().unwrap_or_default();
                for (i, c) in all.iter().enumerate() {
                    let t = self.of(d, &captured(c));
                    self.member(d, id, &i.to_string(), t, l.fields[0][i]);
                }
                id
            }
            Ty::Adt(..) => self.adt(d, ty, &name),
            _ => self.block(d, &name, self.layouts.of(ty).size),
        };
        self.known.insert(ty.clone(), id);
        id
    }

    /// The type of the pointer in a list or text.
    fn elements(&mut self, d: &mut DwarfUnit, list: &Ty) -> UnitEntryId {
        let of = match list {
            Ty::Vec(of) | Ty::Slice(of) => (**of).clone(),
            _ => {
                // Debuggers show the text behind a pointer to such bytes.
                if let Some(id) = self.known.get(&Ty::Ptr(true, Box::new(Ty::Str))) {
                    return *id;
                }
                let byte = self.base(d, "byte", dw::DW_ATE_unsigned_char, 1);
                let root = d.unit.root();
                let id = d.unit.add(root, dw::DW_TAG_pointer_type);
                let e = d.unit.get_mut(id);
                e.set(dw::DW_AT_byte_size, Attr::Udata(8));
                e.set(dw::DW_AT_type, Attr::UnitRef(byte));
                self.known.insert(Ty::Ptr(true, Box::new(Ty::Str)), id);
                return id;
            }
        };
        self.of(d, &Ty::Ptr(false, Box::new(of)))
    }

    fn adt(&mut self, d: &mut DwarfUnit, ty: &Ty, name: &str) -> UnitEntryId {
        let Ty::Adt(adt, _) = ty else { unreachable!() };
        let l = self.layouts.of(ty);
        let id = self.block(d, name, l.size);
        self.known.insert(ty.clone(), id);
        let p = self.p;
        let adt = &p.adts[*adt];
        if !adt.is_enum {
            for (i, (name, t)) in adt.variants[0].fields.iter().enumerate() {
                let t = self.of(d, t);
                self.member(d, id, name, t, l.fields[0][i]);
            }
            return id;
        }
        let which = d.unit.add(id, dw::DW_TAG_enumeration_type);
        d.unit.get_mut(which).set(dw::DW_AT_byte_size, Attr::Udata(4));
        for (i, v) in adt.variants.iter().enumerate() {
            let one = d.unit.add(which, dw::DW_TAG_enumerator);
            let name = d.strings.add(v.name.as_str());
            let e = d.unit.get_mut(one);
            e.set(dw::DW_AT_name, Attr::StringRef(name));
            e.set(dw::DW_AT_const_value, Attr::Udata(i as u64));
        }
        self.member(d, id, "is", which, 0);
        for (i, v) in adt.variants.iter().enumerate().filter(|(_, v)| !v.fields.is_empty()) {
            let block = self.block(d, &format!("{name}::{}", v.name), l.size);
            for (j, (field, t)) in v.fields.iter().enumerate() {
                let t = self.of(d, t);
                self.member(d, block, field, t, l.fields[i][j]);
            }
            self.member(d, id, &v.name, block, 0);
        }
        id
    }
}

/// Adds everything to the object file.
pub fn write(
    debug: &mut Debug,
    p: &Program,
    layouts: &Layouts,
    map: &SourceMap,
    isa: &dyn TargetIsa,
    made: &mut ObjectProduct,
) -> Result<(), String> {
    let fail = |e: gimli::write::Error| format!("cannot write what a debugger needs: {e}");
    assert_eq!(isa.endianness(), Endianness::Little);
    let encoding = Encoding { format: Format::Dwarf32, version: 4, address_size: 8 };
    let dir = std::env::current_dir().unwrap_or_default().display().to_string();
    let main = debug.funcs.first().map_or(FileId(0), |f| f.span.file);
    let main = map.file(main).name.clone();
    let text = |s: &str| LineString::String(s.as_bytes().to_vec());
    let lines =
        LineProgram::new(encoding, LineEncoding::default(), text(&dir), None, text(&main), None);
    let mut d = DwarfUnit::new(encoding);
    d.unit.line_program = lines;
    let mut files = BTreeMap::new();
    let home = d.unit.line_program.default_directory();
    let mut file = |d: &mut DwarfUnit, id: FileId| {
        *files
            .entry(id.0)
            .or_insert_with(|| d.unit.line_program.add_file(text(&map.file(id).name), home, None))
    };
    let line = |s: Span| {
        let f = map.file(s.file);
        let (n, start) = f.line(s.lo as usize);
        (n as u64 + 1, (s.lo as usize - start) as u64 + 1)
    };
    let root = d.unit.root();
    let (name, dir) = (d.strings.add(main), d.strings.add(dir));
    let producer = d.strings.add(concat!("ahom ", env!("CARGO_PKG_VERSION")));
    let e = d.unit.get_mut(root);
    e.set(dw::DW_AT_producer, Attr::StringRef(producer));
    // Debuggers know how to show these layouts from C++.
    e.set(dw::DW_AT_language, Attr::Language(dw::DW_LANG_C_plus_plus_11));
    e.set(dw::DW_AT_name, Attr::StringRef(name));
    e.set(dw::DW_AT_comp_dir, Attr::StringRef(dir));
    let fp = match isa.triple().architecture.to_string().as_str() {
        "x86_64" => Register(6),
        _ => Register(29),
    };
    let mut types = Types { p, layouts, known: HashMap::new() };
    let mut frames = FrameTable::default();
    let cie = isa.create_systemv_cie().map(|c| frames.add_cie(c));
    let mut ranges = Vec::new();
    for f in &debug.funcs {
        let symbol = f.id.as_u32() as usize;
        let start = Address::Symbol { symbol, addend: 0 };
        ranges.push(gimli::write::Range::StartLength { begin: start, length: f.size as u64 });
        d.unit.line_program.begin_sequence(Some(start));
        let first = [(0, f.span)];
        let rest = f.lines.iter().skip_while(|l| l.0 == 0 && l.1 == f.span);
        for (at, span) in first.iter().chain(rest) {
            let id = file(&mut d, span.file);
            let (n, column) = line(*span);
            let row = d.unit.line_program.row();
            (row.address_offset, row.file) = (*at as u64, id);
            (row.line, row.column) = (n, column);
            d.unit.line_program.generate_row();
        }
        d.unit.line_program.end_sequence(f.size as u64);
        if let (Some(cie), Some(UnwindInfo::SystemV(info))) = (cie, &f.frame) {
            frames.add_fde(cie, info.to_fde(start));
        }

        let id = d.unit.add(root, dw::DW_TAG_subprogram);
        let name = d.strings.add(f.name.as_str());
        let ret = if f.ret.is_unit() || f.ret == Ty::Never { None } else { Some(&f.ret) };
        let ret = ret.map(|t| types.of(&mut d, t));
        let at = file(&mut d, f.span.file);
        let e = d.unit.get_mut(id);
        e.set(dw::DW_AT_name, Attr::StringRef(name));
        e.set(dw::DW_AT_low_pc, Attr::Address(start));
        e.set(dw::DW_AT_high_pc, Attr::Udata(f.size as u64));
        let mut base = Expression::new();
        base.op_reg(fp);
        e.set(dw::DW_AT_frame_base, Attr::Exprloc(base));
        e.set(dw::DW_AT_decl_file, Attr::FileIndex(Some(at)));
        e.set(dw::DW_AT_decl_line, Attr::Udata(line(f.span).0));
        if let Some(t) = ret {
            e.set(dw::DW_AT_type, Attr::UnitRef(t));
        }
        // The last one with a name is most often the one that hides the others.
        for v in f.vars.iter().rev() {
            let ty = types.of(&mut d, &v.ty);
            let var = d.unit.add(id, dw::DW_TAG_variable);
            let name = d.strings.add(v.name.as_str());
            let at = file(&mut d, v.span.file);
            let e = d.unit.get_mut(var);
            e.set(dw::DW_AT_name, Attr::StringRef(name));
            e.set(dw::DW_AT_decl_file, Attr::FileIndex(Some(at)));
            e.set(dw::DW_AT_decl_line, Attr::Udata(line(v.span).0));
            e.set(dw::DW_AT_type, Attr::UnitRef(ty));
            let mut place = Expression::new();
            place.op_fbreg(v.at);
            if let Some(n) = v.then {
                place.op_deref();
                if n != 0 {
                    place.op_plus_uconst(n as u64);
                }
            }
            e.set(dw::DW_AT_location, Attr::Exprloc(place));
        }
    }
    let ranges = d.unit.ranges.add(gimli::write::RangeList(ranges));
    let e = d.unit.get_mut(root);
    e.set(dw::DW_AT_low_pc, Attr::Address(Address::Constant(0)));
    e.set(dw::DW_AT_ranges, Attr::RangeListRef(ranges));

    let empty = Out { bytes: EndianVec::new(LittleEndian), relocs: Vec::new() };
    let mut sections = Sections::new(empty.clone());
    d.write(&mut sections).map_err(fail)?;
    let mut frame = gimli::write::DebugFrame::from(empty);
    frames.write_debug_frame(&mut frame).map_err(fail)?;
    let mut all: Vec<(SectionId, Out)> = vec![(SectionId::DebugFrame, frame.0)];
    let _ = sections.for_each_mut(|id, w| {
        if !w.bytes.slice().is_empty() {
            all.push((id, std::mem::replace(w, w.clone())));
        }
        Ok::<(), ()>(())
    });
    put(made, all)
}

/// Where each function is in the object file. Later sections do not move it.
fn addresses(made: &ObjectProduct) -> Result<HashMap<Vec<u8>, u64>, String> {
    use object::{Object, ObjectSymbol};
    let bytes = made.object.write().map_err(|e| e.to_string())?;
    let file = object::File::parse(&bytes[..]).map_err(|e| e.to_string())?;
    let mut out = HashMap::new();
    for s in file.symbols() {
        if let Ok(name) = s.name_bytes() {
            out.insert(name.to_vec(), s.address());
        }
    }
    Ok(out)
}

/// Makes sections of what was written, and connects them.
fn put(made: &mut ObjectProduct, all: Vec<(SectionId, Out)>) -> Result<(), String> {
    let apple = made.object.format() == BinaryFormat::MachO;
    let segment = made.object.segment_name(StandardSegment::Debug).to_vec();
    let addresses = if apple { addresses(made)? } else { HashMap::new() };
    let mut places = HashMap::new();
    for (id, w) in &all {
        let name = if apple { id.name().replace('.', "__") } else { id.name().to_string() };
        let kind =
            if *id == SectionId::DebugStr { SectionKind::DebugString } else { SectionKind::Debug };
        let section = made.object.add_section(segment.clone(), name.into_bytes(), kind);
        // References to other sections are offsets from their start, and here all start at zero.
        let mut bytes = w.bytes.slice().to_vec();
        if apple {
            for r in &w.relocs {
                if let RelocationTarget::Section(_) = r.target {
                    let size = r.size as usize;
                    bytes[r.offset..][..size].copy_from_slice(&r.addend.to_le_bytes()[..size]);
                }
            }
        }
        made.object.set_section_data(section, bytes, 1);
        places.insert(*id, (section, made.object.section_symbol(section)));
    }
    for (id, w) in &all {
        for r in &w.relocs {
            let (symbol, add): (SymbolId, u64) = match r.target {
                RelocationTarget::Section(_) if apple => continue,
                RelocationTarget::Section(to) => (places[&to].1, 0),
                RelocationTarget::Symbol(f) => {
                    let f = made.function_symbol(FuncId::from_u32(f as u32));
                    // `dsymutil` looks for functions by their addresses in this file.
                    match made.object.symbol_section_and_offset(f) {
                        Some((section, _)) if apple => {
                            let name = &made.object.symbol(f).name;
                            (section, *addresses.get(name).ok_or("a function has no address")?)
                        }
                        _ => (f, 0),
                    }
                }
            };
            let flags = RelocationFlags::Generic {
                kind: RelocationKind::Absolute,
                encoding: RelocationEncoding::Generic,
                size: r.size * 8,
            };
            let reloc =
                Reloc { offset: r.offset as u64, symbol, addend: r.addend + add as i64, flags };
            made.object.add_relocation(places[id].0, reloc).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}
