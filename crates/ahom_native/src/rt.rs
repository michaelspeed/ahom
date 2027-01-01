//! The part of every native program that is written in Rust. `build.rs` compiles it on its own,
//! and `ahom build` links it to what the compiler emits.
//!
//! Generated code describes each type with a `Desc`. Text, comparisons, copies and the end of
//! values work from these. A value that was moved away is all zeros, and dropping it does nothing.

#![allow(clippy::missing_safety_doc)]

use std::alloc::{Layout, alloc, dealloc, realloc};
use std::cell::{Cell, RefCell, UnsafeCell};
use std::cmp::Ordering;
use std::fmt::Write as _;
use std::io::Write as _;
use std::ptr::null_mut;
#[cfg(count)]
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Mutex, MutexGuard};

#[cfg(not(target_os = "macos"))]
const STACK: usize = 1 << 30;
const LONGEST: usize = 80;

type P = *mut u8;

#[repr(C)]
pub struct Name {
    ptr: *const u8,
    len: usize,
}

#[repr(C)]
pub struct Part {
    name: Name,
    desc: *const Desc,
    at: usize,
}

#[repr(C)]
pub struct Variant {
    name: Name,
    /// 0 for a unit, 1 for a tuple, 2 for named fields.
    shape: usize,
    parts: *const Part,
    count: usize,
}

#[repr(C)]
pub struct Desc {
    kind: usize,
    size: usize,
    align: usize,
    drops: usize,
    /// The type inside, for lists, boxes and references.
    of: *const Desc,
    /// The length of an array, or the bits of a number.
    n: usize,
    variants: *const Variant,
    count: usize,
    /// In the order of `Cap`.
    glue: [*const u8; 6],
    invariant: *const u8,
    destructor: *const u8,
    /// Where a value with a destructor holds 1, or 2 if it is a copy that a contract looks at.
    alive: usize,
}

#[repr(C)]
pub struct Loc {
    file: Name,
    line: usize,
    column: usize,
}

/// `String` and `Vec<T>`. An empty one has a pointer that is not zero.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct List {
    ptr: P,
    cap: usize,
    len: usize,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Fat {
    ptr: P,
    meta: usize,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Iter {
    /// The items, or the list that the items refer to.
    ptr: P,
    cap: usize,
    start: usize,
    end: usize,
    stride: usize,
    /// 1 if the items are references into a list, plus 2 if they come last to first. With 4 more,
    /// the items are parts of the text at `ptr`, and `stride` says which ones: 0 for characters,
    /// 1 for bytes, 2 for lines and 3 for words.
    mode: usize,
}

const SIGNED: usize = 0;
const UNSIGNED: usize = 1;
const FLOAT: usize = 2;
const BOOL: usize = 3;
const CHAR: usize = 4;
const STR: usize = 5;
const STRING: usize = 6;
const ADT: usize = 7;
const TUPLE: usize = 8;
const ARRAY: usize = 9;
const SLICE: usize = 10;
const VEC: usize = 11;
const BOX: usize = 12;
const RANGE: usize = 13;
const ITER: usize = 14;
const REF: usize = 15;
const FN: usize = 16;
const CLOSURE: usize = 17;
const DYN: usize = 18;

const CLONE: usize = 1;
const EQ: usize = 2;
const ORD: usize = 3;
const DEBUG: usize = 4;
const DISPLAY: usize = 5;

struct Shared<T>(UnsafeCell<T>);
unsafe impl<T> Sync for Shared<T> {}

struct State {
    witnesses: Vec<String>,
    shown: Vec<String>,
    measures: Vec<(usize, Vec<(i128, bool)>)>,
}

thread_local! {
    static STATE: RefCell<State> = const {
        RefCell::new(State {
            witnesses: Vec::new(),
            shown: Vec::new(),
            measures: Vec::new(),
        })
    };
}

/// What each task knows about itself. Generated code reads it.
#[repr(C)]
pub struct Task {
    /// Above zero while a contract is checked.
    quiet: UnsafeCell<usize>,
    /// The struct with invariants whose function is running, counted from one.
    own: UnsafeCell<usize>,
    /// Where the function that starts now was called.
    site: UnsafeCell<*const Loc>,
    /// The lowest address that the stack may reach.
    floor: UnsafeCell<usize>,
}

impl Task {
    const fn new(floor: usize) -> Task {
        Task {
            quiet: UnsafeCell::new(0),
            own: UnsafeCell::new(0),
            site: UnsafeCell::new(std::ptr::null()),
            floor: UnsafeCell::new(floor),
        }
    }
}

/// The first task. Programs without others use it directly.
#[unsafe(no_mangle)]
static ahom_first: Shared<Task> = Shared(UnsafeCell::new(Task::new(0)));

thread_local! {
    static TASK: Cell<*const Task> = const { Cell::new(ahom_first.0.get()) };
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_task() -> *const Task {
    TASK.get()
}

/// What was printed and not written yet.
static OUT: Mutex<Vec<u8>> = Mutex::new(Vec::new());

unsafe extern "C" {
    fn ahom_start() -> i64;
}

/// Counts what is allocated, for the tests of the compiler.
#[cfg(count)]
mod count {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};

    pub static LIVE: AtomicIsize = AtomicIsize::new(0);
    /// How much of it belongs to statics, which stay until the end.
    pub static KEPT: AtomicIsize = AtomicIsize::new(0);

    thread_local! {
        /// The same for this task alone.
        pub static MINE: std::cell::Cell<isize> = const { std::cell::Cell::new(0) };
        pub static MY_KEPT: std::cell::Cell<isize> = const { std::cell::Cell::new(0) };
    }

    struct Counted;

    #[global_allocator]
    static ALL: Counted = Counted;

    unsafe impl GlobalAlloc for Counted {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            LIVE.fetch_add(1, Relaxed);
            let _ = MINE.try_with(|m| m.set(m.get() + 1));
            unsafe { System.alloc(l) }
        }

        unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
            LIVE.fetch_sub(1, Relaxed);
            let _ = MINE.try_with(|m| m.set(m.get() - 1));
            unsafe { System.dealloc(p, l) }
        }

        unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
            unsafe { System.realloc(p, l, size) }
        }
    }

    /// Runs the program and reports what is left of its memory.
    pub fn watch(f: impl FnOnce() -> i64) -> i64 {
        // The standard output keeps memory of its own once it is used.
        super::flush();
        let _ = std::io::Write::write_all(&mut std::io::stderr(), b"");
        super::task::warm();
        super::os::warm();
        super::order::anew();
        let before = LIVE.load(Relaxed);
        let status = f();
        super::STATE.with_borrow_mut(|s| {
            s.witnesses = Vec::new();
            s.shown = Vec::new();
            s.measures = Vec::new();
        });
        super::flush();
        *super::lock(&super::OUT) = Vec::new();
        let left = LIVE.load(Relaxed) - before - KEPT.load(Relaxed);
        if left != 0 && std::env::var_os("AHOM_COUNT").is_some() {
            eprintln!("{left} pieces of memory were never given back");
        }
        status
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    if std::env::var_os("AHOM_ORDERS").is_some() {
        order::explore();
    }
    begin()
}

/// Starts the program itself.
fn begin() -> i32 {
    // Only the first thread of a program may open windows on macOS. The linker made its stack large.
    #[cfg(target_os = "macos")]
    unsafe {
        let this = pthread_self();
        run(pthread_get_stackaddr_np(this) as usize - pthread_get_stacksize_np(this))
    }
    #[cfg(not(target_os = "macos"))]
    {
        let start = || {
            let marker = 0u8;
            run(&raw const marker as usize - STACK)
        };
        let thread = std::thread::Builder::new().stack_size(STACK).spawn(start);
        let _ = thread.expect("a thread can start").join();
        70
    }
}

#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn pthread_self() -> usize;
    fn pthread_get_stackaddr_np(thread: usize) -> *mut u8;
    fn pthread_get_stacksize_np(thread: usize) -> usize;
}

/// Runs the program on this thread, whose stack ends at `end`.
fn run(end: usize) -> ! {
    unsafe {
        *(*ahom_first.0.get()).floor.get() = end + (1 << 20);
        if std::env::var_os("AHOM_BENCH").is_some() {
            bench(|| _ = ahom_start());
        }
        #[cfg(count)]
        let status = count::watch(|| ahom_start());
        #[cfg(not(count))]
        let status = ahom_start();
        flush();
        std::process::exit(status as u8 as i32)
    }
}

/// Runs something many times, and says how long it takes.
fn bench(f: impl Fn()) -> ! {
    use std::time::{Duration, Instant};
    let time = |n: u64| {
        let start = Instant::now();
        (0..n).for_each(|_| f());
        start.elapsed()
    };
    // The first times are slower than the rest.
    let mut n = 1;
    let mut once = time(1);
    while once < Duration::from_millis(5) {
        n *= 2;
        once = time(n);
    }
    let (start, mut all) = (Instant::now(), Vec::new());
    while all.len() < 100 && (all.len() < 3 || start.elapsed() < Duration::from_secs(1)) {
        all.push(time(n).as_nanos() as f64 / n as f64);
    }
    all.sort_by(f64::total_cmp);
    flush();
    eprintln!("bench {} {} {}", all[all.len() / 2], all[0], all[all.len() - 1]);
    std::process::exit(0)
}

/// What `leading_zeros` of the library calls.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_raw_zeros(n: u64) -> usize {
    n.leading_zeros() as usize
}

/// Which test to run.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_picked() -> usize {
    std::env::var("AHOM_TEST").ok().and_then(|n| n.parse().ok()).unwrap_or(usize::MAX)
}

/// Before and after the value of a `static` is computed.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_static_start() -> isize {
    #[cfg(count)]
    return count::MINE.get() - count::MY_KEPT.get();
    #[cfg(not(count))]
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_static_end(_before: isize) {
    #[cfg(count)]
    {
        let kept = count::MINE.get() - _before;
        count::KEPT.fetch_add(kept - count::MY_KEPT.replace(kept), Relaxed);
    }
}

/// Nothing panics while it holds a lock, because a panic ends the program.
fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn flush() -> bool {
    put_out(&mut lock(&OUT))
}

fn put_out(text: &mut Vec<u8>) -> bool {
    let mut out = std::io::stdout().lock();
    let ok = out.write_all(text).and_then(|()| out.flush()).is_ok();
    text.clear();
    ok
}

unsafe fn text<'a>(ptr: *const u8, len: usize) -> &'a str {
    if len == 0 {
        return "";
    }
    unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len)) }
}

impl Name {
    fn get(&self) -> &str {
        unsafe { text(self.ptr, self.len) }
    }
}

fn place(loc: *const Loc) -> Option<String> {
    let l = unsafe { loc.as_ref()? };
    Some(format!("{}:{}:{}", l.file.get(), l.line, l.column))
}

fn stop(message: &str, loc: *const Loc, note: Option<(&str, *const Loc)>) -> ! {
    flush();
    // The first panic is the one that counts, if several tasks have one.
    static ENDING: Mutex<()> = Mutex::new(());
    let _ending = lock(&ENDING);
    let mut out = match place(loc) {
        Some(at) => format!("panic at {at}: {message}\n"),
        None => format!("panic: {message}\n"),
    };
    if let Some((note, at)) = note
        && let Some(at) = place(at)
    {
        let _ = writeln!(out, "  {note}: {at}");
    }
    out += &order::told();
    let _ = std::io::stderr().write_all(out.as_bytes());
    std::process::exit(101)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_panic(ptr: *const u8, len: usize, loc: *const Loc) -> ! {
    stop(unsafe { text(ptr, len) }, loc, None)
}

/// Like `ahom_panic`, with another place that has to do with it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_fail(
    message: &List,
    loc: *const Loc,
    note: *const u8,
    len: usize,
    at: *const Loc,
) -> ! {
    let note = if len == 0 { None } else { Some((unsafe { text(note, len) }, at)) };
    stop(unsafe { text(message.ptr, message.len) }, loc, note)
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_bounds(i: usize, len: usize, loc: *const Loc) -> ! {
    // The index is shown with its sign.
    stop(&format!("index {i} is out of bounds; the length is {len}"), loc, None)
}

// Memory

fn layout(size: usize, align: usize) -> Layout {
    Layout::from_size_align(size, align.max(1)).unwrap_or_else(|_| {
        flush();
        eprintln!("out of memory");
        std::process::exit(70)
    })
}

fn obtain(size: usize, align: usize) -> P {
    if size == 0 {
        return align.max(1) as P;
    }
    let l = layout(size, align);
    let p = unsafe { alloc(l) };
    if p.is_null() {
        std::alloc::handle_alloc_error(l);
    }
    p
}

unsafe fn give_back(p: P, size: usize, align: usize) {
    if size > 0 && !p.is_null() {
        unsafe { dealloc(p, layout(size, align)) }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_alloc(size: usize, align: usize) -> P {
    obtain(size, align)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_free(p: P, size: usize, align: usize) {
    unsafe { give_back(p, size, align) }
}

fn bytes(count: usize, size: usize) -> usize {
    count.checked_mul(size).unwrap_or(usize::MAX)
}

unsafe fn grow(l: &mut List, d: &Desc) {
    unsafe { ahom_vec_reserve(d, l, 1) }
}

/// Makes room for this many more items.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_vec_reserve(d: &Desc, l: &mut List, more: usize) {
    if l.cap - l.len >= more || d.size == 0 {
        return;
    }
    let cap = (l.cap * 2).max(4).max(l.len.saturating_add(more));
    unsafe {
        l.ptr = if l.cap == 0 {
            obtain(bytes(cap, d.size), d.align)
        } else {
            let old = layout(l.cap * d.size, d.align);
            let new = layout(bytes(cap, d.size), d.align);
            let p = realloc(l.ptr, old, new.size());
            if p.is_null() {
                std::alloc::handle_alloc_error(new);
            }
            p
        };
    }
    l.cap = cap;
}

unsafe fn copy(from: *const u8, to: P, size: usize) {
    unsafe { std::ptr::copy(from, to, size) }
}

/// Lets a function of Rust change a `String`.
unsafe fn string<T>(l: &mut List, f: impl FnOnce(&mut String) -> T) -> T {
    unsafe {
        let mut s =
            if l.cap == 0 { String::new() } else { String::from_raw_parts(l.ptr, l.len, l.cap) };
        let out = f(&mut s);
        *l = owned(s);
        out
    }
}

pub fn owned(s: String) -> List {
    let mut s = std::mem::ManuallyDrop::new(s);
    List { ptr: s.as_mut_ptr(), cap: s.capacity(), len: s.len() }
}

// Values

impl Desc {
    unsafe fn of(&self) -> &Desc {
        unsafe { &*self.of }
    }

    unsafe fn variants(&self) -> &[Variant] {
        unsafe { std::slice::from_raw_parts(self.variants, self.count) }
    }

    /// The variant of a value and its fields. Tuples and closures have a single one.
    unsafe fn parts(&self, p: P) -> (usize, &Variant, &[Part]) {
        unsafe {
            let at = if self.kind == ADT && self.n == 1 { *(p as *const u32) as usize } else { 0 };
            let v = &self.variants()[at];
            (at, v, if v.count == 0 { &[] } else { std::slice::from_raw_parts(v.parts, v.count) })
        }
    }
}

/// What a reference or a box leads to: a type, an address and a length.
unsafe fn target(d: &Desc, p: P) -> (&Desc, P, usize) {
    unsafe {
        let of = d.of();
        match of.kind {
            STR | SLICE => {
                let f = *(p as *const Fat);
                (of, f.ptr, f.meta)
            }
            DYN => {
                let f = *(p as *const Fat);
                if f.ptr.is_null() {
                    return (of, null_mut(), 0);
                }
                let mut d = &**(f.meta as *const *const Desc);
                // A box may stand for what it holds.
                if d.kind == DYN {
                    d = of;
                }
                (d, f.ptr, 0)
            }
            _ => (of, *(p as *const P), 0),
        }
    }
}

/// The items of a list: their type, the first one and how many there are.
unsafe fn list(d: &Desc, p: P, n: usize) -> Option<(&Desc, P, usize)> {
    unsafe {
        Some(match d.kind {
            ARRAY => (d.of(), p, d.n),
            SLICE => (d.of(), p, n),
            VEC => {
                let l = *(p as *const List);
                (d.of(), l.ptr, l.len)
            }
            _ => return None,
        })
    }
}

unsafe fn number(d: &Desc, p: P) -> i128 {
    unsafe {
        match (d.kind, d.n) {
            (SIGNED, 8) => *(p as *const i8) as i128,
            (SIGNED, 16) => *(p as *const i16) as i128,
            (SIGNED, 32) => *(p as *const i32) as i128,
            (SIGNED, 64) => *(p as *const i64) as i128,
            (_, 8) => *p as i128,
            (_, 16) => *(p as *const u16) as i128,
            (_, 32) => *(p as *const u32) as i128,
            (_, 64) => *(p as *const u64) as i128,
            _ => *(p as *const i128),
        }
    }
}

unsafe fn set_number(p: P, bits: usize, v: i128) {
    unsafe {
        match bits {
            8 => *p = v as u8,
            16 => *(p as *mut u16) = v as u16,
            32 => *(p as *mut u32) = v as u32,
            64 => *(p as *mut u64) = v as u64,
            _ => *(p as *mut i128) = v,
        }
    }
}

unsafe fn float(d: &Desc, p: P) -> f64 {
    unsafe { if d.n == 32 { *(p as *const f32) as f64 } else { *(p as *const f64) } }
}

unsafe fn words(d: &Desc, p: P, n: usize) -> &str {
    unsafe {
        if d.kind == STRING {
            let l = *(p as *const List);
            return text(l.ptr, l.len);
        }
        text(p, n)
    }
}

/// The address of the item at `i`, which counts from `start`. For references, `spare` holds it.
unsafe fn item(it: &Iter, size: usize, i: usize, spare: &mut P) -> P {
    unsafe {
        let at = if it.mode & 2 == 0 { it.start + i } else { it.end - 1 - i };
        if it.mode & 1 == 0 {
            return it.ptr.add(at * size);
        }
        *spare = it.ptr.add(at * it.stride);
        spare as *mut P as P
    }
}

/// Ends a value. With `deep`, what its references lead to ends as well, as in a snapshot.
unsafe fn end(d: &Desc, p: P, deep: bool) {
    if d.drops == 0 && !deep {
        return;
    }
    unsafe {
        if !d.destructor.is_null() {
            match std::mem::take(&mut *p.add(d.alive)) {
                0 => return,
                1 if !deep => {
                    let f: extern "C" fn(P) = std::mem::transmute(d.destructor);
                    f(p);
                }
                _ => {}
            }
        }
        match d.kind {
            STRING => {
                let l = *(p as *const List);
                give_back(l.ptr, l.cap, 1);
            }
            VEC => {
                let l = *(p as *const List);
                let of = d.of();
                if l.ptr.is_null() {
                    return;
                }
                if of.drops > 0 || deep {
                    (0..l.len).for_each(|i| end(of, l.ptr.add(i * of.size), deep));
                }
                give_back(l.ptr, l.cap * of.size, of.align);
            }
            ARRAY => (0..d.n).for_each(|i| end(d.of(), p.add(i * d.of().size), deep)),
            BOX => {
                let (of, q, _) = target(d, p);
                if !q.is_null() {
                    end(of, q, deep);
                    give_back(q, of.size, of.align);
                }
            }
            REF if deep => {
                let (of, q, n) = target(d, p);
                if q.is_null() {
                    return;
                }
                match of.kind {
                    STR => give_back(q, n, 1),
                    SLICE => {
                        let of = of.of();
                        (0..n).for_each(|i| end(of, q.add(i * of.size), true));
                        give_back(q, n * of.size, of.align);
                    }
                    _ => {
                        end(of, q, true);
                        give_back(q, of.size, of.align);
                    }
                }
            }
            ITER => {
                let it = *(p as *const Iter);
                if it.mode & 1 == 1 || it.ptr.is_null() {
                    return;
                }
                let of = d.of();
                (it.start..it.end).for_each(|i| end(of, it.ptr.add(i * of.size), deep));
                give_back(it.ptr, it.cap * of.size, of.align);
            }
            ADT | TUPLE | CLOSURE => {
                for f in d.parts(p).2 {
                    end(&*f.desc, p.add(f.at), deep);
                }
            }
            _ => {}
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum How {
    /// The program's own `clone` functions decide.
    Clone,
    /// Everything that the value owns.
    Own,
    /// Also what its references lead to.
    Deep,
}

unsafe fn duplicate(d: &Desc, from: P, to: P, how: How) {
    unsafe {
        let many = |of: &Desc, from: P, n: usize| {
            let to = obtain(bytes(n, of.size), of.align);
            for i in 0..n {
                duplicate(of, from.add(i * of.size), to.add(i * of.size), how);
            }
            to
        };
        let single = d.drops == 0 && how != How::Deep;
        match d.kind {
            ADT if how == How::Clone && !d.glue[CLONE].is_null() => {
                let f: extern "C" fn(P, P) = std::mem::transmute(d.glue[CLONE]);
                f(to, from);
            }
            // Its own `clone` may stand deeper inside.
            _ if single && how == How::Own => copy(from, to, d.size),
            STRING => {
                let l = *(from as *const List);
                if l.ptr.is_null() {
                    return copy(from, to, d.size);
                }
                *(to as *mut List) = owned(text(l.ptr, l.len).to_string());
            }
            VEC => {
                let l = *(from as *const List);
                if l.ptr.is_null() {
                    return copy(from, to, d.size);
                }
                let ptr = many(d.of(), l.ptr, l.len);
                *(to as *mut List) = List { ptr, cap: l.len, len: l.len };
            }
            ARRAY => {
                let of = d.of();
                for i in 0..d.n {
                    duplicate(of, from.add(i * of.size), to.add(i * of.size), how);
                }
            }
            BOX => {
                let (of, q, _) = target(d, from);
                copy(from, to, d.size);
                if !q.is_null() {
                    *(to as *mut P) = many(of, q, 1);
                }
            }
            REF if how == How::Deep => {
                let (of, q, n) = target(d, from);
                copy(from, to, d.size);
                if q.is_null() {
                    return;
                }
                *(to as *mut P) = match of.kind {
                    STR => {
                        let new = obtain(n, 1);
                        copy(q, new, n);
                        new
                    }
                    SLICE => many(of.of(), q, n),
                    _ => many(of, q, 1),
                };
            }
            ITER => {
                let mut it = *(from as *const Iter);
                if it.mode & 1 == 0 && !it.ptr.is_null() {
                    let of = d.of();
                    let n = it.end - it.start;
                    it.ptr = many(of, it.ptr.add(it.start * of.size), n);
                    (it.cap, it.start, it.end) = (n, 0, n);
                }
                *(to as *mut Iter) = it;
            }
            ADT | TUPLE | CLOSURE => {
                // The tag, and nothing between the fields.
                copy(from, to, d.size);
                if !d.destructor.is_null() && how != How::Clone && *to.add(d.alive) != 0 {
                    *to.add(d.alive) = 2;
                }
                for f in d.parts(from).2 {
                    duplicate(&*f.desc, from.add(f.at), to.add(f.at), how);
                }
            }
            _ => copy(from, to, d.size),
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_drop(d: &Desc, p: P) {
    unsafe { end(d, p, false) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_release(d: &Desc, p: P) {
    unsafe {
        // Never filled in.
        if std::slice::from_raw_parts(p, d.size).iter().any(|b| *b != 0) {
            end(d, p, true)
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_clone(d: &Desc, from: P, to: P) {
    unsafe { duplicate(d, from, to, How::Clone) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_dup(d: &Desc, from: P, to: P) {
    unsafe { duplicate(d, from, to, How::Own) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_snapshot(d: &Desc, from: P, to: P) {
    unsafe { duplicate(d, from, to, How::Deep) }
}

// Text

unsafe fn write(d: &Desc, p: P, n: usize, debug: bool, out: &mut String) {
    unsafe {
        match d.kind {
            UNSIGNED if d.n == 128 => drop(write!(out, "{}", number(d, p) as u128)),
            SIGNED | UNSIGNED => drop(write!(out, "{}", number(d, p))),
            FLOAT if d.n == 32 => drop(write!(out, "{:?}", *(p as *const f32))),
            FLOAT => drop(write!(out, "{:?}", float(d, p))),
            BOOL => drop(write!(out, "{}", *p != 0)),
            CHAR if debug => drop(write!(out, "{:?}", *(p as *const char))),
            CHAR => out.push(*(p as *const char)),
            STR | STRING if debug => drop(write!(out, "{:?}", words(d, p, n))),
            STR | STRING => out.push_str(words(d, p, n)),
            TUPLE => {
                let parts = d.parts(p).2;
                out.push('(');
                fields(p, parts, false, out);
                out.push_str(if parts.len() == 1 { ",)" } else { ")" });
            }
            ARRAY | SLICE | VEC => {
                let (of, q, n) = list(d, p, n).unwrap();
                out.push('[');
                for i in 0..n {
                    out.push_str(if i > 0 { ", " } else { "" });
                    write(of, q.add(i * of.size), 0, true, out);
                }
                out.push(']');
            }
            ITER => {
                let all = whole(&*(p as *const Iter));
                let it = &all.it;
                out.push('[');
                let mut spare = null_mut();
                for i in 0..it.end - it.start {
                    out.push_str(if i > 0 { ", " } else { "" });
                    write(d.of(), item(it, d.of().size, i, &mut spare), 0, true, out);
                }
                out.push(']');
            }
            ADT => {
                let own = d.glue[if debug { DEBUG } else { DISPLAY }];
                if !own.is_null() {
                    let f: extern "C" fn(&mut List, P) = std::mem::transmute(own);
                    let mut s = List { ptr: null_mut(), cap: 0, len: 0 };
                    f(&mut s, p);
                    out.push_str(text(s.ptr, s.len));
                    give_back(s.ptr, s.cap, 1);
                    return;
                }
                let (_, v, parts) = d.parts(p);
                out.push_str(v.name.get());
                match v.shape {
                    0 => {}
                    1 => {
                        out.push('(');
                        fields(p, parts, false, out);
                        out.push(')');
                    }
                    _ if parts.is_empty() => out.push_str(" {}"),
                    _ => {
                        out.push_str(" { ");
                        fields(p, parts, true, out);
                        out.push_str(" }");
                    }
                }
            }
            BOX | REF => {
                let (of, q, n) = target(d, p);
                write(of, q, n, debug, out);
            }
            RANGE => range_text(d, p, out),
            _ => {}
        }
    }
}

unsafe fn fields(p: P, parts: &[Part], named: bool, out: &mut String) {
    for (i, f) in parts.iter().enumerate() {
        out.push_str(if i > 0 { ", " } else { "" });
        if named {
            let _ = write!(out, "{}: ", f.name.get());
        }
        unsafe { write(&*f.desc, p.add(f.at), 0, true, out) };
    }
}

/// The start and the end, if there are any, and whether the end is included.
unsafe fn ends(d: &Desc, p: P) -> (Option<i128>, Option<i128>, bool) {
    unsafe {
        let of = d.of();
        let flags = p.add(2 * of.size);
        let at = |i: usize| (*flags.add(i) != 0).then(|| number(of, p.add(i * of.size)));
        (at(0), at(1), *flags.add(2) != 0)
    }
}

unsafe fn range_text(d: &Desc, p: P, out: &mut String) {
    unsafe {
        let (lo, hi, inclusive) = ends(d, p);
        let size = d.of().size;
        if lo.is_some() {
            write(d.of(), p, 0, false, out);
        }
        out.push_str(if inclusive { "..=" } else { ".." });
        if hi.is_some() {
            write(d.of(), p.add(size), 0, false, out);
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_text(d: &Desc, p: P, debug: u8, out: &mut List) {
    // The program's own functions may run in between, so nothing is borrowed for long.
    let mut s = String::new();
    unsafe {
        write(d, p, 0, debug != 0, &mut s);
        string(out, |o| if o.is_empty() { *o = s } else { o.push_str(&s) });
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_push_str(out: &mut List, ptr: *const u8, len: usize) {
    unsafe { string(out, |s| s.push_str(text(ptr, len))) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_push(out: &mut List, c: u32) {
    unsafe { string(out, |s| s.push(char::from_u32_unchecked(c))) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_print(ptr: *const u8, len: usize, errors: u8, loc: *const Loc) {
    let text = unsafe { text(ptr, len) }.as_bytes();
    if errors != 0 {
        // What was printed before should be seen before.
        flush();
        let _ = std::io::stderr().write_all(text);
        return;
    }
    let mut out = lock(&OUT);
    out.extend_from_slice(text);
    if out.len() > 8192 && !put_out(&mut out) {
        drop(out);
        stop("cannot write to standard output", loc, None);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_float(ptr: *const u8, len: usize, out: *mut f64) -> bool {
    let x = unsafe { text(ptr, len) }.parse();
    x.map(|x| unsafe { out.write(x) }).is_ok()
}

/// Copies bytes into a `String` if they are text.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_utf8(ptr: *const u8, len: usize, out: *mut List) -> bool {
    let bytes = if len == 0 { &[] } else { unsafe { std::slice::from_raw_parts(ptr, len) } };
    let Ok(text) = std::str::from_utf8(bytes) else { return false };
    unsafe { out.write(owned(text.to_string())) };
    true
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_hash(before: u64, ptr: *const u8, len: usize) -> u64 {
    use std::hash::Hasher;
    let mut h = std::hash::DefaultHasher::new();
    h.write_u64(before);
    h.write(unsafe { text(ptr, len) }.as_bytes());
    h.finish()
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_seed() -> u64 {
    // The compiler's tests compare what programs show.
    if cfg!(count) {
        return 1;
    }
    use std::hash::{BuildHasher, Hasher};
    static SEED: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *SEED.get_or_init(|| std::hash::RandomState::new().build_hasher().finish())
}

// Comparing

unsafe fn order(d: &Desc, a: P, b: P, n: (usize, usize), eq: bool) -> Option<Ordering> {
    unsafe {
        Some(match d.kind {
            SIGNED => number(d, a).cmp(&number(d, b)),
            UNSIGNED => (number(d, a) as u128).cmp(&(number(d, b) as u128)),
            FLOAT => return float(d, a).partial_cmp(&float(d, b)),
            BOOL => (*a != 0).cmp(&(*b != 0)),
            CHAR => (*(a as *const u32)).cmp(&*(b as *const u32)),
            STR | STRING => words(d, a, n.0).cmp(words(d, b, n.1)),
            BOX | REF => {
                let (of, p, x) = target(d, a);
                let (_, q, y) = target(d, b);
                return order(of, p, q, (x, y), eq);
            }
            ADT | TUPLE => {
                if !d.glue[EQ].is_null() && eq {
                    let f: extern "C" fn(P, P) -> u8 = std::mem::transmute(d.glue[EQ]);
                    return (f(a, b) != 0).then_some(Ordering::Equal);
                }
                if !d.glue[ORD].is_null() && !eq {
                    let f: extern "C" fn(&mut u32, P, P) = std::mem::transmute(d.glue[ORD]);
                    let mut out = 0;
                    f(&mut out, a, b);
                    return Some(out.cmp(&1));
                }
                let (v, _, xs) = d.parts(a);
                let (w, ..) = d.parts(b);
                if v != w {
                    return Some(v.cmp(&w));
                }
                for f in xs {
                    match order(&*f.desc, a.add(f.at), b.add(f.at), (0, 0), eq) {
                        Some(Ordering::Equal) => {}
                        other => return other,
                    }
                }
                Ordering::Equal
            }
            RANGE => {
                if ends(d, a) == ends(d, b) {
                    Ordering::Equal
                } else {
                    Ordering::Less
                }
            }
            ARRAY | SLICE | VEC => {
                let (of, p, x) = list(d, a, n.0)?;
                let (_, q, y) = list(d, b, n.1)?;
                if eq && x != y {
                    return None;
                }
                for i in 0..x.min(y) {
                    match order(of, p.add(i * of.size), q.add(i * of.size), (0, 0), eq) {
                        Some(Ordering::Equal) => {}
                        other => return other,
                    }
                }
                x.cmp(&y)
            }
            _ => return None,
        })
    }
}

/// -1, 0 or 1, or 2 if there is no order. The two may differ in how many references and which
/// kind of list or text they are.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_order(d: &Desc, a: P, e: &Desc, b: P, eq: u8) -> i32 {
    unsafe {
        let peel = |mut d: *const Desc, mut p: P| {
            let mut n = 0;
            while (*d).kind == REF {
                let (of, q, m) = target(&*d, p);
                (d, p, n) = (of, q, m);
            }
            (&*d, p, n)
        };
        let ((d, a, x), (e, b, y)) = (peel(d, a), peel(e, b));
        let o = if d.kind != e.kind && matches!(d.kind, STR | STRING) {
            Some(words(d, a, x).cmp(words(e, b, y)))
        } else if d.kind != e.kind && list(d, a, x).is_some() {
            let ((of, p, x), (_, q, y)) = (list(d, a, x).unwrap(), list(e, b, y).unwrap());
            let slice = Desc { kind: SLICE, of, ..std::ptr::read(d) };
            order(&slice, p, q, (x, y), eq != 0)
        } else {
            order(d, a, b, (x, y), eq != 0)
        };
        o.map_or(2, |o| o as i32)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_has(d: &Desc, p: P, n: usize, e: &Desc, x: P) -> u8 {
    unsafe { (0..n).any(|i| ahom_order(d, p.add(i * d.size), e, x, 1) == 0) as u8 }
}

/// Sorts like the interpreter: equal items, and those without an order, keep their places.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_sort(d: &Desc, p: P, n: usize) {
    if n < 2 || d.size == 0 {
        return;
    }
    unsafe fn part(d: &Desc, p: P, at: &mut [usize]) {
        if at.len() < 2 {
            return;
        }
        let half = at.len() / 2;
        let (l, r) = at.split_at_mut(half);
        unsafe {
            part(d, p, l);
            part(d, p, r);
            let mut out = Vec::with_capacity(l.len() + r.len());
            let (mut i, mut j) = (0, 0);
            while i < l.len() && j < r.len() {
                let (x, y) = (p.add(l[i] * d.size), p.add(r[j] * d.size));
                if order(d, y, x, (0, 0), false) == Some(Ordering::Less) {
                    out.push(r[j]);
                    j += 1;
                } else {
                    out.push(l[i]);
                    i += 1;
                }
            }
            out.extend_from_slice(&l[i..]);
            out.extend_from_slice(&r[j..]);
            at.copy_from_slice(&out);
        }
    }
    let mut at: Vec<usize> = (0..n).collect();
    unsafe {
        part(d, p, &mut at);
        let old = std::slice::from_raw_parts(p, n * d.size).to_vec();
        for (i, from) in at.into_iter().enumerate() {
            copy(old.as_ptr().add(from * d.size), p.add(i * d.size), d.size);
        }
    }
}

// Numbers

fn fits(v: i128, bits: usize, signed: bool) -> bool {
    let unused = 128 - bits as u32;
    if signed { v << unused >> unused == v } else { bits == 128 || v >= 0 && v >> bits == 0 }
}

fn exact(op: u32, a: i128, b: i128, bits: usize, signed: bool) -> Option<i128> {
    if bits == 128 && !signed {
        let (a, b) = (a as u128, b as u128);
        return match op {
            0 => a.checked_add(b),
            1 => a.checked_sub(b),
            2 => a.checked_mul(b),
            3 => a.checked_div(b),
            4 => a.checked_rem(b),
            5 => (b < 128 && a << b >> b == a).then(|| a << b),
            _ => (b < 128).then(|| a >> b),
        }
        .map(|v| v as i128);
    }
    let v = match op {
        0 => a.checked_add(b),
        1 => a.checked_sub(b),
        2 => a.checked_mul(b),
        3 => a.checked_div(b),
        4 if signed && b == -1 && a == i128::MIN >> (128 - bits) => None,
        4 => a.checked_rem(b),
        5 => ((0..bits as i128).contains(&b) && a << b >> b == a).then(|| a << b),
        _ => (0..bits as i128).contains(&b).then(|| a >> b),
    }?;
    fits(v, bits, signed).then_some(v)
}

/// Computes with numbers of any size. Gives 0 if the result does not fit.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_int(op: u32, d: &Desc, a: P, e: &Desc, b: P, out: P) -> u8 {
    unsafe {
        let mut y = number(e, b);
        // A huge shift by a `u128` must not look negative.
        if op >= 5 && e.kind == UNSIGNED && y < 0 {
            y = i128::MAX;
        }
        match exact(op, number(d, a), y, d.n, d.kind == SIGNED) {
            Some(v) => {
                set_number(out, d.n, v);
                1
            }
            None => 0,
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_pow(d: &Desc, a: P, n: u32, out: P) -> u8 {
    unsafe {
        let signed = d.kind == SIGNED;
        let (mut base, mut n, mut v) = (Some(number(d, a)), n, 1);
        while n > 0 {
            if n % 2 == 1 {
                let Some(x) = base.and_then(|b| exact(2, v, b, d.n, signed)) else { return 0 };
                v = x;
            }
            n /= 2;
            base = base.and_then(|b| exact(2, b, b, d.n, signed));
        }
        set_number(out, d.n, v);
        1
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_to_float(d: &Desc, p: P, bits: u32) -> f64 {
    unsafe {
        let v = number(d, p);
        match (d.kind, bits) {
            (UNSIGNED, 32) => v as u128 as f32 as f64,
            (UNSIGNED, _) => v as u128 as f64,
            (_, 32) => v as f32 as f64,
            _ => v as f64,
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_from_float(v: f64, d: &Desc, out: P) -> u8 {
    let v = v.trunc();
    let signed = d.kind == SIGNED;
    let most = if signed { u128::MAX >> (129 - d.n) } else { u128::MAX >> (128 - d.n) };
    let least = if signed { i128::MIN >> (128 - d.n) } else { 0 };
    if !(v >= least as f64 && v < (most / 2 + 1) as f64 * 2.0) {
        return 0;
    }
    unsafe { set_number(out, d.n, if signed { v as i128 } else { v as u128 as i128 }) };
    1
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_rem(a: f64, b: f64) -> f64 {
    a % b
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_round(a: f64) -> f64 {
    a.round()
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_least(a: f64, b: f64, max: u8) -> f64 {
    if max == 0 { a.min(b) } else { a.max(b) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_misfit(
    d: &Desc,
    p: P,
    name: *const u8,
    len: usize,
    loc: *const Loc,
) -> ! {
    unsafe {
        let mut s = String::new();
        write(d, p, 0, false, &mut s);
        stop(&format!("`{s}` does not fit in `{}`", text(name, len)), loc, None)
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_is(c: u32, what: u32) -> u8 {
    let c = unsafe { char::from_u32_unchecked(c) };
    (match what {
        0 => c.is_alphabetic(),
        1 => c.is_numeric(),
        _ => c.is_whitespace(),
    }) as u8
}

// Lists and text

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_vec_push(d: &Desc, l: &mut List, x: P) {
    unsafe {
        grow(l, d);
        copy(x, l.ptr.add(l.len * d.size), d.size);
    }
    l.len += 1;
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_vec_pop(d: &Desc, l: &mut List, out: P) -> u8 {
    if l.len == 0 {
        return 0;
    }
    l.len -= 1;
    unsafe { copy(l.ptr.add(l.len * d.size), out, d.size) };
    1
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_vec_insert(d: &Desc, l: &mut List, i: usize, x: P, loc: *const Loc) {
    if i > l.len {
        let len = l.len;
        stop(&format!("position {i} is out of bounds; the length is {len}"), loc, None);
    }
    unsafe {
        grow(l, d);
        let at = l.ptr.add(i * d.size);
        copy(at, at.add(d.size), (l.len - i) * d.size);
        copy(x, at, d.size);
    }
    l.len += 1;
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_vec_remove(
    d: &Desc,
    l: &mut List,
    i: usize,
    out: P,
    loc: *const Loc,
) {
    if i >= l.len {
        ahom_bounds(i, l.len, loc);
    }
    l.len -= 1;
    unsafe {
        let at = l.ptr.add(i * d.size);
        copy(at, out, d.size);
        copy(at.add(d.size), at, (l.len - i) * d.size);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_vec_truncate(d: &Desc, l: &mut List, n: usize) {
    while l.len > n {
        l.len -= 1;
        unsafe { end(d, l.ptr.add(l.len * d.size), false) };
    }
}

/// Copies items into a new list. With `clone`, by the program's own functions.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_vec_from(d: &Desc, p: P, n: usize, clone: u8, out: &mut List) {
    unsafe {
        let ptr = obtain(bytes(n, d.size), d.align);
        if clone == 0 {
            copy(p, ptr, n * d.size);
        } else {
            (0..n).for_each(|i| ahom_clone(d, p.add(i * d.size), ptr.add(i * d.size)));
        }
        *out = List { ptr, cap: n, len: n };
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_swap(d: &Desc, p: P, n: usize, i: usize, j: usize, loc: *const Loc) {
    if i.max(j) >= n {
        ahom_bounds(i.max(j), n, loc);
    }
    if i != j {
        unsafe { std::ptr::swap_nonoverlapping(p.add(i * d.size), p.add(j * d.size), d.size) };
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_reverse(d: &Desc, p: P, n: usize) {
    for i in 0..n / 2 {
        let (a, b) = (i * d.size, (n - 1 - i) * d.size);
        unsafe { std::ptr::swap_nonoverlapping(p.add(a), p.add(b), d.size) };
    }
}

fn fat(s: &str) -> Fat {
    Fat { ptr: s.as_ptr() as P, meta: s.len() }
}

/// `chars`, `bytes`, `lines` and `split_whitespace`. Nothing is looked for until it is asked for.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_pieces(ptr: P, len: usize, what: u32, out: &mut Iter) {
    *out = Iter { ptr, cap: 0, start: 0, end: len, stride: what as usize, mode: 5 };
}

/// One part of a text.
enum Piece<'a> {
    Char(char),
    Byte(u8),
    Text(&'a str),
}

/// Takes the next part of the text that an iterator walks.
fn piece<'a>(it: &mut Iter) -> Option<Piece<'a>> {
    if it.start >= it.end {
        return None;
    }
    let back = it.mode & 2 != 0;
    if it.stride == 1 {
        let at = if back { it.end - 1 } else { it.start };
        if back {
            it.end -= 1
        } else {
            it.start += 1
        }
        return Some(Piece::Byte(unsafe { *it.ptr.add(at) }));
    }
    let s: &'a str = unsafe { text(it.ptr.add(it.start), it.end - it.start) };
    if it.stride == 0 {
        let mut all = s.chars();
        let c = if back { all.next_back()? } else { all.next()? };
        if back {
            it.end -= c.len_utf8()
        } else {
            it.start += c.len_utf8()
        }
        return Some(Piece::Char(c));
    }
    let found = match (it.stride, back) {
        (2, false) => s.lines().next(),
        (2, true) => s.lines().next_back(),
        (_, false) => s.split_whitespace().next(),
        (_, true) => s.split_whitespace().next_back(),
    };
    let Some(found) = found else {
        it.start = it.end;
        return None;
    };
    let lo = found.as_ptr() as usize - s.as_ptr() as usize;
    if back {
        it.end = it.start + lo;
    } else {
        let rest = &s[lo + found.len()..];
        let over = match it.stride {
            2 if rest.starts_with("\r\n") => 2,
            2 if !rest.is_empty() => 1,
            _ => 0,
        };
        it.start += lo + found.len() + over;
    }
    Some(Piece::Text(found))
}

/// The same items in a list, for whoever looks at all of them at once.
struct Whole {
    it: Iter,
    _chars: Vec<char>,
    _bytes: Vec<u8>,
    _texts: Vec<Fat>,
}

fn whole(from: &Iter) -> Whole {
    let (mut it, mut chars, mut bytes, mut texts) = (*from, Vec::new(), Vec::new(), Vec::new());
    if it.mode & 4 != 0 {
        while let Some(x) = piece(&mut it) {
            match x {
                Piece::Char(c) => chars.push(c),
                Piece::Byte(b) => bytes.push(b),
                Piece::Text(t) => texts.push(fat(t)),
            }
        }
        let (ptr, end) = match it.stride {
            0 => (chars.as_ptr() as P, chars.len()),
            1 => (bytes.as_ptr() as P, bytes.len()),
            _ => (texts.as_ptr() as P, texts.len()),
        };
        it = Iter { ptr, cap: 0, start: 0, end, stride: 0, mode: 0 };
    }
    Whole { it, _chars: chars, _bytes: bytes, _texts: texts }
}

/// `contains`, `starts_with` and `ends_with`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_match(
    p: *const u8,
    n: usize,
    q: *const u8,
    m: usize,
    what: u32,
) -> u8 {
    let (s, t) = unsafe { (text(p, n), text(q, m)) };
    (match what {
        0 => s.contains(t),
        1 => s.starts_with(t),
        _ => s.ends_with(t),
    }) as u8
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_find(p: *const u8, n: usize, q: *const u8, m: usize) -> isize {
    unsafe { text(p, n).find(text(q, m)).map_or(-1, |i| i as isize) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_trim(p: *const u8, n: usize, out: &mut Fat) {
    *out = fat(unsafe { text(p, n) }.trim());
}

/// Works out the part of a list or text that a range names.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_part(
    d: &Desc,
    range: P,
    words: *const u8,
    is_text: u8,
    len: usize,
    out: &mut [usize; 2],
    loc: *const Loc,
) {
    let (lo, hi, inclusive) = unsafe { ends(d, range) };
    let lo = lo.map_or(0, |v| v as u64 as usize);
    let hi = match hi {
        Some(v) if inclusive => (v as u64 as usize).saturating_add(1),
        Some(v) => v as u64 as usize,
        None => len,
    };
    if lo > hi || hi > len {
        stop(&format!("range {lo}..{hi} is out of bounds; the length is {len}"), loc, None);
    }
    if is_text != 0 {
        let s = unsafe { text(words, len) };
        if s.get(lo..hi).is_none() {
            let at = if s.is_char_boundary(lo) { hi } else { lo };
            stop(&format!("byte {at} is inside a character"), loc, None);
        }
    }
    *out = [lo, hi - lo];
}

// Iterators

/// How many items are left.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_left(it: &Iter) -> usize {
    if it.mode & 4 == 0 {
        return it.end.saturating_sub(it.start);
    }
    let mut all = unsafe { std::ptr::read(it) };
    let mut n = 0;
    while unsafe { piece(&mut all) }.is_some() {
        n += 1;
    }
    n
}

/// Moves the next item to `out`. Gives 0 if there is none.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_next(d: &Desc, it: &mut Iter, out: P) -> u8 {
    if it.mode & 4 != 0 {
        unsafe {
            match piece(it) {
                Some(Piece::Char(c)) => *(out as *mut char) = c,
                Some(Piece::Byte(b)) => *out = b,
                Some(Piece::Text(t)) => *(out as *mut Fat) = fat(t),
                None => return 0,
            }
        }
        return 1;
    }
    if it.start >= it.end {
        return 0;
    }
    unsafe {
        let mut spare = null_mut();
        let from = item(it, d.size, 0, &mut spare);
        copy(from, out, d.size);
    }
    if it.mode & 2 == 0 {
        it.start += 1;
    } else {
        it.end -= 1;
    }
    1
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_range_next(d: &Desc, p: P, out: P, loc: *const Loc) -> u8 {
    unsafe {
        let of = d.of();
        let (lo, hi, inclusive) = ends(d, p);
        let Some(at) = lo else { stop("a range without a start cannot be walked", loc, None) };
        let signed = of.kind == SIGNED;
        if let Some(hi) = hi {
            let o = if signed { at.cmp(&hi) } else { (at as u128).cmp(&(hi as u128)) };
            if o.is_gt() || o.is_eq() && !inclusive {
                return 0;
            }
        }
        match exact(0, at, 1, of.n, signed) {
            Some(next) => set_number(p, of.n, next),
            None if hi.is_some() => {
                set_number(p.add(of.size), of.n, at);
                *p.add(2 * of.size + 2) = 0;
            }
            None => ahom_range_end(of, loc),
        }
        set_number(out, of.n, at);
        1
    }
}

/// Takes the last number out of a range.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_range_back(d: &Desc, p: P, out: P, loc: *const Loc) -> u8 {
    unsafe {
        let of = d.of();
        let (Some(lo), Some(hi), inclusive) = ends(d, p) else {
            stop("a range without an end cannot be walked backwards", loc, None)
        };
        let signed = of.kind == SIGNED;
        let o = if signed { lo.cmp(&hi) } else { (lo as u128).cmp(&(hi as u128)) };
        if o.is_gt() || o.is_eq() && !inclusive {
            return 0;
        }
        let at = if inclusive { hi } else { hi.wrapping_sub(1) };
        set_number(p.add(of.size), of.n, at);
        *p.add(2 * of.size + 2) = 0;
        set_number(out, of.n, at);
        1
    }
}

/// A range without an end that got past the largest number.
#[unsafe(no_mangle)]
pub extern "C" fn ahom_range_end(d: &Desc, loc: *const Loc) -> ! {
    // The type carries its own name.
    let name = unsafe { &*d.variants }.name.get();
    stop(&format!("this range overflows `{name}`"), loc, None)
}

// Contracts

#[unsafe(no_mangle)]
pub extern "C" fn ahom_witness_reset() {
    STATE.with_borrow_mut(|s| s.witnesses.clear())
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_witnesses() -> usize {
    STATE.with_borrow(|s| s.witnesses.len())
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_witness_cut(n: usize) {
    STATE.with_borrow_mut(|s| s.witnesses.truncate(n))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_witness(d: &Desc, p: P) {
    let text = unsafe { brief(d, p) };
    STATE.with_borrow_mut(|s| s.witnesses.push(text))
}

/// Adds `name = value` to what a message shows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_show(name: *const u8, len: usize, d: &Desc, p: P) {
    unsafe {
        // A part of a box that was moved away has an address near zero.
        if p as usize > 4096 && !gone(d, p) {
            let text = format!("{} = {}", text(name, len), brief(d, p));
            STATE.with_borrow_mut(|s| s.shown.push(text));
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_shown(out: &mut List) {
    let text = STATE.with_borrow_mut(|s| {
        let mut all = std::mem::take(&mut s.shown);
        let mut witnesses = std::mem::take(&mut s.witnesses);
        if !witnesses.is_empty() {
            witnesses.reverse();
            all.push(format!("false for {}", witnesses.join(", then ")));
        }
        if all.is_empty() { String::new() } else { format!("; {}", all.join(", ")) }
    });
    unsafe { string(out, |s| s.push_str(&text)) }
}

/// Whether a value was moved away as a whole.
unsafe fn gone(d: &Desc, p: P) -> bool {
    unsafe {
        match d.kind {
            STRING | VEC | BOX | ITER => (*(p as *const P)).is_null(),
            ADT | TUPLE if d.drops > 0 => {
                let mut own = d.parts(p).2.iter().filter(|f| (*f.desc).drops > 0).peekable();
                own.peek().is_some() && own.all(|f| gone(&*f.desc, p.add(f.at)))
            }
            _ => false,
        }
    }
}

unsafe fn brief(d: &Desc, p: P) -> String {
    let mut out = String::new();
    unsafe { sketch(d, p, 0, &mut out) };
    if out.chars().count() > LONGEST {
        out = out.chars().take(LONGEST - 2).chain("..".chars()).collect();
    }
    out
}

/// A text for any value that never runs code of the program.
unsafe fn sketch(d: &Desc, p: P, n: usize, out: &mut String) {
    if out.len() > 4 * LONGEST {
        return;
    }
    unsafe {
        let many = |out: &mut String, of: &Desc, q: P, n: usize| {
            out.push('[');
            for i in 0..n.min(LONGEST) {
                out.push_str(if i > 0 { ", " } else { "" });
                sketch(of, q.add(i * of.size), 0, out);
            }
            out.push(']');
        };
        let parts = |out: &mut String, parts: &[Part], named: bool| {
            for (i, f) in parts.iter().enumerate().take(LONGEST) {
                out.push_str(if i > 0 { ", " } else { "" });
                if named {
                    let _ = write!(out, "{}: ", f.name.get());
                }
                sketch(&*f.desc, p.add(f.at), 0, out);
            }
        };
        match d.kind {
            STRING | VEC | BOX | ITER if gone(d, p) => out.push_str("a moved value"),
            TUPLE => {
                let all = d.parts(p).2;
                out.push('(');
                parts(out, all, false);
                out.push_str(if all.len() == 1 { ",)" } else { ")" });
            }
            ADT => {
                let (_, v, all) = d.parts(p);
                out.push_str(v.name.get());
                match v.shape {
                    0 => {}
                    1 => {
                        out.push('(');
                        parts(out, all, false);
                        out.push(')');
                    }
                    _ => {
                        out.push_str(" { ");
                        parts(out, all, true);
                        out.push_str(" }");
                    }
                }
            }
            ARRAY | SLICE | VEC => {
                let (of, q, n) = list(d, p, n).unwrap();
                many(out, of, q, n);
            }
            ITER => {
                let all = whole(&*(p as *const Iter));
                let it = &all.it;
                out.push('[');
                let mut spare = null_mut();
                for i in 0..(it.end - it.start).min(LONGEST) {
                    out.push_str(if i > 0 { ", " } else { "" });
                    sketch(d.of(), item(it, d.of().size, i, &mut spare), 0, out);
                }
                out.push(']');
            }
            BOX | REF => {
                let (of, q, n) = target(d, p);
                sketch(of, q, n, out);
            }
            FN | CLOSURE => out.push_str("a function"),
            _ => write(d, p, n, true, out),
        }
    }
}

/// What a `&mut` parameter led to at the start of a call.
pub struct Before {
    desc: *const Desc,
    now: P,
    len: usize,
    copy: P,
    /// The parts of the copy that may change.
    open: Vec<(*const Desc, P)>,
}

/// Copies what the reference at `p` leads to.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_before(d: &Desc, p: P) -> *mut Before {
    unsafe {
        let copy = obtain(d.size, d.align);
        duplicate(d, p, copy, How::Deep);
        let (_, now, len) = target(d, p);
        Box::into_raw(Box::new(Before { desc: d, now, len, copy, open: Vec::new() }))
    }
}

/// Lets a part change. `d` is its type and `p` where it is now.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_open(b: &mut Before, d: &Desc, p: P, n: usize) {
    unsafe {
        let (of, copy, _) = target(&*b.desc, b.copy);
        // `self` stands for everything behind it.
        let (d, p) = match d.kind {
            REF => {
                let (of, q, _) = target(d, p);
                (of, q)
            }
            _ => (d, p),
        };
        let _ = n;
        let mut open = Vec::new();
        locate(of, b.now, copy, b.len, d, p, &mut open);
        b.open.extend(open);
    }
}

/// Finds the part at `p` of type `d` in a value, and gives the same part of its copy.
unsafe fn locate(
    of: &Desc,
    now: P,
    copy: P,
    n: usize,
    d: &Desc,
    p: P,
    out: &mut Vec<(*const Desc, P)>,
) {
    unsafe {
        if std::ptr::eq(of, d) && now == p {
            return out.push((of, copy));
        }
        match of.kind {
            ADT | TUPLE => {
                for f in of.parts(now).2 {
                    locate(&*f.desc, now.add(f.at), copy.add(f.at), 0, d, p, out);
                }
            }
            ARRAY | SLICE | VEC => {
                let (t, a, len) = list(of, now, n).unwrap();
                let (_, b, _) = list(of, copy, n).unwrap();
                for i in 0..len {
                    locate(t, a.add(i * t.size), b.add(i * t.size), 0, d, p, out);
                }
            }
            BOX | REF => {
                let (t, a, len) = target(of, now);
                let (_, b, _) = target(of, copy);
                if !a.is_null() {
                    locate(t, a, b, len, d, p, out);
                }
            }
            _ => {}
        }
    }
}

/// Writes the way to a part that changed to `out`. Gives 0 if there is none.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_changed(b: *mut Before, out: &mut List) -> u8 {
    unsafe {
        let b = Box::from_raw(b);
        let (of, copy, n) = target(&*b.desc, b.copy);
        let found = difference(of, copy, b.now, (n, b.len), &b.open);
        end(&*b.desc, b.copy, true);
        give_back(b.copy, (*b.desc).size, (*b.desc).align);
        let Some(path) = found else { return 0 };
        string(out, |s| s.push_str(&path));
        1
    }
}

type Open = [(*const Desc, P)];

unsafe fn difference(d: &Desc, a: P, b: P, n: (usize, usize), open: &Open) -> Option<String> {
    let differ = |same: bool| if same { None } else { Some(String::new()) };
    unsafe {
        if open.iter().any(|o| std::ptr::eq(o.0, d) && o.1 == a) {
            return None;
        }
        match d.kind {
            FLOAT if d.n == 32 => differ(*(a as *const u32) == *(b as *const u32)),
            FLOAT => differ(*(a as *const u64) == *(b as *const u64)),
            STR | STRING => differ(words(d, a, n.0) == words(d, b, n.1)),
            ADT | TUPLE => {
                let (v, _, parts) = d.parts(a);
                if v != d.parts(b).0 {
                    return Some(String::new());
                }
                parts.iter().find_map(|f| {
                    let rest = difference(&*f.desc, a.add(f.at), b.add(f.at), (0, 0), open)?;
                    Some(format!(".{}{rest}", f.name.get()))
                })
            }
            ARRAY | SLICE | VEC => {
                let (of, p, x) = list(d, a, n.0)?;
                let (_, q, y) = list(d, b, n.1)?;
                if x != y {
                    return Some(String::new());
                }
                (0..x).find_map(|i| {
                    let at = i * of.size;
                    let rest = difference(of, p.add(at), q.add(at), (0, 0), open)?;
                    Some(format!("[{i}]{rest}"))
                })
            }
            ITER => {
                let (x, y) = (whole(&*(a as *const Iter)), whole(&*(b as *const Iter)));
                let (x, y) = (&x.it, &y.it);
                if x.end - x.start != y.end - y.start {
                    return Some(String::new());
                }
                let of = d.of();
                (0..x.end - x.start).find_map(|i| {
                    let (mut s, mut t) = (null_mut(), null_mut());
                    let (p, q) = (item(x, of.size, i, &mut s), item(y, of.size, i, &mut t));
                    difference(of, p, q, (0, 0), open).map(|rest| format!("[{i}]{rest}"))
                })
            }
            BOX | REF => {
                let (of, p, x) = target(d, a);
                let (other, q, y) = target(d, b);
                if !std::ptr::eq(of, other) || p.is_null() != q.is_null() {
                    return Some(String::new());
                }
                if p.is_null() { None } else { difference(of, p, q, (x, y), open) }
            }
            RANGE => differ(ends(d, a) == ends(d, b)),
            SIGNED | UNSIGNED => differ(number(d, a) == number(d, b)),
            BOOL => differ(*a == *b),
            CHAR => differ(*(a as *const u32) == *(b as *const u32)),
            _ => None,
        }
    }
}

type Measure = Vec<(i128, bool)>;

unsafe fn measure(d: &Desc, p: P, what: &str, loc: *const Loc) -> Measure {
    unsafe {
        let one = |d: &Desc, p: P| {
            let (v, signed) = (number(d, p), d.kind == SIGNED);
            if signed && v < 0 {
                stop(&format!("`decreases {what}` went below zero, to {v}"), loc, None);
            }
            (v, signed)
        };
        if d.kind != TUPLE {
            return vec![one(d, p)];
        }
        d.parts(p).2.iter().map(|f| one(&*f.desc, p.add(f.at))).collect()
    }
}

fn less(now: &Measure, last: &Measure) -> bool {
    for ((a, _), (b, _)) in now.iter().zip(last) {
        // Nothing here is negative, except for a large `u128`.
        match (*a as u128).cmp(&(*b as u128)) {
            Ordering::Equal => {}
            o => return o.is_lt(),
        }
    }
    false
}

fn listed(m: &Measure) -> String {
    let all: Vec<String> = m.iter().map(|(v, _)| (*v as u128).to_string()).collect();
    if all.len() == 1 { all[0].clone() } else { format!("({})", all.join(", ")) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_call_measure(
    id: usize,
    name: &Name,
    what: &Name,
    d: &Desc,
    p: P,
    site: *const Loc,
    loc: *const Loc,
) {
    let now = unsafe { measure(d, p, what.get(), loc) };
    let last = STATE.with_borrow(|s| s.measures.iter().rfind(|m| m.0 == id).map(|m| m.1.clone()));
    if let Some(last) = last
        && !less(&now, &last)
    {
        let message = format!(
            "`{}` calls itself, but `{}` does not decrease: it was {} and is {}",
            name.get(),
            what.get(),
            listed(&last),
            listed(&now)
        );
        stop(&message, site, Some(("declared here", loc)));
    }
    STATE.with_borrow_mut(|s| s.measures.push((id, now)));
}

#[unsafe(no_mangle)]
pub extern "C" fn ahom_call_measured() {
    STATE.with_borrow_mut(|s| drop(s.measures.pop()))
}

/// `last` holds what the turn before gave. It is forgotten when the loop starts again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_loop_measure(
    last: &mut *mut Measure,
    what: &Name,
    d: &Desc,
    p: P,
    loc: *const Loc,
) {
    unsafe {
        let now = measure(d, p, what.get(), loc);
        if last.is_null() {
            *last = Box::into_raw(Box::new(now));
            return;
        }
        if !less(&now, &**last) {
            let (text, last, now) = (what.get(), listed(&**last), listed(&now));
            let message = format!("the loop did not decrease `{text}`: it was {last} and is {now}");
            stop(&message, loc, None);
        }
        **last = now;
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_loop_start(last: &mut *mut Measure) {
    if !last.is_null() {
        drop(unsafe { Box::from_raw(*last) });
        *last = null_mut();
    }
}

/// Checks every value of the struct `own` inside of a value.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ahom_keeps(d: &Desc, p: P, own: &Desc, by: &Name, loc: *const Loc) {
    unsafe {
        if std::ptr::eq(d, own) && !d.invariant.is_null() {
            let f: extern "C" fn(P, *const Name, *const Loc) = std::mem::transmute(d.invariant);
            f(p, by, loc);
        }
        match d.kind {
            ADT | TUPLE => {
                for f in d.parts(p).2 {
                    ahom_keeps(&*f.desc, p.add(f.at), own, by, loc);
                }
            }
            ARRAY | VEC => {
                let (of, q, n) = list(d, p, 0).unwrap();
                (0..n).for_each(|i| ahom_keeps(of, q.add(i * of.size), own, by, loc));
            }
            BOX if (*d.of).kind != DYN => {
                let (of, q, _) = target(d, p);
                if !q.is_null() {
                    ahom_keeps(of, q, own, by, loc);
                }
            }
            _ => {}
        }
    }
}

// Tasks

mod task {
    use super::order::Op;
    use super::*;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
    use std::sync::{Arc, Condvar};
    use std::time::Duration;

    /// Only the pages that a task touches take memory. The prover of the compiler needs a lot.
    const STACK: usize = 256 << 20;

    /// Something that waits for a change at an address.
    struct Waiter {
        at: usize,
        /// Which task it is.
        who: usize,
        woken: Arc<(AtomicBool, Condvar)>,
    }

    struct Waiting {
        all: Vec<Waiter>,
        /// How many tasks are neither waiting nor over.
        running: usize,
    }

    static WAITING: Mutex<Waiting> = Mutex::new(Waiting { all: Vec::new(), running: 1 });
    /// The length of the list, for those who only want to know whether anyone waits.
    static COUNT: AtomicUsize = AtomicUsize::new(0);

    /// A group of tasks that can be told to stop. One that is inside another stops with it.
    pub struct Group {
        stopped: AtomicBool,
        /// How many of its tasks still run.
        left: AtomicUsize,
        threads: Mutex<Vec<std::thread::JoinHandle<()>>>,
        parent: Option<Arc<Group>>,
    }

    impl Group {
        fn stopped(&self) -> bool {
            self.stopped.load(SeqCst) || self.parent.as_ref().is_some_and(|p| p.stopped())
        }
    }

    thread_local! {
        static GROUP: RefCell<Option<Arc<Group>>> = const { RefCell::new(None) };
        static WOKEN: Arc<(AtomicBool, Condvar)> = Arc::new((AtomicBool::new(false), Condvar::new()));
    }

    fn me() -> usize {
        TASK.get() as usize
    }

    pub fn stopped() -> bool {
        GROUP.with_borrow(|g| g.as_ref().is_some_and(|g| g.stopped()))
    }

    /// Waits until `wake` is called for the address, unless `ready` holds already.
    fn wait(at: usize, ready: impl Fn() -> bool, limit: Option<Duration>) {
        let woken = WOKEN.with(|w| w.clone());
        let mut w = lock(&WAITING);
        woken.0.store(false, SeqCst);
        w.all.push(Waiter { at, who: me(), woken: woken.clone() });
        COUNT.fetch_add(1, SeqCst);
        if ready() {
            w.all.retain(|x| x.who != me());
            COUNT.fetch_sub(1, SeqCst);
            return;
        }
        if let Some(limit) = limit {
            // This one goes on by itself, so it still counts as running.
            w = match woken.1.wait_timeout_while(w, limit, |_| !woken.0.load(SeqCst)) {
                Ok((w, _)) => w,
                Err(e) => e.into_inner().0,
            };
            if !woken.0.load(SeqCst) {
                w.all.retain(|x| x.who != me());
                COUNT.fetch_sub(1, SeqCst);
            } else {
                w.running -= 1;
            }
            return;
        }
        w.running -= 1;
        if w.running == 0 {
            drop(w);
            super::stop("every task waits for another one", std::ptr::null(), None);
        }
        while !woken.0.load(SeqCst) {
            w = woken.1.wait(w).unwrap_or_else(|e| e.into_inner());
        }
    }

    fn wake_all(w: &mut Waiting, which: impl Fn(&Waiter) -> bool) {
        let mut i = 0;
        while i < w.all.len() {
            if which(&w.all[i]) {
                let one = w.all.swap_remove(i);
                COUNT.fetch_sub(1, SeqCst);
                // It counts as running from here on, not only once it notices.
                w.running += 1;
                one.woken.0.store(true, SeqCst);
                one.woken.1.notify_one();
            } else {
                i += 1;
            }
        }
    }

    fn wake(at: usize) {
        if COUNT.load(SeqCst) > 0 {
            wake_all(&mut lock(&WAITING), |x| x.at == at);
        }
    }

    unsafe fn atomic<'a>(p: *mut usize) -> &'a AtomicUsize {
        unsafe { AtomicUsize::from_ptr(p) }
    }

    /// A lock is two words: the task that holds it, and how often it was given back.
    ///
    /// Gives `false` if this task holds the lock already.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_enter(p: *mut usize) -> bool {
        let owner = unsafe { atomic(p) };
        let mine = me();
        order::step(Op::write(p as usize, "takes a lock"), None, &|| {
            let o = owner.load(SeqCst);
            o == 0 || o == mine
        });
        loop {
            match owner.compare_exchange(0, me(), SeqCst, SeqCst) {
                Ok(_) => return true,
                Err(o) if o == me() => return false,
                Err(_) => wait(p as usize, || owner.load(SeqCst) == 0, None),
            }
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_leave(p: *mut usize) {
        unsafe {
            atomic(p.add(1)).fetch_add(1, SeqCst);
            atomic(p).store(0, SeqCst);
        }
        wake(p as usize);
        wake(p as usize | 1);
    }

    /// A layer that is called while this task runs another call of it stops the program itself.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_layer_enter(p: *mut usize) {
        unsafe { ahom_sync_enter(p) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_layer_leave(p: *mut usize) {
        unsafe { ahom_sync_leave(p) }
    }

    /// Gives the lock back until another task had it. Gives `false` if this task should stop.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_changed(p: *mut usize) -> bool {
        let (owner, count) = unsafe { (atomic(p), atomic(p.add(1))) };
        let before = count.load(SeqCst);
        owner.store(0, SeqCst);
        if order::on() {
            let (group, mine) = (GROUP.with_borrow(|g| g.clone()), me());
            let op = Op::write(p as usize, "looks at a lock again").or_stop();
            order::step(op, None, &|| {
                let stopped = group.as_ref().is_some_and(|g| g.stopped());
                owner.load(SeqCst) == 0 && (count.load(SeqCst) != before || stopped)
            });
            owner.store(mine, SeqCst);
            return !stopped();
        }
        wake(p as usize);
        // Odd addresses are for waits that a stop ends.
        wait(p as usize | 1, || count.load(SeqCst) != before || stopped(), None);
        unsafe { ahom_sync_enter(p) };
        !stopped()
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_add(p: *mut usize, n: usize) -> usize {
        unsafe { atomic(p) }.fetch_add(n, SeqCst).wrapping_add(n)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_change(p: *mut usize, from: usize, to: usize) -> bool {
        unsafe { atomic(p) }.compare_exchange(from, to, SeqCst, SeqCst).is_ok()
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_load(p: *const usize) -> usize {
        order::step(Op::read(p as usize, "looks whether a task is done"), None, &|| true);
        unsafe { atomic(p as *mut usize) }.load(SeqCst)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_look(p: *const usize, changes: bool) -> usize {
        let op = if changes {
            Op::write(p as usize, "changes an atomic value")
        } else {
            Op::read(p as usize, "looks at an atomic value")
        };
        order::step(op, None, &|| true);
        unsafe { atomic(p as *mut usize) }.load(SeqCst)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn ahom_sync_group() -> *const Group {
        let parent = GROUP.with_borrow(|g| g.clone());
        Arc::into_raw(Arc::new(Group {
            stopped: AtomicBool::new(false),
            left: AtomicUsize::new(0),
            threads: Mutex::new(Vec::new()),
            parent,
        }))
    }

    // Only the runtime in Ahom catches panics. Here, one ends the program.

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_guard(_: *const Group) {}

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_call(code: extern "C" fn(P), data: P, _: *const Group) {
        code(data)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_broken(_: *const Group, _: P) -> bool {
        false
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_group_free(g: *const Group) {
        drop(unsafe { Arc::from_raw(g) })
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_group_stop(g: *const Group) {
        let op = Op::write(0, "decides a race").or_stop();
        order::step(op, None, &|| true);
        let mut w = lock(&WAITING);
        unsafe { (*g).stopped.store(true, SeqCst) };
        // The others only look whether they should stop, and go on waiting. Those that wait for a
        // lock or for the end of a task do not even look.
        wake_all(&mut w, |x| x.at % 2 == 1);
    }

    /// Makes what the system keeps after the first use of tasks.
    #[cfg(count)]
    pub fn warm() {
        drop(MADE.wait_timeout(lock(&MAKER), Duration::from_millis(1)));
        extern "C" fn nothing(_: P) {
            ahom_sync_sleep(1);
        }
        unsafe {
            let g = ahom_sync_group();
            ahom_sync_spawn(nothing, null_mut(), g);
            ahom_sync_finish(g);
            ahom_sync_group_free(g);
        }
    }

    struct Send<T>(T);
    unsafe impl<T> std::marker::Send for Send<T> {}

    /// Runs `code(data)` in a new task of the group.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_spawn(code: extern "C" fn(P), data: P, g: *const Group) {
        let group = unsafe {
            Arc::increment_strong_count(g);
            Arc::from_raw(g)
        };
        group.left.fetch_add(1, SeqCst);
        lock(&WAITING).running += 1;
        let all = Send((code, data, group.clone()));
        let number = order::add();
        let start = move || {
            let all = all;
            let Send((code, data, group)) = all;
            order::begin(number);
            let marker = 0u8;
            let task = Task::new(&raw const marker as usize - STACK + (1 << 20));
            TASK.set(&task);
            GROUP.set(Some(group.clone()));
            code(data);
            GROUP.set(None);
            let mut w = lock(&WAITING);
            w.running -= 1;
            if group.left.fetch_sub(1, SeqCst) == 1 {
                let at = &raw const group.left as usize;
                wake_all(&mut w, |x| x.at == at);
            }
            if w.running == 0 {
                drop(w);
                super::stop("every task waits for another one", std::ptr::null(), None);
            }
            drop(w);
            order::end();
        };
        match std::thread::Builder::new().stack_size(STACK).spawn(start) {
            Ok(t) => {
                let mut threads = lock(&group.threads);
                threads.retain(|t| !t.is_finished());
                threads.push(t);
            }
            Err(_) => {
                super::stop("the system cannot start another task", std::ptr::null(), None);
            }
        }
    }

    /// Waits until all tasks of the group are over.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_finish(g: *const Group) {
        let g = unsafe { &*g };
        let op = Op::write(&raw const g.left as usize, "waits for the tasks of its scope");
        order::step(op, None, &|| g.left.load(SeqCst) == 0);
        while g.left.load(SeqCst) != 0 {
            wait(&raw const g.left as usize, || g.left.load(SeqCst) == 0, None);
        }
        let threads = std::mem::take(&mut *lock(&g.threads));
        for t in threads {
            let _ = t.join();
        }
    }

    /// Says that something is over, for `ahom_sync_await`.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_over(done: *mut usize) {
        order::step(Op::write(done as usize, "is done"), None, &|| true);
        unsafe { atomic(done) }.store(1, SeqCst);
        wake(done as usize);
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_await(done: *mut usize) {
        let over = unsafe { atomic(done) };
        let op = Op::read(done as usize, "joins a task");
        order::step(op, None, &|| over.load(SeqCst) != 0);
        while over.load(SeqCst) == 0 {
            wait(done as usize, || over.load(SeqCst) != 0, None);
        }
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn ahom_sync_stopped() -> bool {
        order::step(Op::look("looks whether to stop"), None, &|| true);
        stopped()
    }

    /// Gives `false` if this task should stop, which also ends the sleep early.
    #[unsafe(no_mangle)]
    pub extern "C" fn ahom_sync_sleep(ms: u64) -> bool {
        if order::on() {
            let group = GROUP.with_borrow(|g| g.clone());
            order::step(Op::look("wakes up"), Some(ms), &|| {
                group.as_ref().is_some_and(|g| g.stopped())
            });
            return !stopped();
        }
        let end = std::time::Instant::now() + Duration::from_millis(ms);
        loop {
            let left = end.saturating_duration_since(std::time::Instant::now());
            if stopped() {
                return false;
            }
            if left.is_zero() {
                return true;
            }
            wait(1, stopped, Some(left));
        }
    }

    /// Lets only one task at a time compute the value of a `static`. One can need another.
    static MAKER: Mutex<[usize; 2]> = Mutex::new([0; 2]);
    static MADE: Condvar = Condvar::new();

    #[unsafe(no_mangle)]
    pub extern "C" fn ahom_static_enter() {
        let mut m = lock(&MAKER);
        while m[0] != 0 && m[0] != me() {
            m = MADE.wait(m).unwrap_or_else(|e| e.into_inner());
        }
        *m = [me(), m[1] + 1];
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn ahom_static_leave() {
        let mut m = lock(&MAKER);
        m[1] -= 1;
        if m[1] == 0 {
            m[0] = 0;
            MADE.notify_all();
        }
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn ahom_sync_new(size: usize) -> P {
        obtain(size.max(1), 16)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_sync_delete(p: P, size: usize) {
        unsafe { give_back(p, size.max(1), 16) }
    }
}

/// Runs a test in every order that its tasks can have.
///
/// Only one task runs at a time. Before anything that another task could notice, it stops, and one
/// of the tasks that can go on does so. Each order is a run in a process of its own, which follows
/// a list of choices and goes on with the first choice after the end of that list. The next list
/// changes the last choice that has not been tried in all ways.
///
/// Two steps that have nothing to do with each other lead to the same state in both orders. So a
/// task that was tried at some point sleeps in the other ways from there, until a step happens that
/// matters to it. This leaves out most orders, but no outcome.
mod order {
    use super::*;
    use std::collections::HashMap;
    use std::sync::Condvar;
    use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

    /// What a task does next.
    #[derive(Clone, Copy)]
    pub struct Op {
        /// The address that it is about, or 0.
        at: usize,
        write: bool,
        /// It has to do with a group that stops.
        stop: bool,
        what: &'static str,
    }

    impl Op {
        pub fn write(at: usize, what: &'static str) -> Op {
            Op { at, write: true, stop: false, what }
        }

        pub fn read(at: usize, what: &'static str) -> Op {
            Op { at, write: false, stop: false, what }
        }

        pub fn look(what: &'static str) -> Op {
            Op { at: 0, write: false, stop: true, what }
        }

        pub fn or_stop(self) -> Op {
            Op { stop: true, ..self }
        }

        /// Whether the order of the two steps matters.
        fn matters(&self, other: &Op) -> bool {
            let decides = |o: &Op| o.stop && o.at == 0 && o.write;
            self.at != 0 && self.at == other.at && (self.write || other.write)
                || self.stop && other.stop && (decides(self) || decides(other))
        }

        /// Nothing depends on when this happens.
        fn alone(&self) -> bool {
            self.at == 0 && !self.stop
        }
    }

    struct One {
        over: bool,
        op: Op,
        /// Whether it can go on. This belongs to the task, which stays where it is.
        ready: *const (dyn Fn() -> bool + 'static),
        until: Option<u64>,
        asleep: bool,
        /// How often the address had changed when the task last looked at it.
        looked: HashMap<usize, usize>,
    }

    unsafe impl Send for One {}

    #[derive(Default)]
    struct Order {
        tasks: Vec<One>,
        current: usize,
        /// Time only passes when every task waits.
        now: u64,
        depth: usize,
        changes: HashMap<usize, usize>,
        story: Vec<(usize, Op)>,
    }

    /// A point where several tasks could go on, as bits.
    #[repr(C)]
    #[derive(Clone, Copy, Default)]
    struct Choice {
        could: u64,
        tried: u64,
        taken: u64,
    }

    /// Choices in one run.
    const MOST: usize = 4000;
    const ORDERS: usize = 20_000;

    /// What a run and the process that started it share.
    #[repr(C)]
    struct Board {
        /// How many choices the run has to follow, and how many there were.
        given: usize,
        count: usize,
        /// It turned out to be the same as an earlier one, or too long.
        same: bool,
        long: bool,
        choices: [Choice; MOST],
    }

    static ON: AtomicBool = AtomicBool::new(false);
    static LOUD: AtomicBool = AtomicBool::new(false);
    static ORDER: Mutex<Option<Order>> = Mutex::new(None);
    static TURN: Condvar = Condvar::new();
    static BOARD: std::sync::atomic::AtomicPtr<Board> =
        std::sync::atomic::AtomicPtr::new(null_mut());

    thread_local! {
        static ME: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    pub fn on() -> bool {
        ON.load(SeqCst)
    }

    unsafe extern "C" {
        fn _exit(status: i32) -> !;
    }

    /// Each run is a process, which shares the board with the first one.
    #[cfg(unix)]
    mod run {
        use super::*;

        unsafe extern "C" {
            fn fork() -> i32;
            fn waitpid(id: i32, status: *mut i32, options: i32) -> i32;
            fn mmap(at: *mut u8, len: usize, may: i32, how: i32, file: i32, from: i64) -> *mut u8;
            fn open(path: *const std::ffi::c_char, how: i32, ...) -> i32;
            fn dup2(from: i32, to: i32) -> i32;
        }

        pub fn board() -> *mut u8 {
            let anywhere = if cfg!(target_os = "macos") { 0x1001 } else { 0x21 };
            let p = unsafe { mmap(null_mut(), size_of::<Board>(), 3, anywhere, -1, 0) };
            if p as isize == -1 { null_mut() } else { p }
        }

        /// Gives the status of a run, or `None` if none can start.
        pub fn once(loud: bool) -> Option<i32> {
            let id = unsafe { fork() };
            if id < 0 {
                return None;
            }
            if id == 0 {
                if !loud {
                    unsafe {
                        let nowhere = open(c"/dev/null".as_ptr(), 1);
                        dup2(nowhere, 1);
                        dup2(nowhere, 2);
                    }
                }
                attempt(loud);
            }
            let mut status = 0;
            while unsafe { waitpid(id, &mut status, 0) } != id {}
            // Zero for an end without an error, else the status or the signal.
            Some(if status & 127 != 0 { 128 + (status & 127) } else { status >> 8 & 255 })
        }
    }

    /// Windows cannot copy a process, so the program starts again, and finds the board by its name.
    #[cfg(windows)]
    mod run {
        use super::*;
        use std::process::{Command, Stdio};

        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn CreateFileMappingW(
                file: isize,
                rights: *const u8,
                how: u32,
                high: u32,
                low: u32,
                name: *const u16,
            ) -> isize;
            fn MapViewOfFile(map: isize, how: u32, high: u32, low: u32, len: usize) -> *mut u8;
        }

        fn map(name: &str) -> *mut u8 {
            let name: Vec<u16> = name.encode_utf16().chain([0]).collect();
            let size = size_of::<Board>() as u32;
            unsafe {
                // 4 is `PAGE_READWRITE`, and 6 allows to read and write.
                let map = CreateFileMappingW(-1, std::ptr::null(), 4, 0, size, name.as_ptr());
                if map == 0 { null_mut() } else { MapViewOfFile(map, 6, 0, 0, 0) }
            }
        }

        fn name(process: u32) -> String {
            format!("Local\\ahom-orders-{process}")
        }

        pub fn board() -> *mut u8 {
            // In a run, this is where it begins.
            if let Ok(of) = std::env::var("AHOM_BOARD") {
                let board = map(&of);
                if !board.is_null() {
                    BOARD.store(board as *mut Board, SeqCst);
                    attempt(std::env::var_os("AHOM_LOUD").is_some());
                }
                return board;
            }
            map(&name(std::process::id()))
        }

        pub fn once(loud: bool) -> Option<i32> {
            let mut c = Command::new(std::env::current_exe().ok()?);
            c.env("AHOM_BOARD", name(std::process::id()));
            if loud {
                c.env("AHOM_LOUD", "1");
            } else {
                c.stdout(Stdio::null()).stderr(Stdio::null());
            }
            Some(c.status().ok()?.code().unwrap_or(70))
        }
    }

    /// Runs the test again and again. Only returns in the processes that do so.
    pub fn explore() {
        let board = run::board();
        if board.is_null() {
            super::stop("there is no memory for the choices of a test", std::ptr::null(), None);
        }
        let b = unsafe { &mut *(board as *mut Board) };
        BOARD.store(b, SeqCst);
        let start = std::time::Instant::now();
        let (mut orders, mut whole) = (0, true);
        loop {
            let status = try_order(b, false);
            if status != 0 && !b.same {
                // Once more, now for people.
                let status = try_order(b, true);
                eprintln!("order {} of its tasks fails", orders + 1);
                unsafe { _exit(if status == 0 { 101 } else { status }) }
            }
            orders += !b.same as usize;
            whole &= !b.long;
            if orders >= ORDERS || start.elapsed().as_secs() >= 60 {
                whole = false;
                break;
            }
            // The next one differs in the last choice that has more ways.
            while b.count > 0 {
                let c = &mut b.choices[b.count - 1];
                c.tried |= 1 << c.taken;
                let left = c.could & !c.tried;
                if left != 0 {
                    c.taken = left.trailing_zeros() as u64;
                    break;
                }
                b.count -= 1;
            }
            if b.count == 0 {
                break;
            }
            b.given = b.count;
        }
        eprintln!("orders {orders} {}", if whole { "all" } else { "some" });
        unsafe { _exit(0) }
    }

    fn try_order(b: &mut Board, loud: bool) -> i32 {
        if loud {
            b.given = b.count;
        }
        (b.count, b.same, b.long) = (0, false, false);
        run::once(loud).unwrap_or_else(|| {
            super::stop("the system cannot start another process", std::ptr::null(), None)
        })
    }

    /// The rest of this process is the test.
    fn attempt(loud: bool) -> ! {
        LOUD.store(loud, SeqCst);
        let mut o = Order::default();
        o.tasks.push(One::new());
        *lock(&ORDER) = Some(o);
        ON.store(true, SeqCst);
        super::begin();
        unsafe { _exit(70) }
    }

    impl One {
        fn new() -> One {
            const ALWAYS: &dyn Fn() -> bool = &|| true;
            One {
                over: false,
                op: Op { at: 0, write: false, stop: false, what: "starts" },
                ready: ALWAYS,
                until: None,
                asleep: false,
                looked: HashMap::new(),
            }
        }
    }

    /// Forgets what happened before the test.
    #[cfg(count)]
    pub fn anew() {
        if let Some(o) = lock(&ORDER).as_mut() {
            o.tasks.truncate(1);
            o.story.clear();
        }
    }

    /// Adds a task, which does not run yet.
    pub fn add() -> usize {
        let mut o = lock(&ORDER);
        let Some(o) = o.as_mut() else { return 0 };
        o.tasks.push(One::new());
        if o.tasks.len() > 64 {
            super::stop("a test in every order can have 63 tasks at most", std::ptr::null(), None);
        }
        o.tasks.len() - 1
    }

    pub fn begin(number: usize) {
        if on() {
            ME.set(number);
            wait(lock(&ORDER));
        }
    }

    fn wait(mut o: MutexGuard<'_, Option<Order>>) {
        while o.as_ref().unwrap().current != ME.get() {
            o = TURN.wait(o).unwrap_or_else(|e| e.into_inner());
        }
    }

    pub fn end() {
        if on() {
            let mut o = lock(&ORDER);
            o.as_mut().unwrap().tasks[ME.get()].over = true;
            drop(pick(o));
        }
    }

    /// Lets the others go first in some of the orders, and waits until `ready` holds. With `after`,
    /// it also goes on when that many milliseconds are over.
    pub fn step(op: Op, after: Option<u64>, ready: &dyn Fn() -> bool) {
        if !on() {
            return;
        }
        let mut o = lock(&ORDER);
        let all = o.as_mut().unwrap();
        let now = all.now;
        let me = &mut all.tasks[ME.get()];
        me.op = op;
        me.until = after.map(|a| now + a);
        // It is only used until this function ends.
        me.ready =
            unsafe { std::mem::transmute::<&dyn Fn() -> bool, &'static dyn Fn() -> bool>(ready) };
        wait(pick(o));
    }

    /// Chooses who goes on.
    fn pick(mut guard: MutexGuard<'_, Option<Order>>) -> MutexGuard<'_, Option<Order>> {
        let o = guard.as_mut().unwrap();
        let b = unsafe { &mut *BOARD.load(SeqCst) };
        let taken = loop {
            let ready = |t: &One| {
                !t.over && (unsafe { (*t.ready)() } || t.until.is_some_and(|u| u <= o.now))
            };
            let mut can: Vec<usize> = (0..o.tasks.len()).filter(|i| ready(&o.tasks[*i])).collect();
            // A task that looks at the same thing again and again waits for it to change.
            let news = |i: &usize| {
                let t = &o.tasks[*i];
                let version = o.changes.get(&t.op.at).copied().unwrap_or(0);
                t.op.write || t.until.is_some() || t.looked.get(&t.op.at) != Some(&version)
            };
            if can.iter().any(news) {
                can.retain(news);
            }
            if can.is_empty() {
                let next = o.tasks.iter().filter(|t| !t.over).filter_map(|t| t.until).min();
                let Some(next) = next else {
                    drop(guard);
                    super::stop("every task waits for another one", std::ptr::null(), None);
                };
                o.now = next;
                continue;
            }
            if let Some(i) = can.iter().find(|i| o.tasks[**i].op.alone()) {
                break *i;
            }
            let awake: Vec<usize> = can.iter().copied().filter(|i| !o.tasks[*i].asleep).collect();
            if awake.is_empty() {
                b.same = true;
                unsafe { _exit(0) }
            }
            if can.len() == 1 {
                break can[0];
            }
            let at = o.depth;
            o.depth += 1;
            if at >= MOST {
                b.long = true;
                unsafe { _exit(0) }
            }
            let could = awake.iter().fold(0, |bits, i| bits | 1 << i);
            if at >= b.given {
                let first = if awake.contains(&o.current) { o.current } else { awake[0] };
                b.choices[at] = Choice { could, tried: 0, taken: first as u64 };
            }
            b.count = at + 1;
            let c = b.choices[at];
            if c.could != could {
                LOUD.store(true, SeqCst);
                drop(guard);
                let message = "this test does something else in each run, even with the same order";
                super::stop(message, std::ptr::null(), None);
            }
            for (i, t) in o.tasks.iter_mut().enumerate() {
                t.asleep |= c.tried >> i & 1 == 1;
            }
            break c.taken as usize;
        };
        let op = o.tasks[taken].op;
        for t in o.tasks.iter_mut() {
            t.asleep &= !t.op.matters(&op);
        }
        if op.write {
            *o.changes.entry(op.at).or_default() += 1;
        } else {
            let version = o.changes.get(&op.at).copied().unwrap_or(0);
            o.tasks[taken].looked.insert(op.at, version);
        }
        if op.what != "starts" || taken > 0 {
            o.story.push((taken, op));
        }
        o.current = taken;
        TURN.notify_all();
        guard
    }

    /// The steps that led here, for a test that failed.
    pub fn told() -> String {
        if !on() || !LOUD.load(SeqCst) {
            return String::new();
        }
        // Whoever stops the program may have been choosing.
        let Ok(o) = ORDER.try_lock() else { return String::new() };
        let Some(o) = o.as_ref() else { return String::new() };
        const SHOWN: usize = 40;
        let mut out = "  the steps that lead here:\n".to_string();
        if o.story.len() > SHOWN {
            let _ = writeln!(out, "    .. {} more", o.story.len() - SHOWN);
        }
        // Locks have no names here, so they get numbers.
        let mut locks = Vec::new();
        for (i, (who, op)) in o.story.iter().enumerate() {
            let mut what = op.what.to_string();
            if what.contains("a lock") {
                let known = locks.iter().position(|l| *l == op.at);
                let n = known.unwrap_or_else(|| {
                    locks.push(op.at);
                    locks.len() - 1
                });
                what = what.replace("a lock", &format!("lock {}", n + 1));
            }
            if i + SHOWN >= o.story.len() {
                let _ = match who {
                    0 => writeln!(out, "    the test {what}"),
                    n => writeln!(out, "    task {n} {what}"),
                };
            }
        }
        out
    }
}

/// Files, connections and the rest of the system. `std::os` calls this with a number for each
/// thing to do, and gets a number back. Bytes wait in `LEFT` until it takes them.
mod os {
    use super::*;
    use std::io::{BufRead, Error, ErrorKind, Read, Write};
    use std::net::{TcpListener, TcpStream};
    #[cfg(unix)]
    use std::os::fd::AsRawFd as Raw;
    #[cfg(windows)]
    use std::os::windows::io::AsRawSocket as Raw;
    use std::sync::Arc;
    use std::time::{Instant, SystemTime, UNIX_EPOCH};

    thread_local! {
        static LEFT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    }

    #[derive(Clone)]
    enum Socket {
        Stream(Arc<TcpStream>),
        Listener(Arc<TcpListener>),
        /// A program that runs, and both of its ends.
        #[cfg(unix)]
        Program(Arc<TcpStream>, #[expect(dead_code)] Arc<Running>),
    }

    /// The program ends with this.
    #[cfg(unix)]
    struct Running(std::process::Child);

    #[cfg(unix)]
    impl Drop for Running {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    static SOCKETS: Mutex<Vec<Option<Socket>>> = Mutex::new(Vec::new());

    #[repr(C)]
    struct Poll {
        #[cfg(unix)]
        fd: i32,
        #[cfg(windows)]
        fd: std::os::windows::io::RawSocket,
        wanted: i16,
        found: i16,
    }

    #[cfg(unix)]
    unsafe extern "C" {
        #[cfg(target_os = "macos")]
        fn poll(all: *mut Poll, count: u32, ms: i32) -> i32;
        #[cfg(not(target_os = "macos"))]
        fn poll(all: *mut Poll, count: usize, ms: i32) -> i32;
    }

    #[cfg(windows)]
    #[link(name = "ws2_32")]
    unsafe extern "system" {
        #[link_name = "WSAPoll"]
        fn poll(all: *mut Poll, count: u32, ms: i32) -> i32;
    }

    /// `POLLIN` and `POLLOUT`
    const EVENTS: (i16, i16) = if cfg!(windows) { (0x300, 0x10) } else { (1, 4) };

    fn number(on: &impl Raw) -> Poll {
        #[cfg(unix)]
        let fd = on.as_raw_fd();
        #[cfg(windows)]
        let fd = on.as_raw_socket();
        Poll { fd, wanted: 0, found: 0 }
    }

    /// Waits until something can be read or written, or this task has to stop.
    fn ready(on: &impl Raw, write: bool, ms: u64) -> Result<(), i64> {
        let start = Instant::now();
        let mut p = number(on);
        p.wanted = if write { EVENTS.1 } else { EVENTS.0 };
        loop {
            if task::stopped() {
                return Err(-6);
            }
            if order::on() {
                let message = "a test that runs in every order cannot wait for the system";
                super::stop(message, std::ptr::null(), None);
            }
            match unsafe { poll(&mut p, 1, 50) } {
                0 if ms > 0 && start.elapsed().as_millis() as u64 >= ms => return Err(-8),
                0 => {}
                n if n > 0 => return Ok(()),
                _ => {
                    let e = Error::last_os_error();
                    if e.kind() != ErrorKind::Interrupted {
                        return Err(wrong(e));
                    }
                }
            }
        }
    }

    fn wrong(e: Error) -> i64 {
        match e.kind() {
            ErrorKind::NotFound => -1,
            ErrorKind::PermissionDenied => -2,
            ErrorKind::AlreadyExists => -3,
            ErrorKind::BrokenPipe
            | ErrorKind::ConnectionReset
            | ErrorKind::ConnectionAborted
            | ErrorKind::NotConnected
            | ErrorKind::UnexpectedEof => -4,
            ErrorKind::ConnectionRefused => -5,
            _ => {
                LEFT.set(e.to_string().into_bytes());
                -7
            }
        }
    }

    fn keep(s: Socket) -> i64 {
        let mut all = lock(&SOCKETS);
        let free = all.iter().position(|s| s.is_none()).unwrap_or(all.len());
        if free == all.len() {
            all.push(None);
        }
        all[free] = Some(s);
        free as i64
    }

    fn stream(at: i64) -> Result<Arc<TcpStream>, i64> {
        match lock(&SOCKETS).get(at as usize) {
            Some(Some(Socket::Stream(s))) => Ok(s.clone()),
            #[cfg(unix)]
            Some(Some(Socket::Program(s, _))) => Ok(s.clone()),
            _ => Err(-4),
        }
    }

    fn listener(at: i64) -> Result<Arc<TcpListener>, i64> {
        match lock(&SOCKETS).get(at as usize) {
            Some(Some(Socket::Listener(l))) => Ok(l.clone()),
            _ => Err(-4),
        }
    }

    fn started(s: TcpStream) -> Result<i64, i64> {
        s.set_nonblocking(true).map_err(wrong)?;
        // Answers are written at once, so waiting for more of them only costs time.
        s.set_nodelay(true).map_err(wrong)?;
        Ok(keep(Socket::Stream(Arc::new(s))))
    }

    /// How many bytes, and how long to wait for them.
    fn numbers(a: &str) -> (u64, u64) {
        let mut all = a.split(' ').map(|n| n.parse().unwrap_or(0));
        (all.next().unwrap_or(0), all.next().unwrap_or(0))
    }

    /// Names that end with a zero byte each.
    fn names(all: impl Iterator<Item = std::ffi::OsString>) {
        let mut out = Vec::new();
        for n in all {
            out.extend_from_slice(n.to_string_lossy().as_bytes());
            out.push(0);
        }
        LEFT.set(out);
    }

    /// Makes what stays until the end, so that it does not count as lost.
    #[cfg(count)]
    pub fn warm() {
        lock(&SOCKETS).reserve(16);
        drop(std::io::stdin().lock());
    }

    /// A program to run. `a` holds its folder, how many variables follow, their names and values,
    /// its name and its arguments.
    fn command(a: &str) -> std::process::Command {
        let mut parts = a.split('\0');
        let mut next = || parts.next().unwrap_or("");
        let folder = next();
        let count: usize = next().parse().unwrap_or(0);
        let vars: Vec<(&str, &str)> = (0..count).map(|_| (next(), next())).collect();
        let mut c = std::process::Command::new(next());
        if !folder.is_empty() {
            c.current_dir(folder);
        }
        c.envs(vars).args(parts);
        c
    }

    /// Starts another program. What it reads and writes goes through one connection.
    #[cfg(unix)]
    fn start(a: &str, input: &[u8]) -> Result<i64, i64> {
        use std::os::fd::OwnedFd;
        use std::process::Stdio;
        let (here, there) = std::os::unix::net::UnixStream::pair().map_err(wrong)?;
        // Writing to a program that is gone is an error, and not the end of this one.
        #[cfg(target_os = "macos")]
        unsafe {
            unsafe extern "C" {
                fn setsockopt(fd: i32, level: i32, name: i32, value: *const i32, len: u32) -> i32;
            }
            // SOL_SOCKET and SO_NOSIGPIPE
            setsockopt(here.as_raw_fd(), 0xffff, 0x1022, &1, 4);
        }
        here.set_nonblocking(true).map_err(wrong)?;
        let mut c = command(a);
        c.stdin(Stdio::from(OwnedFd::from(there.try_clone().map_err(wrong)?)));
        c.stdout(Stdio::from(OwnedFd::from(there))).stderr(Stdio::null());
        flush();
        let child = Arc::new(Running(c.spawn().map_err(wrong)?));
        let stream = Arc::new(TcpStream::from(OwnedFd::from(here)));
        let at = keep(Socket::Program(stream, child));
        if let Err(e) = send(at, input, 0) {
            close(at);
            return Err(e);
        }
        Ok(at)
    }

    #[cfg(not(unix))]
    fn start(_: &str, _: &[u8]) -> Result<i64, i64> {
        LEFT.set(b"programs cannot be talked to on this system yet".to_vec());
        Err(-7)
    }

    fn send(at: i64, bytes: &[u8], ms: u64) -> Result<i64, i64> {
        let s = stream(at)?;
        let mut rest = bytes;
        while !rest.is_empty() {
            match (&*s).write(rest) {
                Ok(n) => rest = &rest[n..],
                Err(e) if again(&e) => ready(&*s, true, ms)?,
                Err(e) => return Err(wrong(e)),
            }
        }
        Ok(0)
    }

    fn close(at: i64) {
        let old = lock(&SOCKETS).get_mut(at as usize).and_then(|s| s.take());
        drop(old);
    }

    /// Runs another program to its end. It leaves the length of what the program wrote, that, and
    /// its errors. Gives its status.
    fn program(a: &str, input: &[u8]) -> Result<i64, i64> {
        use std::process::Stdio;
        let mut c = command(a);
        c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        flush();
        let mut child = c.spawn().map_err(wrong)?;
        let mut to = child.stdin.take();
        let out = std::thread::scope(|s| {
            // It may write a lot before it reads everything, and need not read all of it.
            let writer = s.spawn(move || to.take().map(|mut t| t.write_all(input)));
            let out = child.wait_with_output();
            // The scope alone would go on before the thread has given back all of its memory.
            let _ = writer.join();
            out
        });
        let out = out.map_err(wrong)?;
        let mut left = (out.stdout.len() as u64).to_le_bytes().to_vec();
        left.extend(out.stdout);
        left.extend(out.stderr);
        LEFT.set(left);
        // A program that was stopped by a signal has no status of its own.
        Ok(out.status.code().map_or(256, |c| c as u8 as i64))
    }

    fn act(what: u32, a: &str, b: &[u8], n: i64) -> Result<i64, i64> {
        let done = |r: std::io::Result<()>| r.map(|_| 0).map_err(wrong);
        match what {
            1 => {
                LEFT.set(std::fs::read(a).map_err(wrong)?);
                Ok(0)
            }
            2 => done(std::fs::write(a, b)),
            3 => {
                let file = std::fs::OpenOptions::new().append(true).create(true).open(a);
                done(file.and_then(|mut f| f.write_all(b)))
            }
            4 => Ok(std::path::Path::new(a).exists() as i64),
            5 => match std::fs::symlink_metadata(a) {
                Ok(m) if m.is_dir() => done(std::fs::remove_dir(a)),
                _ => done(std::fs::remove_file(a)),
            },
            6 => done(std::fs::rename(a, String::from_utf8_lossy(b).as_ref())),
            7 => done(std::fs::create_dir_all(a)),
            8 => {
                let all: Result<Vec<_>, _> = std::fs::read_dir(a)
                    .map_err(wrong)?
                    .map(|e| e.map(|e| e.file_name()))
                    .collect();
                names(all.map_err(wrong)?.into_iter());
                Ok(0)
            }
            9 => {
                names(std::env::args_os().skip(1));
                Ok(0)
            }
            10 => {
                // The system does not like other names.
                if a.is_empty() || a.contains(['=', '\0']) {
                    return Err(-1);
                }
                LEFT.set(
                    std::env::var_os(a).ok_or(-1)?.to_string_lossy().into_owned().into_bytes(),
                );
                Ok(0)
            }
            11 => {
                let mut bytes = [0; 4];
                #[cfg(unix)]
                {
                    let mut file = std::fs::File::open("/dev/urandom").map_err(wrong)?;
                    file.read_exact(&mut bytes).map_err(wrong)?;
                }
                #[cfg(windows)]
                if !crypto::random(&mut bytes) {
                    return Err(wrong(Error::last_os_error()));
                }
                Ok(u32::from_le_bytes(bytes) as i64)
            }
            12 => {
                let since = SystemTime::now().duration_since(UNIX_EPOCH);
                Ok(since.map_or(0, |d| d.as_millis() as i64))
            }
            13 => {
                static START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
                Ok(START.get_or_init(Instant::now).elapsed().as_nanos() as i64)
            }
            14 => {
                // Whoever types should see the question first.
                flush();
                let mut line = Vec::new();
                if n != 0 {
                    // The bytes that are there, and not a line.
                    let mut input = std::io::stdin().lock();
                    line.extend_from_slice(input.fill_buf().map_err(wrong)?);
                    input.consume(line.len());
                    let any = !line.is_empty();
                    LEFT.set(line);
                    return Ok(any as i64);
                }
                let n = std::io::stdin().lock().read_until(b'\n', &mut line).map_err(wrong)?;
                if line.ends_with(b"\n") {
                    line.pop();
                    if line.ends_with(b"\r") {
                        line.pop();
                    }
                }
                LEFT.set(line);
                Ok((n > 0) as i64)
            }
            15 => Ok(std::path::Path::new(a).is_dir() as i64),
            16 => {
                let full = std::fs::canonicalize(a).map_err(wrong)?;
                let full = full.to_string_lossy().into_owned();
                // Windows gives a long form that few programs understand.
                let short = full.strip_prefix(r"\\?\").filter(|p| !p.starts_with("UNC"));
                LEFT.set(short.unwrap_or(&full).as_bytes().to_vec());
                Ok(0)
            }
            17 => match std::fs::symlink_metadata(a) {
                Ok(m) if m.is_dir() => done(std::fs::remove_dir_all(a)),
                _ => done(std::fs::remove_file(a)),
            },
            18 => program(a, b),
            19 => Ok(if cfg!(windows) {
                1
            } else if cfg!(target_os = "macos") {
                2
            } else {
                3
            }),
            20 => started(TcpStream::connect(a).map_err(wrong)?),
            21 => {
                let l = TcpListener::bind(a).map_err(wrong)?;
                l.set_nonblocking(true).map_err(wrong)?;
                Ok(keep(Socket::Listener(Arc::new(l))))
            }
            22 => Ok(listener(n)?.local_addr().map_err(wrong)?.port() as i64),
            23 => {
                let l = listener(n)?;
                loop {
                    ready(&*l, false, 0)?;
                    match l.accept() {
                        Ok((s, _)) => return started(s),
                        // Another task was faster, or whoever connected is gone again.
                        Err(e) if again(&e) || e.kind() == ErrorKind::ConnectionAborted => {}
                        Err(e) => return Err(wrong(e)),
                    }
                }
            }
            24 => {
                let s = stream(n)?;
                let (most, ms) = numbers(a);
                let most = (most as usize).min(1 << 20);
                let mut bytes = vec![0; most];
                loop {
                    ready(&*s, false, ms)?;
                    match (&*s).read(&mut bytes) {
                        Ok(n) => {
                            bytes.truncate(n);
                            LEFT.set(bytes);
                            return Ok(n as i64);
                        }
                        Err(e) if again(&e) => {}
                        Err(e) => return Err(wrong(e)),
                    }
                }
            }
            25 => send(n, b, numbers(a).1),
            26 => {
                close(n);
                Ok(0)
            }
            27 => start(a, b),
            28 => {
                flush();
                let status = command(a).status().map_err(wrong)?;
                #[cfg(unix)]
                if let Some(s) = std::os::unix::process::ExitStatusExt::signal(&status) {
                    return Ok(256 + s as i64);
                }
                Ok(status.code().unwrap_or(256) as i64)
            }
            33 => Ok(if cfg!(target_arch = "aarch64") { 2 } else { 1 }),
            30 => {
                use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
                static ASKED: AtomicBool = AtomicBool::new(false);
                extern "C" fn ask(_: i32) {
                    // Whoever asks twice does not want to wait.
                    if ASKED.swap(true, SeqCst) {
                        unsafe { _exit(130) }
                    }
                }
                unsafe extern "C" {
                    fn signal(number: i32, f: extern "C" fn(i32)) -> usize;
                    fn _exit(status: i32) -> !;
                }
                // SIGINT and SIGTERM
                unsafe {
                    signal(2, ask);
                    signal(15, ask);
                }
                while !ASKED.load(SeqCst) {
                    if task::stopped() {
                        return Err(-6);
                    }
                    std::thread::sleep(std::time::Duration::from_millis(20));
                }
                Ok(0)
            }
            31 => {
                let path = std::env::current_exe().map_err(wrong)?;
                LEFT.set(path.to_string_lossy().into_owned().into_bytes());
                Ok(0)
            }
            32 => Ok(std::thread::available_parallelism().map_or(1, |n| n.get()) as i64),
            40..=42 => {
                let at = (n.max(0) as usize).min(b.len());
                let (key, text) = b.split_at(at);
                let mut out = vec![0; 32];
                let fine = match what {
                    40 => crypto::sha256(b, &mut out),
                    41 => crypto::hmac(key, text, &mut out),
                    _ => crypto::pbkdf2(key, text, a.parse().unwrap_or(1), &mut out),
                };
                if !fine {
                    LEFT.set(b"no such library".to_vec());
                    return Err(-7);
                }
                LEFT.set(out);
                Ok(0)
            }
            _ => unreachable!("`std::os` knows the numbers"),
        }
    }

    fn again(e: &Error) -> bool {
        matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_os_call(
        what: u32,
        a: *const u8,
        a_len: usize,
        b: *const u8,
        b_len: usize,
        n: i64,
    ) -> i64 {
        let b = if b_len == 0 { &[] } else { unsafe { std::slice::from_raw_parts(b, b_len) } };
        act(what, unsafe { text(a, a_len) }, b, n).unwrap_or_else(|e| e)
    }

    /// Moves the bytes into an empty `Vec<u8>`.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn ahom_os_take(to: *mut List) {
        // Every byte is taken as it is; nothing looks at this as text.
        let bytes = unsafe { String::from_utf8_unchecked(LEFT.take()) };
        unsafe { to.write(owned(bytes)) };
    }
}

/// What the library of the system can do. `out` has room for 32 bytes, and `false` says that it
/// did not work.
#[cfg(target_os = "macos")]
mod crypto {
    unsafe extern "C" {
        fn CC_SHA256(data: *const u8, len: u32, out: *mut u8) -> *mut u8;
        fn CCHmac(
            kind: u32,
            key: *const u8,
            key_len: usize,
            data: *const u8,
            len: usize,
            out: *mut u8,
        );
        fn CCKeyDerivationPBKDF(
            kind: u32,
            password: *const u8,
            password_len: usize,
            salt: *const u8,
            salt_len: usize,
            digest: u32,
            rounds: u32,
            out: *mut u8,
            out_len: usize,
        ) -> i32;
    }

    pub fn sha256(data: &[u8], out: &mut [u8]) -> bool {
        let Ok(len) = u32::try_from(data.len()) else { return false };
        unsafe { CC_SHA256(data.as_ptr(), len, out.as_mut_ptr()) };
        true
    }

    pub fn hmac(key: &[u8], data: &[u8], out: &mut [u8]) -> bool {
        let (k, d) = (key.as_ptr(), data.as_ptr());
        unsafe { CCHmac(2, k, key.len(), d, data.len(), out.as_mut_ptr()) };
        true
    }

    pub fn pbkdf2(password: &[u8], salt: &[u8], rounds: u32, out: &mut [u8]) -> bool {
        let (p, s) = (password.as_ptr(), salt.as_ptr());
        let (o, n) = (out.as_mut_ptr(), out.len());
        unsafe { CCKeyDerivationPBKDF(2, p, password.len(), s, salt.len(), 3, rounds, o, n) == 0 }
    }
}

#[cfg(windows)]
mod crypto {
    #[link(name = "bcrypt")]
    unsafe extern "system" {
        fn BCryptGenRandom(from: usize, out: *mut u8, len: u32, how: u32) -> i32;
        fn BCryptHash(
            kind: usize,
            key: *const u8,
            key_len: u32,
            data: *const u8,
            len: u32,
            out: *mut u8,
            out_len: u32,
        ) -> i32;
        fn BCryptDeriveKeyPBKDF2(
            kind: usize,
            password: *const u8,
            password_len: u32,
            salt: *const u8,
            salt_len: u32,
            rounds: u64,
            out: *mut u8,
            out_len: u32,
            how: u32,
        ) -> i32;
    }

    // Numbers that stand for algorithms which are always open.
    const SHA256: usize = 0x41;
    const HMAC_SHA256: usize = 0xb1;

    pub fn random(out: &mut [u8]) -> bool {
        // 2 asks for the generator of the system.
        unsafe { BCryptGenRandom(0, out.as_mut_ptr(), out.len() as u32, 2) == 0 }
    }

    fn hash(kind: usize, key: &[u8], data: &[u8], out: &mut [u8]) -> bool {
        let (Ok(k), Ok(n)) = (key.len().try_into(), data.len().try_into()) else { return false };
        let (o, len) = (out.as_mut_ptr(), out.len() as u32);
        // An address without a length would be a mistake.
        let key = if k == 0 { std::ptr::null() } else { key.as_ptr() };
        unsafe { BCryptHash(kind, key, k, data.as_ptr(), n, o, len) == 0 }
    }

    pub fn sha256(data: &[u8], out: &mut [u8]) -> bool {
        hash(SHA256, &[], data, out)
    }

    pub fn hmac(key: &[u8], data: &[u8], out: &mut [u8]) -> bool {
        // The method fills short keys up with zeros, so this is the same as none.
        hash(HMAC_SHA256, if key.is_empty() { &[0] } else { key }, data, out)
    }

    pub fn pbkdf2(password: &[u8], salt: &[u8], rounds: u32, out: &mut [u8]) -> bool {
        let (Ok(p), Ok(s)) = (password.len().try_into(), salt.len().try_into()) else {
            return false;
        };
        let (o, n) = (out.as_mut_ptr(), out.len() as u32);
        let (password, salt, rounds) = (password.as_ptr(), salt.as_ptr(), rounds as u64);
        unsafe { BCryptDeriveKeyPBKDF2(HMAC_SHA256, password, p, salt, s, rounds, o, n, 0) == 0 }
    }
}

#[cfg(not(any(target_os = "macos", windows)))]
mod crypto {
    use std::ffi::{CStr, c_char, c_int, c_void};
    use std::mem::transmute;
    use std::ptr::null_mut;

    unsafe extern "C" {
        fn dlopen(name: *const c_char, flags: c_int) -> *mut c_void;
        fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
    }

    fn find(name: &CStr) -> Option<*mut c_void> {
        [c"libcrypto.so.3", c"libcrypto.so.1.1", c"libcrypto.so"].iter().find_map(|l| {
            // 2 is `RTLD_NOW`. Opening it again gives the same library.
            let library = unsafe { dlopen(l.as_ptr(), 2) };
            let f =
                if library.is_null() { library } else { unsafe { dlsym(library, name.as_ptr()) } };
            (!f.is_null()).then_some(f)
        })
    }

    pub fn sha256(data: &[u8], out: &mut [u8]) -> bool {
        let Some(f) = find(c"SHA256") else { return false };
        type F = unsafe extern "C" fn(*const u8, usize, *mut u8) -> *mut u8;
        !unsafe { transmute::<*mut c_void, F>(f)(data.as_ptr(), data.len(), out.as_mut_ptr()) }
            .is_null()
    }

    fn digest() -> Option<*const c_void> {
        type F = unsafe extern "C" fn() -> *const c_void;
        Some(unsafe { transmute::<*mut c_void, F>(find(c"EVP_sha256")?)() })
    }

    pub fn hmac(key: &[u8], data: &[u8], out: &mut [u8]) -> bool {
        let (Some(f), Some(d)) = (find(c"HMAC"), digest()) else { return false };
        let Ok(n) = c_int::try_from(key.len()) else { return false };
        type F = unsafe extern "C" fn(
            *const c_void,
            *const u8,
            c_int,
            *const u8,
            usize,
            *mut u8,
            *mut u32,
        ) -> *mut u8;
        let f: F = unsafe { transmute(f) };
        !unsafe { f(d, key.as_ptr(), n, data.as_ptr(), data.len(), out.as_mut_ptr(), null_mut()) }
            .is_null()
    }

    pub fn pbkdf2(password: &[u8], salt: &[u8], rounds: u32, out: &mut [u8]) -> bool {
        let (Some(f), Some(d)) = (find(c"PKCS5_PBKDF2_HMAC"), digest()) else { return false };
        let (Ok(p), Ok(s), Ok(r)) =
            (password.len().try_into(), salt.len().try_into(), rounds.try_into())
        else {
            return false;
        };
        type F = unsafe extern "C" fn(
            *const u8,
            c_int,
            *const u8,
            c_int,
            c_int,
            *const c_void,
            c_int,
            *mut u8,
        ) -> c_int;
        let f: F = unsafe { transmute(f) };
        unsafe {
            f(password.as_ptr(), p, salt.as_ptr(), s, r, d, out.len() as c_int, out.as_mut_ptr())
                == 1
        }
    }
}
