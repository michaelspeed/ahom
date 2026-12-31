# Guide

The parts of Ahom, one after another. The [website](https://www.ahom-lang.org) has the same in more detail, and the [specification](spec/README.md) every rule.

## Contracts

A function can say what it needs, what it promises and what it changes:

```rust
fn withdraw(&mut self, amount: i64) -> i64
    requires amount > 0
    requires amount <= self.balance
    ensures self.balance == old(self.balance) - amount
    modifies { self.balance }
```

| Contract | Meaning |
|---|---|
| `requires e` | the caller has to make sure of `e` |
| `ensures e` | holds at the end; can use `result` and `old(..)` |
| `modifies { places }` | nothing else behind a `&mut` parameter changes |
| `decreases n` | recursion and loops come to an end |
| `invariant e` | holds for every value of a struct, or on every turn of a loop |
| `type Percent = u8 where self <= 100` | a type with a condition, checked where a value arrives |
| `example f(2) == 4` | a call and its result, checked by `ahom test` |
| `edge empty: xs.is_empty() => result == 0` | a kind of input that needs care, and what comes out for it |

Conditions can use `a ==> b`, `forall(items, |x| ..)` and `exists(items, |x| ..)`. The contract of a trait's function binds every `impl`.

A broken contract names who is at fault and shows the values:

```text
panic at bank.ah:55:5: `withdraw` requires `amount <= self.balance`; amount = 130, self.balance = 100
  required here: bank.ah:10:18
```

`ahom test` also calls functions that have contracts with made-up arguments, and reports small ones that fail. For a `midpoint` that computes `(a + b) / 2`, it finds the overflow:

```text
FAILED contract of `midpoint` with a = -2147483646, b = -3
panic at mid.ah:5:6: `+` overflows `i32`
```

This gives a programmer or an AI a precise answer after each change, without tests written by hand. It is a search, not a proof.

### Edges

An `edge` lists a case that is easy to forget. Ahom checks it in the function itself, and in every function that calls it, without tests written by hand:

```rust
fn average(xs: &[i32]) -> i32
    edge empty: xs.is_empty() => result == 0
{ .. }

fn share(xs: &[i32], of: i32) -> i32 {
    of / average(xs)
}
```

`ahom build` refuses this program, because `share` forgot the edge of `average`:

```text
error: edge `empty` breaks in share > average with xs = [], of = 0
panic at shop.ah:8:5: division by zero
```

An edge can also say how the function fails: `edge empty: s.is_empty() => fails ParseError::Empty`. `ahom test` lists the edges that it did not reach. With the solver Z3, it knows when a caller cannot reach one at all. Edges that nobody lists stay unknown. Only the compiler in Ahom has edges so far, not the one in `crates`.

### Proofs

`ahom verify` proves that functions keep their contracts and do not panic, for all arguments. It needs the solver [Z3](https://github.com/Z3Prover/z3), as `z3` on the path, next to `ahom`, or named by `AHOM_Z3`.

```text
error[E0701]: `+` may overflow `i32`
  --> mid.ah:5:6
   |
 5 |     (a + b) / 2
   |      ^^^^^
  help: it may fail with a = -2147483648, b = -1
```

With `#[verified]` on a function, a program only builds once that function is proved. `#[total]` also asks for a proof that it comes to an end. What was proved is remembered, so only changes take time.

A proof of a loop needs to know what holds on every turn. Simple facts are found without help, and an `invariant` gives the rest:

```rust
#[verified]
fn search(xs: &[i32], x: i32) -> Option<usize>
    requires forall(1..xs.len(), |i| xs[i - 1] <= xs[i])
    ensures match result {
        Some(i) => xs[i] == x,
        None => !xs.contains(&x),
    }
{
    let (mut lo, mut hi) = (0, xs.len());
    while lo < hi {
        invariant lo <= hi && hi <= xs.len();
        invariant forall(0..lo, |i| xs[i] < x);
        invariant forall(hi..xs.len(), |i| xs[i] > x);
        let mid = lo + (hi - lo) / 2;
        if xs[mid] == x {
            return Some(mid);
        }
        if xs[mid] < x { lo = mid + 1; } else { hi = mid; }
    }
    None
}
```

Proofs trust Z3, the compiler, and the loops inside of the standard library. Contracts are still checked while a program runs, even if they were proved. Raw pointers and values that hold `&mut` references inside of enums are not covered, and `ahom verify` says so where it meets them. [`contracts.ah`](../examples/contracts.ah) is a complete example.

### Tasks in every order

A bug that depends on which task is faster hides from ordinary tests. `#[every_order]` runs a test in all orders that make a difference:

```rust
#[every_order]
test "adds are not lost" {
    let n = Lock::new(0);
    scope {
        for _ in 0..2 {
            spawn(|| {
                let old = n.get();
                n.set(old + 1);
            });
        }
    }
    assert(n.get() == 2);
}
```

`ahom test` finds the order in which one of the two adds is lost, and lists its steps. It finds tasks that wait for each other forever in the same way.

## Standard library

It is written in Ahom, in [`library/std`](../library/std). Everyday names such as `HashMap`, `println` and `spawn` are always there; the rest comes with `use`.

| Module | What it holds |
|---|---|
| `std::collections` | `HashMap` and `HashSet`, which keep the order of insertion; `BTreeMap`, `BTreeSet`, `VecDeque` |
| `std::text`, `std::list` | splitting, joining, reading numbers, sorting, searching |
| `std::io` | `Stdio` with `println`, and `Stdin` |
| `std::fs`, `std::path` | `Files`, `read_text`, `write_text`, and the parts of paths |
| `std::process` | `Programs`, which runs others and talks to them |
| `std::net`, `std::http` | `Net` with TCP connections, an HTTP server and client |
| `std::json` | `#[derive(ToJson, FromJson)]` with options such as `#[json(name = "id", default)]`, and errors that say where they are |
| `std::db` | `Db` with a pool, transactions and migrations for PostgreSQL |
| `std::app`, `std::log` | orderly shutdown, settings, `Log` |
| `std::crypto` | digests, passwords, tokens; the library of the system does the work |
| `std::ui` | windows, see [below](#windows) |
| `std::time`, `std::random`, `std::env` | `Clock`, `Random`, `Env` |
| `std::sync` | tasks, `Lock`, `Shared`, channels |

A test can put a fixed or in-memory layer in the place of each service:

```rust
fn save(name: &str) needs { Files } fails { IoError } {
    write_text("names.txt", name)?;
}

test "saves the name" {
    provide { Files::memory(HashMap::new()) } {
        let text = try {
            save("Ada")?;
            read_text("names.txt")?
        };
        assert(text == Ok("Ada".to_string()));
    }
}
```

## Packages

`ahom new hello` makes a folder with a program and an `ahom.toml`, which names the packages it uses:

```toml
[package]
name = "hello"

[dependencies]
shapes = { path = "../shapes" }
codecs = { git = "https://example.com/codecs", rev = "v1.2", allow = ["unsafe"] }
```

`use shapes::Circle;` then works. `ahom.lock` keeps the exact commits, so everyone builds the same program until `ahom update`.

A package cannot use `unsafe` code, C functions or the system unless `allow` gives it the right to: `"unsafe"` or `"system"`. A function that needs files or the network says so in its header, and without `"system"` a package cannot get around that.

`ahom api` writes down what a library offers. After a change, `ahom api check` compares the library with that, and fails if programs that use it could break, unless the version says so.

## Debugging

`ahom build --debug` makes a program that `lldb` and `gdb` understand: lines, breakpoints, functions and variables with their types. In VS Code, an extension such as CodeLLDB runs it, and breakpoints can be set in `.ah` files. This does not work on Windows yet.

## Services

[`examples/tasks`](../examples/tasks) is a service with accounts and a database. This is its main part:

```rust
provide { Db::postgres(Pool::new(&database, 10)?), Store::database } {
    store::prepare()?;
    let listener = Net::listen(&"127.0.0.1:{port}")?;
    app::run(|| http::serve(&*listener, &Limits::usual(), |r| api::answer(r)));
}
```

A handler is a function from a request to a response, so its tests call it with `Store::memory` and need neither a network nor a database. [`notes.ah`](../examples/notes.ah) is a smaller service in one file.

## Modules

A `module` groups the layers of a program. It lists the modules that it builds on, what it makes, and what others get from it:

```rust
module Storage needs { Env, Net } fails { DbError } {
    provide { Db::postgres(connect()?), Store::database }
    exports { Store }
}

module App {
    imports { Storage }
    provide { Mail::smtp(settings()) }
    exports { Store, Mail }
}

provide { App? } {
    // `Store` and `Mail` are here, and `Db` is not.
}
```

Each module is made once, however many import it. A service that is missing, a circle of imports, and two imports with the same service are errors when the program is compiled. `controllers { .. }` lists types that an attribute of a package describes, such as `#[controller("/tasks")]` of a web framework. The package writes that attribute in ordinary Ahom; [rule `attr.describe`](spec/rules.md) says how.

## What differs from Rust

- **Text:** `"{name} is {age + 1}"` inserts values anywhere, not only in `println`.
- **No macros:** `println(..)`, `panic(..)` and `assert(..)` are functions.
- **Numbers never wrap silently:** overflow panics in every build, and so does an `as` between integers when the value does not fit. `wrapping_add` and `checked_add` say otherwise.
- **Services are visible:** a function that prints, or calls one that does, says so with `needs { Stdio }`. A program can have services of its own, and decides in one place what stands behind them. Files, time, random numbers, the environment and the network work the same way, so a test can run without any of them.

```rust
service Clock {
    fn now() -> i64;
}

layer Clock::fixed(time: i64) {
    fn now() -> i64 { time }
}

fn is_late(due: i64) -> bool needs { Clock } {
    Clock::now() > due
}

test "late after the due time" {
    provide { Clock::fixed(100) } {
        assert(is_late(99));
    }
}
```

- **Tasks end where they started:** the end of `scope { .. }` waits for what was spawned in it, and programs in which two tasks could change the same value do not compile. There is no `async`: any function can wait, and a task that does so needs no thread, so there can be [many thousands](async.md).

```rust
use std::sync::channel;

fn squares(n: u64) -> u64 {
    let (send, receive) = channel(16);
    scope {
        for i in 0..n {
            let send = send.clone();
            spawn(move || send.send(i * i));
        }
        drop(send);
        receive.fold(0, |sum, x| sum + x)
    }
}
```

- **Failures have types:** a header lists them with `fails`, `?` passes one on, and `catch` has to handle each. There is no error type that hides what went wrong.

```rust
fn load(path: &str) -> Config fails { ReadError, ParseError } {
    let text = read(path)?;
    parse(&text)?
}

let config = load("app.conf") catch {
    ReadError::Missing => Config::default(),
    e: ReadError => panic("cannot read: {e:?}"),
    ParseError { line } => panic("mistake in line {line}"),
};
```

- **`defer`** runs code when a block is left, and `errdefer` only when a failure leaves it.
- **Derives are ordinary code:** a trait says itself how a type gets it by `#[derive(..)]`, and the compiler checks the result like any other code.

```rust
trait ToJson {
    fn to_json(&self) -> String;

    derive {
        fn to_json(&self) -> String {
            let mut out = "{{".to_string();
            for f in fields(self) {
                if f.index > 0 {
                    out.push(',');
                }
                out.push_str("\"{f.name}\":{f.value.to_json()}");
            }
            out.push('}');
            out
        }
    }
}
```

- **Values that must be used:** a `linear struct`, such as a database transaction, has to be committed or cancelled on every way through the program.

Moves and borrows are checked at compile time, without lifetime names. A returned reference is borrowed from `self` or from the only parameter with a reference; where that is not clear, the header says it:

```rust
fn longer(a: &str, b: &str) -> &str from {a, b} {
    if a.len() > b.len() { a } else { b }
}
```

Structs can hold references too: `struct Reader { text: &str, at: usize }`.

## Windows

`std::ui` is a complete interface library, written in Ahom. A program has a state, a `view` that says what the window shows for it, and an `update` that changes it:

```rust
fn view(s: &Counter, v: &mut View<Msg>) {
    v.title("Clicked {s.count} times");
    v.row(|v| {
        v.button("Add one", Msg::Add).primary();
        v.button("Start over", Msg::Reset).disabled(s.count == 0);
    });
}

fn update(s: &mut Counter, m: Msg) {
    match m {
        Msg::Add => s.count += 1,
        Msg::Reset => s.count = 0,
    }
}

fn main() {
    ui::run(Window::new("Counter").size(320.0, 140.0), Counter { count: 0 }, view, update);
}
```

The same functions run in tests, where nothing opens:

```rust
test "clicks are counted" {
    let mut t = Tester::new(Counter { count: 0 }, view, update);
    t.click("Add one");
    assert(t.shows("Clicked 1 times"));
}
```

There are rows, columns, cards, scrolling, dialogs, forms, text fields with undo and selection, check boxes, light and dark themes, and shortcuts. Everything works with the keyboard and with screen readers. Work that takes a while, such as asking a server, runs beside the window with `ui::run_with_jobs`.

<img src="tasks.png" alt="A list of tasks with check boxes, a field for new ones, and a filter" width="560">

This is [`examples/tasks/src/window.ah`](../examples/tasks/src/window.ah), the desktop client of the service in [`examples/tasks`](../examples/tasks). Both share the code in `model.ah`.

## Calling C

Functions of C are declared in an `extern` block, and called in an `unsafe` one. They can have contracts too, so a wrong call stops with a clear message instead of doing damage:

```rust
extern "C" {
    fn labs(n: i64) -> i64
        requires n > i64::MIN
        ensures result >= 0;
}

fn main() {
    println("{unsafe { labs(-7) }}");
}
```

[`examples/appkit.ah`](../examples/appkit.ah) opens a window on macOS this way, without `std::ui`.
