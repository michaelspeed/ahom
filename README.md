# Ahom

Ahom is a general-purpose programming language with Rust-like syntax. It is being built for backend services and for desktop apps that look the same on every operating system.

```rust
#[derive(Debug)]
enum Shape {
    Circle { radius: f64 },
    Rect { width: f64, height: f64 },
}

impl Shape {
    fn area(&self) -> f64 {
        match self {
            Shape::Circle { radius } => 3.14159 * radius * radius,
            Shape::Rect { width, height } => width * height,
        }
    }
}

fn main() {
    for s in [Shape::Circle { radius: 1.0 }, Shape::Rect { width: 2.0, height: 3.5 }] {
        println("{s:?} covers {s.area()}");
    }
}
```

## Status

Ahom is at an early stage, and nothing is stable yet. `ahom run` interprets a program, and `ahom build` turns it into a native one. The [plan](docs/plan.md) has eight steps, and the first five are done:

1. **Core (done):** the specification, parser, formatter, type checker and interpreter.
2. **Native and safe (done):** traits, closures, iterators, move and borrow checking, destructors, linear structs, `const fn`, constant type parameters, derives, native code, `unsafe`, C calls and a language server.
3. **Effects and tests (done):** typed failures, `defer`, services with `provide`, contracts, `ahom test`, tasks, locks, channels, and the core of the standard library.
4. **Backend (done):** the application layer, HTTP, JSON, PostgreSQL. Connections are not encrypted yet, so put a proxy in front of a service.
5. **UI (done):** windows with one look everywhere, drawn on the GPU, for macOS and Linux. Windows comes with the toolchain of step 7.
6. **Proofs:** proving contracts with the Z3 solver, so that they hold for every input.
7. **Toolchain 1.0:** packages, API checks, documentation, debugging.
8. **Self-hosting:** the compiler rewritten in Ahom.

The parser already accepts the syntax of later steps. The checker refuses it with error `E0900`, which names the step that adds it.

## Try it

You need [Rust](https://rustup.rs) 1.93 or newer, and a C toolchain, whose `cc` links native programs. Cargo downloads [Cranelift](https://cranelift.dev), which writes the machine code.

```sh
cargo build --release
target/release/ahom run examples/hello.ah
target/release/ahom build examples/hello.ah && ./hello
```

| Command | What it does |
|---|---|
| `ahom run [PATH] [-- ARGS]` | checks a program and runs it |
| `ahom build [PATH] [-o FILE]` | makes a native program |
| `ahom check [PATH]` | only checks it |
| `ahom test [PATH] [--only TEXT] [--seed N]` | runs its examples and tests, and searches for inputs that break a contract |
| `ahom fmt PATH...` | rewrites files in the standard layout |
| `ahom fmt --check PATH...` | lists the files that need it |
| `ahom lsp` | talks to an editor |

`PATH` is a source file, or a folder that holds `src/main.ah` or `main.ah`. The default is the current folder.

[`examples/`](examples) holds complete programs. [`calculator.ah`](examples/calculator.ah) is a good second one to read.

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

This gives a programmer or an AI a precise answer after each change, without tests written by hand. It is a search, not a proof: proofs come in step 6. Until then, contracts are checked each time the code runs. [`contracts.ah`](examples/contracts.ah) is a complete example.

## Standard library

It is written in Ahom, in [`crates/ahom_check/src/std`](crates/ahom_check/src/std). Everyday names such as `HashMap`, `println` and `spawn` are always there; the rest comes with `use`.

| Module | What it holds |
|---|---|
| `std::collections` | `HashMap` and `HashSet`, which keep the order of insertion |
| `std::text`, `std::list` | splitting, joining, reading numbers, sorting, searching |
| `std::io` | `Stdio` with `println`, and `Stdin` |
| `std::fs` | `Files`, `read_text`, `write_text` |
| `std::net`, `std::http` | `Net` with TCP connections, an HTTP server and client |
| `std::json` | `#[derive(ToJson, FromJson)]`, and errors that say where they are |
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

## Services

[`examples/tasks`](examples/tasks) is a service with accounts and a database. This is its main part:

```rust
provide { Db::postgres(Pool::new(&database, 10)?), Store::database } {
    store::prepare()?;
    let listener = Net::listen(&"127.0.0.1:{port}")?;
    app::run(|| http::serve(&*listener, &Limits::usual(), |r| api::answer(r)));
}
```

A handler is a function from a request to a response, so its tests call it with `Store::memory` and need neither a network nor a database. [`notes.ah`](examples/notes.ah) is a smaller service in one file.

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
- **Tasks end where they started:** the end of `scope { .. }` waits for what was spawned in it, and programs in which two tasks could change the same value do not compile. There is no `async`.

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

<img src="docs/tasks.png" alt="A list of tasks with check boxes, a field for new ones, and a filter" width="560">

This is [`examples/tasks/src/window.ah`](examples/tasks/src/window.ah), the desktop client of the service in [`examples/tasks`](examples/tasks). Both share the code in `model.ah`.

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

[`examples/appkit.ah`](examples/appkit.ah) opens a window on macOS this way, without `std::ui`.

## In an editor

`ahom lsp` is a language server. It shows errors while you type, suggests names, fields and methods,
shows types, comments and the parameters of a call, finds declarations and uses, gives things new
names in all files, formats, and colours.

For VS Code, [`editors/vscode`](editors/vscode) is an extension. Run `npm install` in it, and link the folder into
`~/.vscode/extensions`. The setting `ahom.path` says where the `ahom` command is.

For Helix, put this into
`languages.toml`:

```toml
[language-server.ahom]
command = "ahom"
args = ["lsp"]

[[language]]
name = "ahom"
scope = "source.ahom"
file-types = ["ah"]
comment-token = "//"
language-servers = ["ahom"]
```

## The code

| Path | Contents |
|---|---|
| [`docs/spec/`](docs/spec/README.md) | the language specification |
| [`editors/vscode`](editors/vscode) | extension for VS Code |
| `crates/ahom_syntax` | lexer, parser, syntax tree, error display |
| `crates/ahom_fmt` | formatter |
| `crates/ahom_check` | names, types, exhaustive matching |
| `crates/ahom_interp` | interpreter, which says what programs mean |
| `crates/ahom_native` | native code, and the runtime that is linked to it |
| `crates/ahom_ui` | windows, drawing, text, clipboard and screen readers for `std::ui` |
| `crates/ahom_lsp` | language server |
| `crates/ahom` | the `ahom` command |
| `tests/spec/` | programs that test each rule of the specification |

Run the tests with `cargo test`. They fail if a rule marked as working has no test program.

## Origins

The syntax follows [Rust](https://www.rust-lang.org). Many ideas come from [Blood](https://github.com/anomalyco/blood) and [Rattle](https://github.com/anthropics/rattle).
