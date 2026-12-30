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

Ahom is at an early stage, and nothing is stable yet. Programs run in an interpreter. The [plan](docs/plan.md) has eight steps, and the first one is done:

1. **Core (done):** the specification, parser, formatter, type checker and interpreter.
2. **Native and safe (in progress):** traits and operators work; next are closures, iterators, borrow checking, native code, C calls.
3. **Effects and tests:** providing services, typed failures, contracts, tasks, `ahom test`.
4. **Backend:** the application layer, HTTP, JSON, PostgreSQL.
5. **UI:** one GPU-drawn interface for macOS, Windows and Linux.
6. **Proofs:** checking contracts with the Z3 solver.
7. **Toolchain 1.0:** packages, API checks, documentation, debugging.
8. **Self-hosting:** the compiler rewritten in Ahom.

The parser already accepts the syntax of later steps. The checker refuses it with error `E0900`, which names the step that adds it.

## Try it

You need [Rust](https://rustup.rs) 1.93 or newer. There are no other dependencies.

```sh
cargo build --release
target/release/ahom run examples/hello.ah
```

| Command | What it does |
|---|---|
| `ahom run [PATH]` | checks a program and runs it |
| `ahom check [PATH]` | only checks it |
| `ahom fmt PATH...` | rewrites files in the standard layout |
| `ahom fmt --check PATH...` | lists the files that need it |

`PATH` is a source file, or a folder that holds `src/main.ah` or `main.ah`. The default is the current folder.

[`examples/`](examples) holds complete programs. [`calculator.ah`](examples/calculator.ah) is a good second one to read.

## What differs from Rust

- **Text:** `"{name} is {age + 1}"` inserts values anywhere, not only in `println`.
- **No macros:** `println(..)`, `panic(..)` and `assert(..)` are functions.
- **Numbers never wrap silently:** overflow panics in every build, and so does an `as` between integers when the value does not fit. `wrapping_add` and `checked_add` say otherwise.
- **Services are visible:** a function that prints, or calls one that does, says so with `needs { Stdio }`. Files, time and network will work the same way.

Moves are only caught while running for now: using a moved value panics. Compile-time borrow checking is part of step 2.

## The code

| Path | Contents |
|---|---|
| [`docs/spec/`](docs/spec/README.md) | the language specification |
| `crates/ahom_syntax` | lexer, parser, syntax tree, error display |
| `crates/ahom_fmt` | formatter |
| `crates/ahom_check` | names, types, exhaustive matching |
| `crates/ahom_interp` | interpreter |
| `crates/ahom` | the `ahom` command |
| `tests/spec/` | programs that test each rule of the specification |

Run the tests with `cargo test`. They fail if a rule marked as working has no test program.

## Origins

The syntax follows [Rust](https://www.rust-lang.org). Many ideas come from [Blood](https://github.com/anomalyco/blood) and [Rattle](https://github.com/anthropics/rattle).
