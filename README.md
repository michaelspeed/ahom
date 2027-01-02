<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/logo-dark.svg">
    <img src="docs/logo-light.svg" alt="Ahom" width="224" height="96">
  </picture>
</h1>

<p align="center">
  <b>A fast, native language that runs your edge cases before your users do.</b><br>
  Rust-like syntax. No lifetimes, no <code>async</code>, no macros, no hidden failures.
</p>

<p align="center">
  <a href="https://www.ahom-lang.org">Website and docs</a> ·
  <a href="docs/guide.md">Guide</a> ·
  <a href="docs/spec/README.md">Specification</a> ·
  <a href="examples">Examples</a>
</p>

---

```rust
fn average(xs: &[i32]) -> i32
    edge empty: xs.is_empty() => result == 0
{
    if xs.is_empty() {
        return 0;
    }
    xs.iter().copied().sum() / xs.len() as i32
}

fn share(xs: &[i32], of: i32) -> i32 {
    of / average(xs)
}
```

`average` handles the empty list. `share`, which somebody wrote a month later, does not. Nobody wrote a test, and still `ahom build` makes no program:

```text
error: edge `empty` breaks in share > average with xs = [], of = 0
panic at shop.ah:11:5: division by zero
```

An `edge` travels up through every function that calls it. That is what Ahom is about: **what a function promises, needs and gets wrong is part of its header, and the compiler acts on it.** A programmer gets a precise answer after each change, and so does an AI that writes the code.

## Five things that you get

### 1. Contracts that find bugs, and can be proved

```rust
fn midpoint(a: i32, b: i32) -> i32
    requires a <= b
    ensures a <= result && result <= b
{
    (a + b) / 2
}
```

`ahom test` makes up arguments and finds the bug that sat in textbooks for decades:

```text
FAILED contract of `midpoint` with a = -2147483646, b = -3
panic at mid.ah:5:6: `+` overflows `i32`
```

`ahom verify` goes further, and proves with the solver [Z3](https://github.com/Z3Prover/z3) that a contract holds for *every* input. With `#[verified]` on a function, the program only builds once that is done.

### 2. Failures and services in the header

```rust
fn sign_up(address: &str) -> i64 needs { Mail } fails { SignUpError } {
    if !address.contains("@") {
        fail SignUpError::NoAddress;
    }
    Mail::send(address, "Welcome!");
    1
}
```

This function can send mail, and can fail in the ways of `SignUpError`. It cannot touch files, the network or the clock, because it does not say so. Forget one way to fail, and the compiler names it:

```text
error[E0301]: this `catch` does not cover `SignUpError::Taken { .. }`
```

A test puts another layer behind the service. There is no mocking library and no container that looks things up while the program runs:

```rust
test "somebody signs up" {
    provide { Mail::list(Vec::new()) } {
        assert(try { sign_up("ada@example.com")? }.is_ok());
    }
}
```

### 3. Tasks by the thousand, without `async`

```rust
use std::sync::channel;

fn main() {
    let (send, receive) = channel(16);
    let sum = scope {
        for i in 0u64..10_000 {
            let send = send.clone();
            spawn(move || send.send(i * i));
        }
        drop(send);
        receive.fold(0, |sum, x| sum + x)
    };
    println("{sum}");
}
```

Any function can wait, and a task that waits [holds no thread](docs/async.md). Functions do not come in two colours. The end of `scope` waits for all of its tasks, and two tasks that change the same variable do not compile. For the races that types cannot see, `#[every_order]` runs a test in every order of its tasks that makes a difference, and lists the steps that lead to the bug.

### 4. Memory safety without lifetimes

Moves and borrows are checked as in Rust, without a garbage collector. Where it is not clear what a reference comes from, the header says it in words:

```rust
fn longer(a: &str, b: &str) -> &str from {a, b} {
    if a.len() > b.len() { a } else { b }
}
```

Numbers never wrap silently, in no kind of build.

### 5. Everything in one program

Formatter, tests, benchmarks, proofs, packages with permissions, documentation, API checks, and a language server are all in `ahom`. The library has HTTP, JSON, PostgreSQL, logging, passwords and [windows that look the same on every system](docs/guide.md#windows):

<p align="center"><img src="docs/tasks.png" alt="A list of tasks with check boxes, a field for new ones, and a filter" width="560"></p>

## How fast is it?

Ahom writes machine code itself. No C, no LLVM, and no virtual machine is involved. Milliseconds, less is better:

| Program | Ahom | Rust | C++ | Node.js | Python |
|---|--:|--:|--:|--:|--:|
| Function calls | 103 | 210 | 169 | 568 | 6438 |
| Loops over a list of bools | 61 | 72 | 45 | 530 | 2461 |
| Heap sort, one million numbers | 54 | 56 | 54 | 173 | 2271 |
| Matrix product | 36 | 39 | 31 | 94 | 2430 |
| Decimal arithmetic on structs | 68 | 64 | 72 | 114 | 5045 |
| Hash map, one million changes | 12 | 13 | 8 | 69 | 106 |
| Making and splitting strings | 26 | 28 | 14 | 64 | 76 |

These are small programs, measured with [hyperfine](https://github.com/sharkdp/hyperfine) on an Apple M4 on 1 January 2027, with the start of the program included. Ahom checks every index and every overflow in them. The Rust and C++ ones are optimized builds, in which overflow is not checked.

Checking is quick as well: `ahom check` reads the compiler and the library that it uses, 92,600 lines, in 0.43 seconds. In the editor, a change in it takes a hundredth of a second.

The compiler is written in Ahom, too. It builds itself, and what comes out builds the same bytes again.

## Try it

On macOS or Linux, this installs release 0.2.1 into `~/.ahom`:

```sh
curl -fsSL https://raw.githubusercontent.com/michaelspeed/ahom/main/install.sh | sh
```

```sh
ahom new hello
cd hello
ahom run
```

On Windows, unpack the archive from the [release page](https://github.com/michaelspeed/ahom/releases). For changes that came after the release, [build Ahom from source](docs/building.md).

| Command | What it does |
|---|---|
| `ahom new NAME [--lib]` | starts a package |
| `ahom run [PATH] [-- ARGS]` | checks a program and runs it |
| `ahom build [PATH] [-o FILE] [--debug]` | makes a native program |
| `ahom check [PATH]` | only checks it |
| `ahom test [PATH] [--only TEXT]` | runs tests and examples, and looks for inputs that break contracts and edges |
| `ahom verify [PATH] [--only TEXT]` | proves contracts |
| `ahom bench [PATH] [--only TEXT]` | measures the tests that are marked `#[bench]` |
| `ahom fmt PATH...` | rewrites files in the standard layout |
| `ahom doc [PATH]`, `ahom api [PATH]` | documents a library, and finds changes that break its users |
| `ahom update [PATH]` | looks for new versions and commits of packages |
| `ahom lsp` | talks to [your editor](docs/editors.md) |

Built from source, the same program is also `awm`, the Ahom Warehouse Manager, which the releases leave out until there is a public warehouse. `awm add shapes` uses a package by name and version, and `awm publish` offers one to others after checking that it breaks nobody. Each version is on a computer once, for all programs, and the `ahom.lock` of each program says which it uses. `AHOM_WAREHOUSE` names a folder or a server.

Good first reads are [`calculator.ah`](examples/calculator.ah), [`contracts.ah`](examples/contracts.ah), and [`examples/tasks`](examples/tasks): a service with accounts and a database, and its desktop client, which share their code.

## If you know Rust

| Rust | Ahom |
|---|---|
| `println!("{} is {}", name, age + 1)` | `println("{name} is {age + 1}")` |
| `Result<Config, Box<dyn Error>>` | `-> Config fails { ReadError, ParseError }` |
| `fn longer<'a>(a: &'a str, b: &'a str) -> &'a str` | `fn longer(a: &str, b: &str) -> &str from {a, b}` |
| `async fn`, `.await`, a runtime to choose | a plain function |
| procedural macros for `derive` | a `derive { .. }` block in the trait, in ordinary code |
| a trait and a mock for each dependency | `service`, `layer` and `provide` |
| overflow wraps in release builds | overflow panics in every build |

The [guide](docs/guide.md) goes through all of it.

## Good to know before you use it

Ahom is young, and nothing is stable yet: the next version may break your program.

- The HTTP server speaks no HTTPS. Put a proxy in front of it. Connections to PostgreSQL are not encrypted either.
- Windows on the screen are drawn without Rust only on Macs with an ARM processor. Elsewhere they need the library in `crates/ahom_ui`.
- Proofs trust Z3, the compiler, and the loops inside of the standard library. `ahom verify` says where it meets something that it does not cover.
- Edges are found by search. The ones that were not reached are listed, and the ones that nobody wrote down stay unknown.

Found something wrong? [Open an issue](https://github.com/michaelspeed/ahom/issues). A small program that shows it helps most. [How Ahom is put together](docs/building.md) is a good start for changing it.

## Origins

The syntax follows [Rust](https://www.rust-lang.org). Many ideas come from [Blood](https://github.com/anomalyco/blood) and [Rattle](https://github.com/anthropics/rattle).
