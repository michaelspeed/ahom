# Ahom: a complete Rust-like programming language, with its own app platform

**Goal:** a full general-purpose language with its own spec, compiler, standard library and tools. Backends and cross-OS UI are its first uses, on one application API that can grow for years the way .NET has. Blood supplies the workflow ideas, Rattle the contracts.

```rust
fn draw(s: &Counter, v: &mut View<Msg>) {
    v.column(|v| {
        v.text("Clicked {s.count} times");
        v.button("Add one", Msg::Add);
    });
}

fn update(s: &mut Counter, msg: Msg) needs { Store } fails { IoError }
    ensures s.count >= old(s.count)
{
    match msg { Msg::Add => { s.count += 1; Store::save("count", s.count)?; } }
}
```

## The whole language
- **Types:** all integer and float sizes, `bool`, `char`, `str`/`String`, tuples, arrays, slices, structs, enums, refined types (`type Percent = u8 where self <= 100`).
- **Abstraction:** modules and visibility, generics, traits with associated types, `dyn` traits, closures, iterators, operator traits, constants and compile-time evaluation.
- **Memory:** moves, borrows with inferred lifetimes, destructors, `Box`, shared pointers, arenas, opt-in `linear struct`. No garbage collector.
- **Effects and errors:** `needs`, `provide`, `fails`, `?`, `defer`. Panics abort.
- **Concurrency:** scoped tasks, `race`, timeouts, channels, locks, atomics, with data races rejected at compile time. No `async`/`await` split.
- **Correctness:** `requires`, `ensures`, `modifies`, `invariant`, `decreases`, `example`, `forall`, `exists`, `ghost`, `#[total]`, `#[verified]`.
- **Code generation:** `#[derive]` and typed compile-time functions instead of Rust's text-like macros.
- **Low level:** `unsafe`, raw pointers, C calls in both directions, memory layout control, SIMD.
- **One `ahom` command:** new, run, build, check, test, verify, fmt, lint, doc, bench, package manager, language server, debugger support.

## The layers (each uses only those below it)
- **Language:** everything above. It never depends on `app`, `http` or `ui`, so any kind of program can be written without them.
- **`std`:** collections, text, files, time, tasks and network, with every OS service behind `needs`.
- **`app`:** the shared structure for servers and UI apps: lifecycle, configuration, logging, storage, background work and shutdown. `provide` does the job of .NET's dependency injection, checked at compile time.
- **`http` and `ui`:** two hosts on top of `app`, so a service and a desktop app can share models, logic and tests.

## Main choices
- **UI is drawn by us on the GPU**, as in Blood and Flutter, not mapped to each system's widgets. This gives the same look everywhere; menus, dialogs, text input and screen readers still go through the OS.
- **UI host reuses Rust libraries** behind a small C interface: `winit` (windows), `wgpu` (GPU), `parley` (text) and `AccessKit` (screen readers). Blood maintains separate native hosts per OS, and its `ui` is over 80k lines before that native code.
- **Evolving safely:** a public API file is checked in for each package. `ahom api check` fails on accidental breaks, editions handle syntax changes, and `ahom fix` migrates code.
- **Proofs:** Z3 proves contracts. Unproved ones become runtime checks, or compile errors under `#[verified]`. We trust Z3, our front end and our backend.
- **Compiler:** written in Rust, with a mid-level IR, an interpreter for repeatable tests, Cranelift for dev builds and Clang for release builds.

## Build order (each step ends with a working program and tests)
1. **Core:** full grammar and written spec for the whole language, then parser, formatter, modules, types, `match`, clear error messages, interpreter, `ahom run`. Every spec rule gets a test that must pass or must be rejected.
2. **Native and safe:** generics, traits, closures, iterators, compile-time evaluation, derives, borrow checks, `unsafe`, Cranelift, C calls. Ends with a throwaway counter window on this Mac, to test the UI design early.
3. **Effects and tests:** `needs`, `provide`, `fails`, runtime contracts, tasks, channels and locks, the core of `std`, `ahom test` with in-memory services, shrinking and replay.
4. **Backend:** `app`, `http`, JSON, a PostgreSQL client, Linux builds. Ends with a small real service.
5. **UI:** layout, text fields, lists, theming, keyboard, accessibility and headless UI tests, on macOS, then Windows and Linux. Ends with a desktop client for step 4's service.
6. **Proofs:** `ahom verify` for integers, structs, loops, borrows and sequences, plus the model checker.
7. **Toolchain 1.0:** API checks, editions, packages with permissions, docs, debugger support, benchmarks, installers, Windows. A basic language server ships from step 2. Incremental checks were planned here too, but checking the largest example from nothing takes a tenth of a second, so they wait until a program needs them.
8. **Self-hosting:** rewrite the compiler in Ahom, and require it to rebuild itself with identical output.

**Later:** iOS, Android, web UI. **Not planned:** machine-code proofs, our own proof assistant, our own cryptography (we wrap an audited library).
**Main risks:** UI and compiler are each large projects, so step 5 starts with few controls done well. A wrong proof encoding could accept bad code, so bounds and overflow checks stay on even when proved until heavily fuzzed.
**This Mac:** only 7.6 GB of disk was free, so space must be cleared before step 2. Z3 is needed only at step 6.

## Settled and assumed
- **Settled by you:** a whole programming language, backends plus uniform UI across systems, solver-based proofs, the name Ahom.
- **Assumed, correct me if wrong:** desktop comes before phones, and "uniform" means the same look on every OS.
