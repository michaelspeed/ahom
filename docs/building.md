# Building Ahom, and how it is put together

The compiler is written in Ahom, so an `ahom` makes the next one. This needs no Rust, only a linker:

```sh
AHOM=path/to/ahom sh compiler/bootstrap.sh ~/ahom     # makes ~/ahom/bin/ahom, in three rounds
```

The third round has to come out the same as the second, byte for byte.

It has to be an `ahom` that knows everything that the compiler uses, which the release 0.1.0 does not. Until there is a newer one, the compiler in Rust makes the first. It is in `crates`, and stays there as a second opinion for the tests. For that, you need [Rust](https://rustup.rs) 1.93 or newer, and a C toolchain that links native programs: `cc` on macOS and Linux, and the C++ build tools of Visual Studio on Windows. Cargo downloads [Cranelift](https://cranelift.dev), with which the compiler in Rust writes machine code.

```sh
cargo build --release
AHOM=target/release/ahom sh compiler/bootstrap.sh ~/ahom
```

## The code

| Path | Contents |
|---|---|
| [`docs/spec/`](spec/README.md) | the language specification |
| [`editors/vscode`](../editors/vscode) | extension for VS Code |
| `crates/ahom_syntax` | lexer, parser, syntax tree, error display |
| `crates/ahom_fmt` | formatter |
| `crates/ahom_check` | names, types, exhaustive matching |
| `crates/ahom_interp` | interpreter, which says what programs mean |
| `crates/ahom_native` | native code, and the runtime that is linked to it |
| `crates/ahom_verify` | proofs with Z3 |
| `crates/ahom_ui` | windows, drawing, text, clipboard and screen readers for `std::ui` |
| `crates/ahom_lsp` | language server |
| `crates/ahom` | the `ahom` command |
| `compiler` | the compiler in Ahom, which is the one that counts |
| `compiler/ui` | what `crates/ahom_ui` does, in Ahom, for macOS on ARM |
| `tests/spec/` | programs that test each rule of the specification |

The compiler in Ahom also makes programs for other systems: `ahom build PATH -o FILE --target NAME`, where the name is `arm64-macos`, `x86_64-macos`, `arm64-linux`, `x86_64-linux` or `x86_64-windows`. This needs a linker for that system, which `AHOM_LINKER` names. In `compiler/rt`, a module whose name ends with `_macos`, `_linux`, `_unix` or `_windows` is only for those systems. The tests run programs for Linux and Windows on macOS, where `linux.c` and `windows.c` in `crates/ahom/tests` take the place of the system.

Run the tests with `cargo test`. They fail if a rule marked as working has no test program.
