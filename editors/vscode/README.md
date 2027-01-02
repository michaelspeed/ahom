# Ahom for VS Code

[Ahom](https://www.ahom-lang.org) is a fast, native language with syntax like that of Rust. This extension gives you:

- errors while you type, with fixes such as a missing `use`
- suggestions for names, fields and methods, and the parameters of a call
- types, comments and headers when you point at a name, and types in the text where you left them out
- jumps to declarations and uses, new names in all files at once, and an outline
- the standard layout, with **Format Document**
- colours, also inside of `"{x:>5}"`, and in `ahom` blocks of Markdown
- **Run** above `fn main`, **Run test** above each test, and **Measure** above each `#[bench]`
- snippets such as `fnc` for a function with a contract, `edge`, `test` and `service`

## Start

1. Install Ahom, as the [website](https://www.ahom-lang.org) shows.
2. Open a file that ends in `.ah`.

The extension looks for `ahom` in `PATH`, and then in `~/.ahom/bin`. If it is somewhere else, set `ahom.path`.
It works with Ahom 0.2.1 and newer.

## Commands

All of them are in the command palette under "Ahom". The first four are also behind the arrow at the top right of a file.

| Command | What it does |
|---|---|
| Run, Build, Check, Test | calls `ahom` on the package of the file that is open |
| Prove Contracts | calls `ahom verify`, which needs the solver Z3 |
| Restart Server | starts the language server again |
| Show Output | shows what the server said |

A file with a `main` of its own, such as an example, runs alone, even if it is in a package.

"Run test" picks tests by their names, with `ahom test --only`. That also takes other tests whose names have the same text in them.

## Tasks

If the folder that is open is a package, its tasks are in **Terminal > Run Task**. Others can go into `tasks.json`:

```json
{
  "type": "ahom",
  "command": "test",
  "path": "server",
  "args": ["--only", "login"]
}
```

`command` is one of `run`, `build`, `check`, `test`, `bench` and `verify`. Errors and panics go to the list of problems. For a task of another kind that calls `ahom`, use `"problemMatcher": ["$ahom", "$ahom-panic"]`.

## Settings

| Setting | Meaning |
|---|---|
| `ahom.path` | the `ahom` command to use |
| `ahom.codeLens` | whether to show what can be run above `fn main` and tests |
| `ahom.trace.server` | whether to write down what the editor and the server say |

To format each time you save, put this into your settings:

```json
"[ahom]": { "editor.formatOnSave": true }
```

## Debugging

Build with `ahom build --debug`, and run the program with an extension such as CodeLLDB. Breakpoints can be set in `.ah` files. This does not work on Windows yet.

## Trust

In a folder that you do not trust, only colours and snippets work. The server starts once you trust the folder.

## Problems

If something is wrong, look at **Ahom: Show Output** first. You can [open an issue](https://github.com/michaelspeed/ahom/issues).
