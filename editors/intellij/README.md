# Ahom for the IDEs of JetBrains

This plugin supports [Ahom](https://www.ahom-lang.org) in IntelliJ IDEA, PyCharm, WebStorm and others. It gives you:

- errors while you type, with fixes such as a missing `use`
- suggestions, types, comments, and the parameters of a call
- jumps to declarations and uses, new names in all files at once, and an outline
- the standard layout, with **Reformat Code**
- colours, also inside of `"{x:>5}"`, folding, and brackets and quotes in pairs
- icons beside `fn main` and each test, which run them
- run configurations for `run`, `build`, `check`, `test`, `bench` and `verify`
- links from errors and panics in the console to the code
- live templates such as `fnc` for a function with a contract, `edge`, `test` and `service`

## What it needs

- An IDE of version 2026.1.4 or newer, up to 2026.2, with the LSP API of JetBrains. The documentation of JetBrains names IntelliJ IDEA, WebStorm, PhpStorm, PyCharm, DataSpell, RubyMine, CLion, DataGrip, GoLand, Rider and RustRover.
- The TextMate Bundles plugin, which comes with the IDE and has to be on.
- Ahom 0.2.1 or newer.

The plugin looks for `ahom` in `PATH`, and then in `~/.ahom/bin`. If it is somewhere else, set it under **Settings | Languages & Frameworks | Ahom**. If it is missing, a line above the file says so.

The server only starts in projects that you trust. **Tools | Restart Ahom Server** starts it again. Its state is in the status bar, under "Language Services".

## Running

Click on the icon beside `fn main` or a test. A file with a `main` of its own, such as an example, runs alone, even if it is in a package.

A test is picked by its name, with `ahom test --only`. That also takes other tests whose names have the same text in them.

## Building

With an IDE that is installed and JDK 21 or newer, nothing has to be downloaded:

```sh
sh editors/intellij/build.sh "/Applications/PyCharm.app/Contents" /tmp/ahom-plugin
```

The second folder must not exist yet. The JDK has to be as new as the one of the IDE, which is 25 for 2026.2. The result is `ahom-intellij-0.2.1.zip` in that folder. Install it with **Settings | Plugins | Install Plugin from Disk**.

`build.gradle.kts` is for the usual build with Gradle 9, which downloads an IDE: `gradle buildPlugin`, `gradle verifyPlugin` and `gradle runIde`.

## Checking

`check/run.py` starts an IDE without windows and with settings of its own, opens a project, and looks at each part of the plugin:

```sh
python3 editors/intellij/check/run.py "/Applications/PyCharm.app/Contents" /tmp/ahom-plugin/ahom "$(which ahom)" /tmp/ahom-check examples/*.ah
```

The colours come from the grammar of the [extension for VS Code](../vscode), and the live templates from its snippets. After a change of the snippets, run `node editors/intellij/templates.js`.
