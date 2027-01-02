# Ahom in an editor

`ahom lsp` is a language server. It shows errors while you type, suggests names, fields and methods,
offers fixes such as a missing `use`, shows types, comments and the parameters of a call, finds declarations and uses, gives things new
names in all files, formats, and colours. If Ahom itself makes a mistake while it checks a program, the server says so once, answers
without what is missing, and goes on with the next change.

The editors below look for `ahom` in `PATH`, and then in `~/.ahom/bin`.

## VS Code

[`editors/vscode`](../editors/vscode) is an extension. It also runs programs and tests, and has snippets. It is not in the
Marketplace yet. To build and install it from the repository, you need [Node.js](https://nodejs.org):

```sh
cd editors/vscode
npm install
npm run package
code --install-extension ahom-0.2.1.vsix
```

`npm install` downloads the client for language servers and the tool that makes the package. To work on the extension, open its folder
in VS Code and press F5 instead of the last two steps. The setting `ahom.path` says where the `ahom` command is, if it is somewhere else.

## IntelliJ IDEA, PyCharm, WebStorm and others

[`editors/intellij`](../editors/intellij) is a plugin for the IDEs of JetBrains, from version 2026.1.4 up to 2026.2. It is not in their Marketplace
yet. This builds it with a JDK and the IDE that you have, without downloads:

```sh
sh editors/intellij/build.sh "/Applications/PyCharm.app/Contents" /tmp/ahom-plugin
```

The first folder is the one of the IDE that has `lib` and `plugins` in it, and the second one must not exist yet. Then choose
**Settings | Plugins | Install Plugin from Disk**, and the file `/tmp/ahom-plugin/ahom-intellij-0.2.1.zip`. Where the `ahom` command is can be
set under **Settings | Languages & Frameworks | Ahom**.

## Helix

Put this into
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

## Tests

```sh
AHOM=$(which ahom) node editors/test/server.js
AHOM=$(which ahom) node editors/test/extension.js
AHOM=$(which ahom) TEXTMATE=FOLDER node editors/test/grammar.js examples library tests/own
node editors/intellij/templates.js --check
```

The first asks the server all that the editors need. With Ahom 0.2.1, whose server still makes some mistakes, the first and the third
need `--old`. The second checks the extension for VS Code without VS Code. The third compares the
grammar with the colours of the server; `FOLDER` has `vscode-textmate` and `vscode-oniguruma` in it, such as `node_modules` inside of VS Code.
[The plugin for JetBrains](../editors/intellij/README.md) has a check of its own, inside of a real IDE without windows.
