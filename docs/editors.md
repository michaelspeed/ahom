# Ahom in an editor

`ahom lsp` is a language server. It shows errors while you type, suggests names, fields and methods,
offers fixes such as a missing `use`, shows types, comments and the parameters of a call, finds declarations and uses, gives things new
names in all files, formats, and colours. If Ahom itself makes a mistake while it checks a program, the server says so once, answers
without what is missing, and goes on with the next change.

For VS Code, [`editors/vscode`](../editors/vscode) is an extension. Run `npm install` in it, and link the folder into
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
