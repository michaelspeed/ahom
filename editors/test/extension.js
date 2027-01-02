// Checks the parts of the VS Code extension without an editor: `vscode` and its client are stood in
// for by small objects here. AHOM has to name a real `ahom`.
const assert = require("assert");
const { execFileSync, spawnSync } = require("child_process");
const fs = require("fs");
const Module = require("module");
const os = require("os");
const path = require("path");

const ROOT = path.join(__dirname, "../vscode");
const AHOM = process.env.AHOM || "ahom";
const pack = JSON.parse(fs.readFileSync(path.join(ROOT, "package.json"), "utf8"));
const folder = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "ahom-ext-")));
const write = (name, text) => {
  const at = path.join(folder, name);
  fs.mkdirSync(path.dirname(at), { recursive: true });
  fs.writeFileSync(at, text);
  return at;
};
const ahom = (...args) => {
  const r = spawnSync(AHOM, args, { cwd: folder, encoding: "utf8" });
  return { status: r.status, text: r.stdout + r.stderr };
};
let count = 0;
const all = [];
const test = (name, f) => all.push([name, f]);

// The editor

const made = { commands: {}, tasks: [], clients: [], errors: [], settings: { path: AHOM, codeLens: true } };
const event = () => () => ({ dispose() {} });
class Uri {
  constructor(p) {
    this.scheme = "file";
    this.fsPath = p;
  }
  static file(p) {
    return new Uri(p);
  }
  static parse(p) {
    return p;
  }
}
const texts = new Map();
const documentOf = (uri) => ({
  uri,
  languageId: "ahom",
  isDirty: false,
  getText: () => texts.get(uri.fsPath) ?? fs.readFileSync(uri.fsPath, "utf8"),
  positionAt(o) {
    const before = this.getText().slice(0, o).split("\n");
    return { line: before.length - 1, character: before.at(-1).length };
  },
});
const vscode = {
  Uri,
  TaskGroup: { Build: "build", Test: "test" },
  TaskScope: { Workspace: 2 },
  LanguageStatusSeverity: { Information: 0, Error: 2 },
  ProcessExecution: class {
    constructor(process, args, options) {
      Object.assign(this, { process, args, options });
    }
  },
  Task: class {
    constructor(definition, scope, name, source, execution, matchers) {
      Object.assign(this, { definition, scope, name, source, execution, matchers });
    }
  },
  CodeLens: class {
    constructor(range, command) {
      Object.assign(this, { range, command });
    }
  },
  Range: class {
    constructor(start, end) {
      Object.assign(this, { start, end });
    }
  },
  SemanticTokens: class {
    constructor(data) {
      this.data = data;
    }
  },
  EventEmitter: class {
    event = event();
    fire() {}
    dispose() {}
  },
  window: {
    createOutputChannel: () => ({ appendLine() {}, show() {}, dispose() {} }),
    showErrorMessage: async (...m) => void made.errors.push(m),
    showInformationMessage: async (...m) => void made.errors.push(m),
  },
  languages: {
    createLanguageStatusItem: (id) => (made.status = { id, dispose() {} }),
    registerCodeLensProvider: (_, p) => ((made.lenses = p), { dispose() {} }),
  },
  commands: {
    registerCommand: (name, f) => ((made.commands[name] = f), { dispose() {} }),
    executeCommand: async () => {},
  },
  tasks: {
    registerTaskProvider: (type, p) => ((made.provider = p), { dispose() {} }),
    executeTask: async (t) => void made.tasks.push(t),
  },
  env: {},
  workspace: {
    isTrusted: true,
    workspaceFolders: [{ uri: new Uri(folder), name: "x", index: 0 }],
    textDocuments: [],
    getConfiguration: () => ({ get: (k) => made.settings[k] }),
    openTextDocument: async (uri) => documentOf(uri),
    getWorkspaceFolder: (uri) => (uri.fsPath.startsWith(folder) ? vscode.workspace.workspaceFolders[0] : undefined),
    onDidChangeConfiguration: event(),
    onDidGrantWorkspaceTrust: event(),
  },
};
const State = { Stopped: 1, Running: 2, Starting: 3 };
class LanguageClient {
  constructor(id, name, server, options) {
    Object.assign(this, { id, name, server, options, log: [] });
    made.clients.push(this);
  }
  onDidChangeState(f) {
    this.tell = f;
  }
  async start() {
    this.log.push("start");
    this.tell({ newState: State.Starting });
    this.initializeResult = { serverInfo: { version: "9.9" }, capabilities: {} };
    this.tell({ newState: State.Running });
  }
  async dispose() {
    this.log.push("dispose");
  }
}
const load = Module._load;
Module._load = (name, ...rest) =>
  name === "vscode" ? vscode : name === "vscode-languageclient/node" ? { LanguageClient, State } : load(name, ...rest);

const extension = require(path.join(ROOT, "extension.js"));
const { find } = require(path.join(ROOT, "lib/find.js"));
const { scan } = require(path.join(ROOT, "lib/scan.js"));
const { trim } = require(path.join(ROOT, "lib/colours.js"));

// The tests

test("finds the command", () => {
  const bin = write("home/.ahom/bin/ahom", "x");
  const other = write("other/ahom", "x");
  fs.chmodSync(other, 0o755);
  const home = path.join(folder, "home");
  const PATH = `relative:${path.join(folder, "nothing")}:${path.dirname(other)}`;
  assert.equal(find("ahom", { PATH }, home), other);
  assert.equal(find("ahom", { PATH: "" }, home), undefined, "a file that cannot run");
  fs.chmodSync(bin, 0o755);
  assert.equal(find("", { PATH: "" }, home), bin);
  assert.equal(find("~/.ahom/bin/ahom", {}, home), bin);
  assert.equal(find(other, {}, home), other);
  assert.equal(find("/no/ahom", { PATH }, home), undefined);
  assert.equal(find(folder, {}, home), undefined, "a folder");
});

test("finds what can be run", () => {
  const text = [
    "// fn main() {}",
    "/* /* */",
    'test "no" {} */',
    'const A: &str = "',
    'test \\"no\\" {} {f("fn x")} {{',
    '";',
    'const B: &str = r#"',
    'test "no" {}',
    '"#;',
    "const C: char = '\"';",
    'test "a {{b}} \\"q\\"" { \'x: loop {} }',
    "mod inner {",
    '    test r"raw {x}" (n: i32) {}',
    "}",
    "#[bench]",
    'test "quick" {}',
    "fn main_two() {}",
    "fn main() {}",
  ].join("\n");
  const found = scan(text).map((s) => [s.kind, s.name, text.slice(0, s.at).split("\n").length]);
  assert.deepEqual(found, [
    ["test", 'a {b} "q"', 11],
    ["test", "raw {x}", 13],
    ["test", "quick", 16],
    ["bench", "quick", 16],
    ["main", "main", 18],
  ]);
});

test("the names of tests are those that `ahom test --only` takes", () => {
  const file = write("names.ah", 'test "a {{b}} \\"q\\"" { assert(true); }\ntest r#"raw "x" {y}"# { assert(true); }\nfn main() {}\n');
  const names = scan(fs.readFileSync(file, "utf8")).filter((s) => s.kind === "test");
  assert.equal(names.length, 2);
  for (const { name } of names) assert.match(ahom("test", file, "--only", name).text, /^1 passed, 0 failed/);
});

test("leaves colours to the grammar where it knows more", () => {
  const types = ["string", "variable", "keyword"];
  const line = 'let gen = "a" + b;';
  const data = [0, 0, 3, 2, 0, 0, 4, 3, 1, 0, 0, 6, 3, 0, 0, 0, 6, 1, 1, 0, 1, 2, 1, 1, 0];
  const word = (l, at, length) => (l === 0 ? line : "  c").slice(at, at + length);
  assert.deepEqual([...trim(data, types, word)], [0, 0, 3, 2, 0, 0, 16, 1, 1, 0, 1, 2, 1, 1, 0]);
});

test("starts, and starts again", async () => {
  extension.activate({ subscriptions: [] });
  await made.commands["ahom.restartServer"]();
  assert.equal(made.clients.length, 2);
  assert.deepEqual(made.clients[0].log, ["start", "dispose"]);
  assert.deepEqual(made.clients[1].log, ["start"]);
  assert.equal(made.clients[1].server.command, AHOM);
  assert.equal(made.status.text, "Ahom 9.9");
  made.settings.path = "/no/ahom";
  await made.commands["ahom.restartServer"]();
  assert.equal(made.clients.length, 2);
  assert.match(made.errors.pop()[0], /\/no\/ahom/);
  assert.equal(made.status.text, "Ahom is not found");
  made.settings.path = AHOM;
  vscode.workspace.isTrusted = false;
  await made.commands["ahom.restartServer"]();
  assert.equal(made.clients.length, 2);
  vscode.workspace.isTrusted = true;
});

test("every command of package.json is there", () => {
  for (const { command } of pack.contributes.commands) assert(made.commands[command], command);
  const named = new Set(pack.contributes.commands.map((c) => c.command));
  for (const command of Object.keys(made.commands)) assert(named.has(command), command);
  for (const m of Object.values(pack.contributes.menus).flat()) assert(named.has(m.command));
});

const run = () => {
  const { execution } = made.tasks.pop();
  return spawnSync(execution.process, execution.args, { cwd: execution.options.cwd, encoding: "utf8" });
};

test("runs a file, a package, and one test", async () => {
  ahom("new", "app");
  const main = path.join(folder, "app/src/main.ah");
  const inner = write("app/src/util.ah", 'pub fn two() -> i32 { 2 }\ntest "two" { assert(two() == 2); }\n');
  fs.writeFileSync(main, `mod util;\n${fs.readFileSync(main, "utf8")}`);
  const alone = write("app/examples/alone.ah", 'fn main() { println("alone"); }\n');
  await made.commands["ahom.run"](new Uri(main));
  assert.deepEqual(made.tasks[0].execution.args, ["run", "app"]);
  assert.equal(run().stdout, "Hello, world!\n");
  await made.commands["ahom.run"](new Uri(alone));
  assert.equal(run().stdout, "alone\n");
  const lenses = made.lenses.provideCodeLenses(documentOf(new Uri(inner)));
  assert.equal(lenses.length, 1);
  await made.commands[lenses[0].command.command](...lenses[0].command.arguments);
  assert.equal(run().stdout, "1 passed, 0 failed\n");
});

test("offers tasks for a folder with a program, and completes those of others", () => {
  assert.equal(made.provider.provideTasks().length, 0);
  const main = write("main.ah", "fn main() {}\n");
  const offered = made.provider.provideTasks();
  assert.deepEqual(offered.map((t) => t.execution.args.join(" ")), ["run .", "build .", "check .", "test ."]);
  fs.rmSync(main);
  const definition = { type: "ahom", command: "test", path: "app", args: ["--only", "two"] };
  const whole = made.provider.resolveTask({ definition, name: "mine", scope: vscode.workspace.workspaceFolders[0] });
  assert.equal(whole.definition, definition);
  made.tasks.push(whole);
  assert.equal(run().stdout, "1 passed, 0 failed\n");
  assert.equal(made.provider.resolveTask({ definition: { type: "ahom", command: "x" } }), undefined);
});

// Does what the editor does with a matcher.
function problems(name, text) {
  const { patterns, ...one } = pack.contributes.problemPatterns.find((p) => p.name === name);
  const steps = patterns ?? [one];
  const lines = text.split("\n");
  const out = [];
  for (let i = 0; i < lines.length; i++) {
    const found = steps.map((p, k) => new RegExp(p.regexp).exec(lines[i + k] ?? ""));
    if (found.some((f) => !f)) continue;
    const r = {};
    steps.forEach((p, k) => {
      for (const [key, group] of Object.entries(p)) if (typeof group === "number") r[key] = found[k][group];
    });
    out.push(r);
  }
  return out;
}

test("the problem matchers fit what `ahom` prints", () => {
  write("bad file.ah", 'fn f() -> i32 { "a" }\n\nfn main() {\n    let x: i32 = y;\n}\n');
  const printed = ahom("check", "bad file.ah").text;
  assert.deepEqual(problems("ahom", printed), [
    { severity: "error", code: "E0201", message: "expected `i32`, found `&str`", file: "bad file.ah", line: "1", column: "17" },
    { severity: "error", code: "E0101", message: "`y` is not found", file: "bad file.ah", line: "4", column: "18" },
  ]);
  write("panic.ah", 'fn main() {\n    let v: Vec<i32> = Vec::new();\n    println("{v[v.len()]}");\n}\n\ntest "wrong" { assert(1 == 2); }\n');
  const [first] = problems("ahom-panic", ahom("run", "panic.ah").text);
  assert.deepEqual([first.file, first.line], ["panic.ah", "3"]);
  const [second] = problems("ahom-panic", ahom("test", "panic.ah").text);
  assert.deepEqual([second.file, second.line, second.message], ["panic.ah", "6", "assertion failed: 1 == 2"]);
});

// What is inserted if nobody changes anything.
function expand(body) {
  let text = [].concat(body).join("\n");
  for (;;) {
    const next = text.replace(/\$\{\d+:((?:\\.|[^{}\\$]|\{(?=\\\}))*)\}/g, "$1").replace(/\$\d+/g, "");
    if (next === text) return text.replace(/\\([$}\\])/g, "$1").replaceAll("\t", "    ");
    text = next;
  }
}

test("the snippets are programs that `ahom check` takes", () => {
  const snippets = JSON.parse(fs.readFileSync(path.join(ROOT, "snippets/ahom.json"), "utf8"));
  const s = (name) => expand(snippets[name].body);
  const MAIN = "fn main() {}\n";
  const NAME = `${s("Service")}\n${s("Layer")}\n`;
  const inside = (text, before = "") => `${before}fn main() {\n${text}\n}\n`;
  const about = {
    "Main function": "",
    Function: MAIN,
    "Function with a contract": MAIN,
    Struct: MAIN,
    Enum: MAIN,
    Trait: MAIN,
    Test: MAIN,
    "Test with made-up values": MAIN,
    Benchmark: MAIN,
    Service: MAIN,
    Generator: MAIN,
    Impl: `struct Name;\n${MAIN}`,
    "Impl of a trait": `struct Name;\ntrait Trait {}\n${MAIN}`,
    Layer: `${s("Service")}\n${MAIN}`,
    Module: `${NAME}${MAIN}`,
  };
  const whole = {
    Edge: `fn f(xs: &[i32]) -> i32\n    ${s("Edge")}\n{ 0 }\n${MAIN}`,
    "Edge that fails": `enum Problem { Empty }\nfn f(xs: &[i32]) -> i32 fails { Problem }\n    ${s("Edge that fails")}\n{ if xs.is_empty() { fail Problem::Empty; } 0 }\n${MAIN}`,
    Example: `fn name(x: i32) -> i32\n    ${s("Example")}\n{ x }\n${MAIN}`,
    Provide: inside(s("Provide"), NAME),
    Match: inside(`let x = 1;\n${s("Match")}`),
    For: inside(`let xs = [1];\n${s("For")}`),
    While: inside(s("While")),
    "If let": inside(`let value = Some(1);\n${s("If let")}`),
    Catch: inside(s("Catch"), "enum E { A }\nfn call() fails { E } { fail E::A; }\n"),
    Scope: inside(s("Scope")),
    Print: inside(`let x = 1;\n${s("Print")}`),
  };
  for (const name of Object.keys(snippets)) {
    const text = whole[name] ?? (name in about ? `${s(name)}\n${about[name]}` : undefined);
    assert(text !== undefined, `nothing checks ${name}`);
    const file = write("snippet.ah", text);
    const r = ahom("check", file);
    assert(r.status === 0, `${name}:\n${text}\n${r.text}`);
  }
});

test("the files that package.json names are there", () => {
  const names = [pack.icon, pack.main, "README.md", "CHANGELOG.md"];
  const c = pack.contributes;
  for (const l of c.languages) names.push(l.configuration, l.icon.light, l.icon.dark);
  for (const g of [...c.grammars, ...c.snippets]) names.push(g.path);
  for (const n of names) assert(fs.existsSync(path.join(ROOT, n)), n);
  const language = JSON.parse(fs.readFileSync(path.join(ROOT, "language-configuration.json"), "utf8"));
  const word = new RegExp(language.wordPattern.pattern, `${language.wordPattern.flags}g`);
  assert.deepEqual("größe r#type x_1".match(word), ["größe", "r#type", "x_1"]);
  const more = new RegExp(language.indentationRules.increaseIndentPattern);
  for (const line of ["fn f() {", "    f(", "let a = ["]) assert(more.test(line), line);
  for (const line of ["f() // {", "{}", "f()"]) assert(!more.test(line), line);
});

(async () => {
  for (const [name, f] of all) {
    try {
      await f();
      console.log(`ok   ${name}`);
      count++;
    } catch (e) {
      console.log(`FAIL ${name}\n${e.stack}`);
      process.exitCode = 1;
    }
  }
  fs.rmSync(folder, { recursive: true });
  console.log(`${count} of ${all.length} passed`);
})();
