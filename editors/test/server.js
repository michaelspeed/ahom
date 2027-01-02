// Talks to `ahom lsp` as an editor does, and checks each answer that the plugins count on.
// Run it with `AHOM=path/to/ahom node editors/test/server.js`. With `--old` it leaves out what Ahom
// 0.2.1 does wrong, which is the oldest one that the plugins work with.
const assert = require("assert");
const { spawn } = require("child_process");
const fs = require("fs");
const os = require("os");
const path = require("path");
const { pathToFileURL } = require("url");

const PROGRAM = `/// Adds one.
fn add(x: i32) -> i32
    example add(1) == 2
{
    x + 1
}

struct Shape {
    sides: i32,
}

impl Shape {
    fn corners(&self) -> i32 {
        self.sides
    }
}

fn main() {
    let shape = Shape { sides: 3 };
    let total = add(shape.sides);
    println("{total:>5} {shape.corners()}");
}

test "adds one" {
    assert(add(1) == 2);
}
`;

class Client {
  constructor(command) {
    this.child = spawn(command, ["lsp"], { stdio: ["pipe", "pipe", "inherit"] });
    this.held = Buffer.alloc(0);
    this.waiting = new Map();
    this.messages = [];
    this.listeners = [];
    this.next = 1;
    this.child.stdout.on("data", (d) => this.read(d));
    this.done = new Promise((ok) => this.child.on("exit", ok));
  }

  read(data) {
    this.held = Buffer.concat([this.held, data]);
    for (;;) {
      const end = this.held.indexOf("\r\n\r\n");
      if (end < 0) return;
      const size = Number(/Content-Length: (\d+)/i.exec(this.held.toString("utf8", 0, end))[1]);
      if (this.held.length < end + 4 + size) return;
      const m = JSON.parse(this.held.toString("utf8", end + 4, end + 4 + size));
      this.held = this.held.subarray(end + 4 + size);
      if (m.id !== undefined && this.waiting.has(m.id)) {
        this.waiting.get(m.id)(m);
        this.waiting.delete(m.id);
      } else {
        this.messages.push(m);
        this.listeners.splice(0).forEach((f) => f());
      }
    }
  }

  send(m) {
    const text = JSON.stringify({ jsonrpc: "2.0", ...m });
    this.child.stdin.write(`Content-Length: ${Buffer.byteLength(text)}\r\n\r\n${text}`);
  }

  async ask(method, params) {
    const id = this.next++;
    const answer = new Promise((ok) => this.waiting.set(id, ok));
    this.send({ id, method, params });
    return answer;
  }

  tell(method, params) {
    this.send({ method, params });
  }

  // The next diagnostics for a file. Older ones are forgotten.
  async errors(uri) {
    for (;;) {
      const at = this.messages.findIndex(
        (m) => m.method === "textDocument/publishDiagnostics" && m.params.uri === uri,
      );
      if (at >= 0) return this.messages.splice(at, 1)[0].params.diagnostics;
      await new Promise((ok) => this.listeners.push(ok));
    }
  }
}

// The position of some text, `into` characters behind its start.
function find(text, what, into = 0) {
  const at = text.indexOf(what);
  assert(at >= 0, `no ${what}`);
  const before = text.slice(0, at + into).split("\n");
  return { line: before.length - 1, character: before.at(-1).length };
}

const SHOP = `/// Keeps things.
service Store {
    fn load(key: i32) -> i32;
}

layer Store::fixed(n: i32) {
    fn load(key: i32) -> i32 { n + key }
}

struct Size { wide: i32, high: i32 }

fn main() {
    let size = Size { wide: 1, high: 2 };
    provide { Store::fixed(size.wide) } {
        let big = size.high;
        println("{big:>3} {Store::load(3)}");
    }
}

test "adds" {}
`;

// What the server does right since the version after 0.2.1. The program at `first` is open as well.
async function newer(c, folder, first, check) {
  const file = path.join(folder, "shop.ah");
  fs.writeFileSync(file, SHOP);
  const uri = pathToFileURL(file).href;
  const textDocument = { uri };
  const open = (text) =>
    c.tell("textDocument/didOpen", { textDocument: { uri, languageId: "ahom", version: 1, text } });
  const at = async (method, what, more = {}) =>
    (await c.ask(method, { textDocument, position: find(SHOP, what), ...more })).result;
  open(SHOP);
  check("no errors in a program with a service", (await c.errors(uri)).length === 0);
  const other = { textDocument: { uri: first }, position: find(PROGRAM, "add(shape") };
  const back = (await c.ask("textDocument/hover", other)).result;
  check("hover in a program that was not checked last", back && /fn add/.test(back.contents.value), back);
  const symbols = (await c.ask("textDocument/documentSymbol", { textDocument })).result.map((s) => s.name);
  check("symbols for services, layers and tests", ["Store", "Store::fixed", 'test "adds"'].every((n) => symbols.includes(n)), symbols);
  const load = await at("textDocument/definition", "load(3");
  check("definition of a function of a service", load && load.range.start.line === 2, load);
  const fixed = await at("textDocument/hover", "fixed(size");
  check("hover for a layer", fixed.contents.value.includes("layer Store::fixed(n: i32)\n"), fixed);
  const high = await at("textDocument/hover", "high: 2");
  check("hover for a field", high.contents.value.includes("\nhigh: i32\n"), high);
  const rename = await at("textDocument/rename", "big = size", { newName: "tall" });
  check("rename with a format", rename && JSON.stringify(rename).split("tall").length === 3, rename);
  const library = await at("textDocument/prepareRename", "println(");
  check("no rename for the library", library === null, library);
  c.tell("textDocument/didClose", { textDocument });
  open("fn main() {");
  check("an error in a file", (await c.errors(uri)).length > 0);
  c.tell("textDocument/didClose", { textDocument });
  check("no errors once it is closed", (await c.errors(uri)).length === 0);
}

async function main() {
  const folder = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "ahom-lsp-")));
  const file = path.join(folder, "main.ah");
  fs.writeFileSync(file, PROGRAM);
  const uri = pathToFileURL(file).href;
  const textDocument = { uri };
  const c = new Client(process.env.AHOM || "ahom");
  const limit = setTimeout(() => {
    console.error("the server did not answer in time");
    c.child.kill();
    process.exit(1);
  }, 60000);
  let count = 0;
  const check = (name, condition, shown) => {
    count++;
    console.log(`${condition ? "ok  " : "FAIL"} ${name}`);
    if (!condition) {
      console.log(JSON.stringify(shown, null, 1));
      process.exitCode = 1;
    }
  };
  const at = async (method, what, into, more = {}) =>
    (await c.ask(method, { textDocument, position: find(PROGRAM, what, into), ...more })).result;

  const start = await c.ask("initialize", { processId: process.pid, rootUri: null, capabilities: {} });
  const can = start.result.capabilities;
  if (process.argv.includes("--show")) console.log(JSON.stringify(start.result, null, 1));
  c.tell("initialized", {});
  c.tell("textDocument/didOpen", {
    textDocument: { uri, languageId: "ahom", version: 1, text: PROGRAM },
  });
  check("no errors in a good program", (await c.errors(uri)).length === 0);

  const symbols = (await c.ask("textDocument/documentSymbol", { textDocument })).result;
  check("symbols", symbols.some((s) => s.name === "main") && symbols.some((s) => s.children.length), symbols);
  const hover = await at("textDocument/hover", "add(shape", 1);
  check("hover", /fn add[^]*Adds one/.test(hover.contents.value), hover);
  const definition = await at("textDocument/definition", "add(shape", 1);
  check("definition", definition.range.start.line === 1, definition);
  const uses = await at("textDocument/references", "add(shape", 1, { context: { includeDeclaration: true } });
  check("references", uses.length === 4, uses);
  const marks = await at("textDocument/documentHighlight", "add(shape", 1);
  check("highlights", marks.length === 4, marks);
  const name = await at("textDocument/prepareRename", "add(shape", 1);
  check("prepareRename", name.end.character - name.start.character === 3, name);
  const rename = await at("textDocument/rename", "add(shape", 1, { newName: "plus" });
  check("rename", JSON.stringify(rename).split("plus").length === 5, rename);
  const signature = await at("textDocument/signatureHelp", "add(shape", 4);
  check("signatureHelp", /fn add/.test(signature.signatures[0].label), signature);
  const all = { start: { line: 0, character: 0 }, end: { line: 99, character: 0 } };
  const hints = (await c.ask("textDocument/inlayHint", { textDocument, range: all })).result;
  check("inlayHint", hints.some((h) => /i32/.test(JSON.stringify(h.label))), hints);
  const colours = (await c.ask("textDocument/semanticTokens/full", { textDocument })).result;
  const types = can.semanticTokensProvider.legend.tokenTypes;
  check("semanticTokens", colours.data.length % 5 === 0 && colours.data.length > 100 && types.length, colours);

  let version = 1;
  const change = (text) =>
    c.tell("textDocument/didChange", {
      textDocument: { uri, version: ++version },
      contentChanges: [{ text }],
    });
  const dot = PROGRAM.replace("shape.sides)", "shape.)");
  change(dot);
  const broken = await c.errors(uri);
  check("an error while typing", broken.length > 0 && broken[0].source === "ahom", broken);
  const choices = (
    await c.ask("textDocument/completion", { textDocument, position: find(dot, "shape.)", 6) })
  ).result;
  const items = choices.items || choices;
  check("completion", ["sides", "corners"].every((n) => items.some((i) => i.label === n)), items);

  const missing = PROGRAM.replace("fn main() {", "fn main() {\n    let t = read_text(\"x\");");
  change(missing);
  const errors = await c.errors(uri);
  check("the code of an error", /^E\d{4}$/.test(errors[0].code), errors);
  const actions = (
    await c.ask("textDocument/codeAction", {
      textDocument,
      range: errors[0].range,
      context: { diagnostics: errors },
    })
  ).result;
  check("codeAction", actions.some((a) => a.edit && /use std::/.test(JSON.stringify(a.edit))), actions);

  change(PROGRAM.replace("    x + 1", "  x+1"));
  await c.errors(uri);
  const edits = (
    await c.ask("textDocument/formatting", { textDocument, options: { tabSize: 4, insertSpaces: true } })
  ).result;
  check("formatting", edits.length === 1 && edits[0].newText === PROGRAM, edits);

  if (!process.argv.includes("--old")) await newer(c, folder, uri, check);

  const unknown = await c.ask("textDocument/foldingRange", { textDocument });
  check("an unknown question gets an error", unknown.error && unknown.error.code === -32601, unknown);
  await c.ask("shutdown", null);
  c.tell("exit");
  check("stops with status 0", (await c.done) === 0);
  clearTimeout(limit);
  fs.rmSync(folder, { recursive: true });
  console.log(`${count} checks`);
}

main();
