// Checks the grammar: first with small samples, then against the colours of `ahom lsp` for all files
// in the folders that are named. It needs `vscode-textmate` and `vscode-oniguruma`, from
// `node_modules`, or from the folder in TEXTMATE, such as the `node_modules` inside of VS Code.
// With `--old`, what the server of Ahom 0.2.1 takes for something else is no mistake.
// Run it with `AHOM=path/to/ahom TEXTMATE=folder node editors/test/grammar.js examples library`.
const fs = require("fs");
const path = require("path");
const { spawn } = require("child_process");
const { pathToFileURL } = require("url");

const from = (name) => require(process.env.TEXTMATE ? path.join(process.env.TEXTMATE, name) : name);
const onig = from("vscode-oniguruma");
const { Registry, parseRawGrammar, INITIAL } = from("vscode-textmate");

const GRAMMAR = path.join(__dirname, "../vscode/syntaxes/ahom.tmLanguage.json");

// A line, and for some of its parts a piece of the scope that they need. `-` means an ordinary name.
const SAMPLES = [
  ['println("a {x:>5} {{b}} {y.z:?}");', [["x", "embedded"], [":>5", "format"], ["{{", "escape"], ["b", "string"], [":?", "format"]]],
  ['"{if a { "q" } else { m::<u8>() }:02x} end"', [["if", "keyword"], ["q", "string.quoted"], [":02x", "format"], [" end", "string"]]],
  ['"{f(|a: i32| a)}\\n\\u{41}\\x7f" + 1', [["i32", "support.type"], ["\\n", "escape"], ["\\u{41}", "escape"], ["\\x7f", "escape"], ["1", "numeric"]]],
  ['"{a::b}" + 1', [["::", "path"], ["1", "numeric"]]],
  ['"{{{x}}}" + 2', [["{{", "escape"], ["x", "embedded"], ["2", "numeric"]]],
  ['r#"a "b" {c}"# + 1', [["c", "raw"], ["1", "numeric"]]],
  ["b'a' + b\"x\\xff\" + 'b' + '\\'' + 1", [["b'a'", "char"], ["\\xff", "escape"], ["'b'", "char"], ["1", "numeric"]]],
  ["'outer: loop { break 'outer; }", [["'outer", "label"], ["loop", "control"], ["break", "control"]]],
  ["/* a /* b */ c */ let", [[" c ", "comment"], ["let", "storage"]]],
  ["/// docs", [["/// docs", "documentation"]]],
  ["gen fn evens(limit: i32) -> i32 {", [["gen", "modifier"], ["fn", "storage"], ["evens", "entity.name.function"]]],
  ["let g = gen move { yield n; };", [["gen", "control"], ["yield", "control"]]],
  ["let gen = 1; let yield = gen; f(gen)", [["gen", "-"], ["yield", "-"]]],
  ["if x is Some(1..=3) && y {", [["is", "operator.word"], ["..=", "range"]]],
  ["let is = a; f(is)", [["is", "-"]]],
  ["    edge empty: xs.is_empty() => result == 0", [["edge", "contract"], ["empty", "label"]]],
  ["    edge gone provide { S::m() }: id == 7 => fails Missing(_)", [["edge", "contract"], ["provide", "control"], ["fails", "effect"]]],
  ["let edge = 1; edge + edge.x", [["edge", "-"]]],
  ["    requires (a) > 0", [["requires", "contract"]]],
  ["    ensures old(x) == result", [["ensures", "contract"], ["old", "support.function"]]],
  ["    modifies { self.a } decreases n example f(1) == 2", [["modifies", "contract"], ["decreases", "contract"], ["example", "contract"]]],
  ["fn f() needs { Net } fails { E } {", [["needs", "effect"], ["fails", "effect"]]],
  ["fn f(a: &str) -> &str from a {", [["from", "origin"]]],
  ["fn f(a: &str, b: &str) -> Vec<&str> from { a, b } {", [["from", "origin"]]],
  ["if i > from {", [["from", "-"]]],
  ["layer Count::from(mut n: i64) {", [["layer", "storage"], ["Count", "entity.name.type"], ["from", "entity.name.function"]]],
  ["pub service Clock {", [["service", "storage"], ["Clock", "entity.name.type"]]],
  ["let service = layer(module);", [["service", "-"], ["layer", "function"], ["module", "-"]]],
  ["module App { imports { A } exports { B } controllers { C } }", [["module", "storage"], ["imports", "module"], ["exports", "module"], ["controllers", "module"]]],
  ["attribute table(prefix: &str) -> Table {", [["attribute", "storage"], ["table", "entity.name.function"]]],
  ["linear struct File(i32);", [["linear", "modifier"], ["struct", "storage"], ["File", "entity.name.type"]]],
  ['test "adds {{" (n: i32) {', [["test", "storage"], ["adds ", "string"], ["{{", "escape"]]],
  ["test(1)", [["test", "function"]]],
  ['#[derive(Debug)] #[get("/")]', [["derive", "attribute-name"], ["Debug", "entity.name.type"], ["/", "string"]]],
  ["    invariant self.n > 0,", [["invariant", "contract"]]],
  ["if !invariant || invariant != a && example && b - requires {", [["invariant", "-"], ["example", "-"], ["requires", "-"]]],
  ["    requires *a > 0 ensures !b decreases -c", [["requires", "contract"], ["ensures", "contract"], ["decreases", "contract"]]],
  ["for n in &needs { let Some(service) = service else { } }", [["needs", "-"], ["service", "-"]]],
  ["invariant: 1", [["invariant", "-"]]],
  ["0xff_u8 1_000i64 1.5e-3f32 0b1 x.0 1..2", [["0xff_", "numeric"], ["1_000", "numeric"], ["1.5e-3", "numeric"], ["..", "range"]]],
  ["r#type + 1", [["r#type", "-"]]],
  ["let größe: Größe = MAX_SIZE;", [["größe", "-"], ["Größe", "entity.name.type"], ["MAX_SIZE", "constant"]]],
];

async function load() {
  const wasm = process.env.TEXTMATE
    ? path.join(process.env.TEXTMATE, "vscode-oniguruma/release/onig.wasm")
    : require.resolve("vscode-oniguruma/release/onig.wasm");
  await onig.loadWASM(fs.readFileSync(wasm).buffer);
  const registry = new Registry({
    onigLib: Promise.resolve({
      createOnigScanner: (all) => new onig.OnigScanner(all),
      createOnigString: (s) => new onig.OnigString(s),
    }),
    loadGrammar: async () => parseRawGrammar(fs.readFileSync(GRAMMAR, "utf8"), GRAMMAR),
  });
  return registry.loadGrammar("source.ahom");
}

// The scopes of each character, line by line.
function scopes(grammar, text) {
  let stack = INITIAL;
  return text.split("\n").map((line) => {
    const r = grammar.tokenizeLine(line, stack);
    stack = r.ruleStack;
    return r.tokens;
  });
}

const at = (tokens, column) => tokens.find((t) => t.startIndex <= column && column < t.endIndex);

// What the last scopes say, in the words of the server. Only for what both have to agree on.
function kind(scopes) {
  for (const s of scopes.slice().reverse()) {
    if (/^(meta\.embedded|meta\.interpolation)/.test(s)) return "code";
    if (/^(punctuation\.(section|definition\.attribute))/.test(s)) return "code";
    if (/^constant\.other\.format/.test(s)) return "format";
    if (/^(string|constant\.character)/.test(s)) return "string";
    if (/^comment/.test(s)) return "comment";
    if (/^constant\.numeric/.test(s)) return "number";
    if (/^(keyword\.(control|other)|keyword\.operator\.word|storage|constant\.language|variable\.language)/.test(s)) return "keyword";
    if (/^(entity|support|variable|constant)/.test(s)) return "name";
  }
  return "code";
}

function samples(grammar) {
  let bad = 0;
  for (const [line, parts] of SAMPLES) {
    const tokens = scopes(grammar, line)[0];
    let from = 0;
    for (const [part, scope] of parts) {
      const column = line.indexOf(part, scope === "-" ? 0 : from);
      if (column < 0) throw new Error(`no ${part} in ${line}`);
      if (scope !== "-") from = column + part.length;
      const found = at(tokens, column).scopes;
      const fits =
        scope === "-"
          ? found.at(-1) === "variable.other.ahom"
          : found.slice(1).some((s) => s.includes(scope)) && at(tokens, column + part.length - 1).scopes.slice(1).some((s) => s.includes(scope));
      if (!fits) {
        bad++;
        console.log(`FAIL ${line}\n  ${part} is no ${scope}: ${found.join(" ")}`);
      }
    }
  }
  console.log(`${SAMPLES.length} samples, ${bad} mistakes`);
  return bad;
}

function files(at) {
  if (!fs.statSync(at).isDirectory()) return at.endsWith(".ah") ? [at] : [];
  return fs.readdirSync(at).sort().flatMap((n) => files(path.join(at, n)));
}

// The semantic colours of all files, from one server.
function colours(all, each) {
  return new Promise((done) => {
    const child = spawn(process.env.AHOM || "ahom", ["lsp"], { stdio: ["pipe", "pipe", "inherit"] });
    const send = (m) => {
      const text = JSON.stringify({ jsonrpc: "2.0", ...m });
      child.stdin.write(`Content-Length: ${Buffer.byteLength(text)}\r\n\r\n${text}`);
    };
    let held = Buffer.alloc(0);
    let types;
    let next = -1;
    const go = () => {
      next++;
      if (next > 0) {
        const uri = pathToFileURL(path.resolve(all[next - 1])).href;
        send({ method: "textDocument/didClose", params: { textDocument: { uri } } });
      }
      if (next === all.length) {
        child.kill();
        return done();
      }
      const uri = pathToFileURL(path.resolve(all[next])).href;
      const text = fs.readFileSync(all[next], "utf8");
      send({ method: "textDocument/didOpen", params: { textDocument: { uri, languageId: "ahom", version: 1, text } } });
      send({ id: next + 1, method: "textDocument/semanticTokens/full", params: { textDocument: { uri } } });
    };
    child.stdout.on("data", (d) => {
      held = Buffer.concat([held, d]);
      for (;;) {
        const end = held.indexOf("\r\n\r\n");
        if (end < 0) return;
        const size = Number(/Content-Length: (\d+)/i.exec(held.toString("utf8", 0, end))[1]);
        if (held.length < end + 4 + size) return;
        const m = JSON.parse(held.toString("utf8", end + 4, end + 4 + size));
        held = held.subarray(end + 4 + size);
        if (m.id === undefined) continue;
        if (m.id === 0) types = m.result.capabilities.semanticTokensProvider.legend.tokenTypes;
        else each(all[next], m.result && m.result.data, types);
        go();
      }
    });
    send({ id: 0, method: "initialize", params: { capabilities: {} } });
  });
}

async function main() {
  const old = process.argv.includes("--old");
  const grammar = await load();
  let bad = samples(grammar);
  const all = process.argv.slice(2).filter((a) => a !== "--old").flatMap(files);
  if (all.length > 0) {
    let [compared, without, slowest] = [0, 0, 0];
    await colours(all, (file, data, types) => {
      if (!data) return without++;
      const text = fs.readFileSync(file, "utf8");
      const began = performance.now();
      const lines = scopes(grammar, text);
      slowest = Math.max(slowest, (performance.now() - began) / lines.length);
      let [line, column] = [0, 0];
      for (let i = 0; i < data.length; i += 5) {
        line += data[i];
        column = data[i] > 0 ? data[i + 1] : column + data[i + 1];
        const type = types[data[i + 3]];
        const want = ["keyword", "string", "number", "comment"].includes(type) ? type : "name";
        // The middle of a string can be a brace or a format that only the grammar knows.
        const token = at(lines[line], column);
        if (!token) continue;
        const got = kind(token.scopes);
        compared++;
        const word = lines[line] && text.split("\n")[line].slice(column, column + data[i + 2]);
        const fits =
          got === want ||
          // The old server takes these for names, and `b'x'` for a number.
          (old && want === "name" && ["gen", "yield", "is", "from"].includes(word)) ||
          (old && want === "number" && word.startsWith("b'")) ||
          // It takes these for keywords in `derive::x`, `mod linear` and `service else`.
          (old && want === "keyword" && got === "name" && /^(::|;| else)/.test(text.split("\n")[line].slice(column + word.length))) ||
          (want === "name" && got === "code") ||
          (want === "string" && ["code", "format"].includes(got) && token.scopes.some((s) => s.startsWith("string")));
        if (!fits && bad++ < 40) {
          const shown = text.split("\n")[line];
          console.log(`${file}:${line + 1}:${column + 1}: ${want} is ${got} here\n  ${shown.trim()}`);
        }
      }
    });
    console.log(`${all.length - without} files, ${compared} parts compared, ${bad} mistakes, at most ${slowest.toFixed(2)} ms a line`);
    if (without) console.log(`${without} files without colours from the server`);
  }
  process.exitCode = bad ? 1 : 0;
}

main();
