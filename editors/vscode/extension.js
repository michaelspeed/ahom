const path = require("path");
const vscode = require("vscode");
const { LanguageClient, State } = require("vscode-languageclient/node");
const { find } = require("./lib/find");
const { scan } = require("./lib/scan");
const { trim } = require("./lib/colours");
const { first, packageOf, targetOf } = require("./lib/target");

const WEBSITE = "https://www.ahom-lang.org";
const SELECTOR = [{ scheme: "file", language: "ahom" }];
/// The commands that a task can have, and the groups that they belong to.
const COMMANDS = {
  run: undefined,
  build: vscode.TaskGroup.Build,
  check: vscode.TaskGroup.Build,
  test: vscode.TaskGroup.Test,
  bench: undefined,
  verify: undefined,
};
const MATCHERS = ["$ahom", "$ahom-panic"];

let client;
/// Starts and stops follow each other, even if somebody asks for the next one early.
let turn = Promise.resolve();
let status;
let output;

const settings = () => vscode.workspace.getConfiguration("ahom");

// The server

function show(text, detail, severity = vscode.LanguageStatusSeverity.Information, busy = false) {
  status.text = text;
  status.detail = detail;
  status.severity = severity;
  status.busy = busy;
}

async function missing() {
  const given = settings().get("path");
  show("Ahom is not found", "The setting `ahom.path` says where it is", vscode.LanguageStatusSeverity.Error);
  const plain = !given || given === "ahom";
  const text = plain
    ? "The command `ahom` is neither in PATH nor in ~/.ahom/bin. Install Ahom, or say in the settings where it is."
    : `The setting \`ahom.path\` names \`${given}\`, which is no program.`;
  const answer = await vscode.window.showErrorMessage(text, "Open Settings", "Get Ahom");
  if (answer === "Open Settings") {
    await vscode.commands.executeCommand("workbench.action.openSettings", "ahom.path");
  } else if (answer === "Get Ahom") {
    await vscode.env.openExternal(vscode.Uri.parse(WEBSITE));
  }
}

function colours(document, token, next) {
  return Promise.resolve(next(document, token)).then((answer) => {
    const types = client?.initializeResult?.capabilities.semanticTokensProvider?.legend.tokenTypes;
    if (!answer?.data || !types) return answer;
    const word = (line, at, length) =>
      line < document.lineCount ? document.lineAt(line).text.slice(at, at + length) : "";
    return new vscode.SemanticTokens(trim(answer.data, types, word), answer.resultId);
  });
}

async function start() {
  // The server reads the packages that a program names, which asks for some trust.
  if (!vscode.workspace.isTrusted) {
    return show("Ahom waits", "The server starts once this folder is trusted");
  }
  const command = find(settings().get("path"));
  if (!command) {
    missing();
    return;
  }
  const server = { command, args: ["lsp"] };
  const made = new LanguageClient("ahom", "Ahom", server, {
    documentSelector: SELECTOR,
    outputChannel: output,
    middleware: { provideDocumentSemanticTokens: colours },
  });
  client = made;
  made.onDidChangeState(({ newState }) => {
    if (client !== made) return;
    if (newState === State.Starting) {
      show("Ahom starts", command, undefined, true);
    } else if (newState === State.Running) {
      const version = made.initializeResult?.serverInfo?.version;
      show(version ? `Ahom ${version}` : "Ahom", command);
    } else {
      show("Ahom has stopped", "See the output for more", vscode.LanguageStatusSeverity.Error);
    }
  });
  try {
    await made.start();
  } catch (e) {
    output.appendLine(`The server did not start: ${e?.message ?? e}`);
    show("Ahom did not start", "See the output for more", vscode.LanguageStatusSeverity.Error);
  }
}

async function stop() {
  const old = client;
  client = undefined;
  if (!old) return;
  try {
    await old.dispose();
  } catch {
    // It had stopped already, or never started.
  }
}

function restart() {
  turn = turn.then(stop).then(start);
  return turn;
}

// Tasks

/// Where a task runs, and how `ahom` is told about the place. Short paths are easier to read.
function placed(target, folder) {
  const within = folder && path.relative(folder.uri.fsPath, target);
  if (within === undefined || within.startsWith("..") || path.isAbsolute(within)) {
    return { cwd: path.extname(target) === ".ah" ? path.dirname(target) : target, at: target };
  }
  return { cwd: folder.uri.fsPath, at: within || "." };
}

function task(definition, folder, command) {
  const base = folder?.uri.fsPath;
  const given = definition.path || ".";
  const { cwd, at } = placed(base ? path.resolve(base, given) : given, folder);
  const args = [definition.command, at, ...(definition.args ?? [])];
  const made = new vscode.Task(
    definition,
    folder ?? vscode.TaskScope.Workspace,
    at === "." ? definition.command : `${definition.command} ${at}`,
    "ahom",
    new vscode.ProcessExecution(command, args, { cwd }),
    MATCHERS,
  );
  made.group = COMMANDS[definition.command];
  made.presentationOptions = { clear: true };
  return made;
}

const tasks = {
  provideTasks() {
    const command = find(settings().get("path"));
    if (!command) return [];
    return (vscode.workspace.workspaceFolders ?? [])
      .filter((f) => f.uri.scheme === "file" && first(f.uri.fsPath))
      .flatMap((f) =>
        ["run", "build", "check", "test"].map((c) => task({ type: "ahom", command: c }, f, command)),
      );
  },

  resolveTask(given) {
    const { definition, scope } = given;
    const command = find(settings().get("path"));
    if (!command || !(definition.command in COMMANDS)) return undefined;
    const folder = typeof scope === "object" ? scope : vscode.workspace.workspaceFolders?.[0];
    const made = task(definition, folder, command);
    // The editor only takes the answer if it has the same definition.
    return new vscode.Task(definition, scope ?? vscode.TaskScope.Workspace, given.name, "ahom", made.execution, MATCHERS);
  },
};

/// Runs a command of `ahom` on the program that a file belongs to.
async function launch(name, uri, args = []) {
  const command = find(settings().get("path"));
  if (!command) return missing();
  const at = uri instanceof vscode.Uri ? uri : vscode.window.activeTextEditor?.document.uri;
  let target;
  if (at?.scheme === "file" && at.fsPath.endsWith(".ah")) {
    const document = await vscode.workspace.openTextDocument(at);
    target = targetOf(at.fsPath, document.getText());
  } else {
    const file = at?.scheme === "file" ? at.fsPath : undefined;
    const open = (vscode.workspace.workspaceFolders ?? []).map((f) => f.uri.fsPath).find(first);
    target = (file && packageOf(file)) || open;
  }
  if (!target) {
    vscode.window.showInformationMessage("Open a file of Ahom first, so that it is clear what is meant.");
    return;
  }
  const changed = vscode.workspace.textDocuments.filter((d) => d.languageId === "ahom" && d.isDirty && !d.isUntitled);
  await Promise.all(changed.map((d) => d.save()));
  const folder = vscode.workspace.getWorkspaceFolder(vscode.Uri.file(target));
  const definition = { type: "ahom", command: name, path: target };
  if (args.length) definition.args = args;
  await vscode.tasks.executeTask(task(definition, folder, command));
}

// What stands above `fn main` and tests

const LENSES = {
  main: ({ uri }) => ({ title: "$(play) Run", command: "ahom.run", arguments: [uri] }),
  test: ({ uri }, name) => ({ title: "$(play) Run test", command: "ahom.runTest", arguments: [uri, name] }),
  bench: ({ uri }, name) => ({ title: "$(watch) Measure", command: "ahom.runBench", arguments: [uri, name] }),
};

function lenses() {
  const changed = new vscode.EventEmitter();
  return {
    changed,
    onDidChangeCodeLenses: changed.event,
    provideCodeLenses(document) {
      if (!vscode.workspace.isTrusted || !settings().get("codeLens")) return [];
      return scan(document.getText()).map(({ kind, at, name }) => {
        const place = document.positionAt(at);
        return new vscode.CodeLens(new vscode.Range(place, place), LENSES[kind](document, name));
      });
    },
  };
}

function activate(context) {
  output = vscode.window.createOutputChannel("Ahom");
  status = vscode.languages.createLanguageStatusItem("ahom.server", SELECTOR);
  status.name = "Ahom";
  status.command = { title: "Restart", command: "ahom.restartServer" };
  const above = lenses();
  const command = (name, f) => vscode.commands.registerCommand(name, f);
  context.subscriptions.push(
    output,
    status,
    above.changed,
    command("ahom.run", (uri) => launch("run", uri)),
    command("ahom.build", (uri) => launch("build", uri)),
    command("ahom.check", (uri) => launch("check", uri)),
    command("ahom.test", (uri) => launch("test", uri)),
    command("ahom.verify", (uri) => launch("verify", uri)),
    command("ahom.runTest", (uri, name) => launch("test", uri, ["--only", name])),
    command("ahom.runBench", (uri, name) => launch("bench", uri, ["--only", name])),
    command("ahom.restartServer", restart),
    command("ahom.showOutput", () => output.show()),
    vscode.tasks.registerTaskProvider("ahom", tasks),
    vscode.languages.registerCodeLensProvider(SELECTOR, above),
    vscode.workspace.onDidChangeConfiguration((e) => {
      if (e.affectsConfiguration("ahom.codeLens")) above.changed.fire();
      if (e.affectsConfiguration("ahom.path")) restart();
    }),
    vscode.workspace.onDidGrantWorkspaceTrust(() => {
      above.changed.fire();
      restart();
    }),
  );
  vscode.commands.executeCommand("setContext", "ahom.active", true);
  // The commands work while the server still starts, and without it.
  restart();
}

function deactivate() {
  turn = turn.then(stop);
  return turn;
}

module.exports = { activate, deactivate };
