const { workspace } = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;

function activate() {
  const command = workspace.getConfiguration("ahom").get("path");
  const server = { command, args: ["lsp"] };
  client = new LanguageClient("ahom", "Ahom", server, {
    documentSelector: [{ scheme: "file", language: "ahom" }],
  });
  return client.start();
}

function deactivate() {
  return client?.stop();
}

module.exports = { activate, deactivate };
