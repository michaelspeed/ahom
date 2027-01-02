// Writes the live templates from the snippets of VS Code. With `--check`, it only compares them.
const fs = require("fs");
const path = require("path");

const FROM = path.join(__dirname, "../vscode/snippets/ahom.json");
const TO = path.join(__dirname, "src/main/resources/liveTemplates/Ahom.xml");

const escape = (s) =>
  s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;").replace(/\n/g, "&#10;");

function template({ prefix, description, body }) {
  const text = [].concat(body).join("\n").replaceAll("\t", "    ");
  const fields = [];
  let out = "";
  for (let i = 0; i < text.length; i++) {
    const simple = /^\$(\d+)/.exec(text.slice(i));
    const full = /^\$\{(\d+):((?:\\.|[^\\}])*)\}/.exec(text.slice(i));
    const found = simple || full;
    if (!found) {
      if (text[i] === "$") throw new Error(`a lone $ in ${prefix}`);
      out += text[i];
      continue;
    }
    i += found[0].length - 1;
    const given = (found[2] ?? "").replace(/\\(.)/g, "$1");
    // The last place cannot hold a text here, so it is a field and the end.
    if (found[1] === "0" && !given) {
      out += "$END$";
      continue;
    }
    fields.push({ name: `F${found[1]}`, given });
    out += `$F${found[1]}$${found[1] === "0" ? "$END$" : ""}`;
  }
  const variables = fields
    .map((f) => `    <variable name="${f.name}" expression="" defaultValue="${escape(JSON.stringify(f.given))}" alwaysStopAt="true"/>\n`)
    .join("");
  return (
    `  <template name="${prefix}" value="${escape(out)}" description="${escape(description)}" toReformat="false" toShortenFQNames="false">\n` +
    `${variables}    <context>\n      <option name="AHOM" value="true"/>\n    </context>\n  </template>\n`
  );
}

const all = Object.values(JSON.parse(fs.readFileSync(FROM, "utf8")));
const text = `<templateSet group="Ahom">\n${all.map(template).join("")}</templateSet>\n`;
if (process.argv.includes("--check")) {
  if (fs.readFileSync(TO, "utf8") !== text) {
    console.error("Ahom.xml is not what the snippets say; run `node editors/intellij/templates.js`");
    process.exit(1);
  }
} else {
  fs.writeFileSync(TO, text);
}
