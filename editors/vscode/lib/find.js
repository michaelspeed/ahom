// Where the `ahom` command is.
const fs = require("fs");
const os = require("os");
const path = require("path");

const NAME = process.platform === "win32" ? "ahom.exe" : "ahom";

function runs(file) {
  try {
    fs.accessSync(file, fs.constants.X_OK);
    return fs.statSync(file).isFile();
  } catch {
    return false;
  }
}

/// Finds the command that a setting names. A plain name is looked for in PATH, and then where the
/// installer puts it. Gives `undefined` if there is none.
function find(setting, env = process.env, home = os.homedir()) {
  let name = (setting || "ahom").trim() || "ahom";
  if (name === "~" || name.startsWith("~/") || name.startsWith("~\\")) {
    name = path.join(home, name.slice(1));
  }
  if (name.includes("/") || name.includes("\\")) {
    return [name, `${name}.exe`].find(runs);
  }
  const folders = (env.PATH || env.Path || "").split(path.delimiter).filter((f) => path.isAbsolute(f));
  const places = folders.flatMap((f) => [path.join(f, name), path.join(f, `${name}.exe`)]);
  if (name === "ahom") {
    if (env.AHOM_HOME) places.push(path.join(env.AHOM_HOME, "bin", NAME));
    places.push(path.join(home, ".ahom", "bin", NAME));
  }
  return places.find(runs);
}

module.exports = { find };
