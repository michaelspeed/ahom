// What a command works on: the package of a file, or the file alone.
const fs = require("fs");
const path = require("path");
const { scan } = require("./scan");

/// The first file of a package, in the order in which `ahom` looks for it.
const FIRST = [path.join("src", "main.ah"), "main.ah", path.join("src", "lib.ah")];

function first(folder) {
  return FIRST.map((f) => path.join(folder, f)).find((f) => fs.existsSync(f));
}

/// The nearest folder around a file that `ahom` accepts as a package.
function packageOf(file) {
  for (let at = path.dirname(file); ; at = path.dirname(at)) {
    const above = path.dirname(at);
    // `src/main.ah` belongs to the folder around `src`.
    if (first(at)) return first(above) === first(at) ? above : at;
    if (at === above) return undefined;
  }
}

/// A file with a `main` of its own is a program, even inside of a package, such as an example.
function targetOf(file, text) {
  const folder = packageOf(file);
  if (!folder) return file;
  const own = scan(text).some((s) => s.kind === "main") && first(folder) !== file;
  return own ? file : folder;
}

module.exports = { first, packageOf, targetOf };
