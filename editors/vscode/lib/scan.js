// Finds what can be run in a text, without the server: `fn main` and each `test "name"`.

/// Gives a copy of the text in which comments and the inside of strings are spaces.
function blank(text) {
  const out = text.split("");
  const hide = (from, to) => {
    for (let i = from; i < to && i < out.length; i++) if (out[i] !== "\n") out[i] = " ";
  };
  // Goes over code from `i`, up to the `}` that ends an insertion if `inside` is set.
  const code = (i, inside) => {
    let depth = 0;
    while (i < text.length) {
      const c = text[i];
      if (text.startsWith("//", i)) {
        const end = text.indexOf("\n", i);
        hide(i, end < 0 ? text.length : end);
        i = end < 0 ? text.length : end;
      } else if (text.startsWith("/*", i)) {
        const from = i;
        let open = 0;
        do {
          if (text.startsWith("/*", i)) [open, i] = [open + 1, i + 2];
          else if (text.startsWith("*/", i)) [open, i] = [open - 1, i + 2];
          else i++;
        } while (open > 0 && i < text.length);
        hide(from, i);
      } else if (c === '"') {
        i = string(i, text[i - 1] === "b" && !/[\p{L}\p{N}_]/u.test(text[i - 2] || ""));
      } else if (c === "r" && !/[\p{L}\p{N}_]/u.test(text[i - 1] || "") && /^r#*"/.test(text.slice(i, i + 99))) {
        const hashes = text.indexOf('"', i) - i - 1;
        const from = i + hashes + 2;
        const end = text.indexOf(`"${"#".repeat(hashes)}`, from);
        hide(from, end < 0 ? text.length : end);
        i = end < 0 ? text.length : end + 1 + hashes;
      } else if (c === "'") {
        const char = /^'(\\(u\{[^}]*\}|x..|.)|[^\\'])'/su.exec(text.slice(i, i + 14));
        if (char) hide(i + 1, i + char[0].length - 1);
        i += char ? char[0].length : 1;
      } else {
        if (c === "{") depth++;
        if (c === "}" && depth-- === 0 && inside) return i;
        i++;
      }
    }
    return i;
  };
  // Goes over a string, and the code in its insertions.
  const string = (i, bytes) => {
    i++;
    while (i < text.length && text[i] !== '"') {
      if (text[i] === "\\") {
        hide(i, i + 2);
        i += 2;
      } else if (!bytes && text[i] === "{" && text[i + 1] !== "{") {
        const end = code(i + 1, true);
        hide(i, end + 1);
        i = end + 1;
      } else {
        const width = !bytes && (text.startsWith("{{", i) || text.startsWith("}}", i)) ? 2 : 1;
        hide(i, i + width);
        i += width;
      }
    }
    return i + 1;
  };
  code(0, false);
  return out.join("");
}

const PLAIN = { n: "\n", r: "\r", t: "\t", 0: "\0" };

/// The value of a string as it is written, without its quotes.
function value(written) {
  return written.replace(/\\(?:u\{([0-9a-fA-F]+)\}|x([0-9a-fA-F]{2})|\n\s*|(.))|\{\{|\}\}/g, (all, u, x, c) => {
    if (u || x) return String.fromCodePoint(Math.min(parseInt(u || x, 16), 0x10ffff));
    if (c) return PLAIN[c] ?? c;
    return all[0] === "\\" ? "" : all[0];
  });
}

/// Gives `{ kind: "main" | "test" | "bench", at, name }` for each, where `at` is an offset.
function scan(text) {
  const code = blank(text);
  const out = [];
  for (const m of code.matchAll(/^(?:pub\s+)?fn\s+main\s*\(/gm)) {
    out.push({ kind: "main", at: m.index, name: "main" });
  }
  for (const m of code.matchAll(/^([ \t]*)test\s*(r?)(#*)"([^"]*)"/gm)) {
    const at = m.index + m[1].length;
    const from = m.index + m[0].indexOf('"') + 1;
    const written = text.slice(from, from + m[4].length);
    const name = m[2] ? written : value(written);
    out.push({ kind: "test", at, name });
    // Attributes stand on the lines above.
    const above = code.slice(0, m.index).split("\n").slice(0, -1);
    while (above.length && /^\s*(#\[.*\])?\s*$/.test(above.at(-1))) {
      if (/#\[\s*bench\s*\]/.test(above.pop())) out.push({ kind: "bench", at, name });
    }
  }
  return out.sort((a, b) => a.at - b.at);
}

module.exports = { blank, scan };
