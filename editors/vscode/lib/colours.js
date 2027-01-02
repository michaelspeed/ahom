// The grammar knows more than the server about some parts of a text, so their colours stay.

/// The grammar sees escapes and formats in these, and the server only the whole. Up to Ahom 0.2.1, it
/// also takes `b'x'` for a number.
const WHOLE = ["string", "number", "comment"];
/// The server of Ahom 0.2.1, the oldest one that this works with, takes these for variables. Later
/// ones do not, and the grammar sees where they are more than that.
const WORDS = ["gen", "yield", "is", "from"];

/// Takes those parts out of the numbers of a semantic answer. `word` gives the text at a place.
function trim(data, types, word) {
  const out = [];
  let [line, column] = [0, 0];
  let [lastLine, lastColumn] = [0, 0];
  for (let i = 0; i + 4 < data.length; i += 5) {
    if (data[i] > 0) column = 0;
    line += data[i];
    column += data[i + 1];
    const type = types[data[i + 3]];
    if (WHOLE.includes(type)) continue;
    if (type === "variable" && WORDS.includes(word(line, column, data[i + 2]))) continue;
    const step = line === lastLine ? column - lastColumn : column;
    out.push(line - lastLine, step, data[i + 2], data[i + 3], data[i + 4]);
    [lastLine, lastColumn] = [line, column];
  }
  return new Uint32Array(out);
}

module.exports = { trim };
