//! Plays what an editor sends, and looks at the answers.

use ahom_lsp::json::{Json, map};
use ahom_lsp::{serve, to_path, to_uri};
use std::path::{Path, PathBuf};

struct Session {
    dir: PathBuf,
    sent: String,
    next: usize,
}

impl Session {
    fn new(name: &str, files: &[(&str, &str)]) -> Session {
        let dir = std::env::temp_dir().join(format!("ahom lsp {} {name}", std::process::id()));
        for (file, text) in files {
            let path = dir.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let mut s = Session { dir, sent: String::new(), next: 1 };
        s.ask("initialize", map([]));
        s
    }

    fn send(&mut self, m: Json) {
        let m = m.to_string();
        self.sent += &format!("Content-Length: {}\r\n\r\n{m}", m.len());
    }

    fn tell(&mut self, method: &str, params: Json) {
        self.send(map([("method", method.into()), ("params", params)]));
    }

    fn ask(&mut self, method: &str, params: Json) -> usize {
        let id = self.next;
        self.next += 1;
        self.send(map([("id", id.into()), ("method", method.into()), ("params", params)]));
        id
    }

    fn document(&self, file: &str, text: &str) -> Json {
        map([("uri", to_uri(&self.dir.join(file)).into()), ("text", text.into())])
    }

    fn open(&mut self, file: &str, text: &str) {
        let document = self.document(file, text);
        self.tell("textDocument/didOpen", map([("textDocument", document)]));
    }

    fn change(&mut self, file: &str, text: &str) {
        let document = self.document(file, "");
        let changes = Json::List(vec![map([("text", text.into())])]);
        let params = map([("textDocument", document), ("contentChanges", changes)]);
        self.tell("textDocument/didChange", params);
    }

    /// Asks about the place where `what` starts in `text`.
    fn about(&mut self, method: &str, file: &str, text: &str, what: &str) -> usize {
        let at = text.find(what).unwrap();
        let line = text[..at].matches('\n').count();
        let start = text[..at].rfind('\n').map_or(0, |i| i + 1);
        let column = text[start..at].encode_utf16().count();
        let position = map([("line", line.into()), ("character", column.into())]);
        let document = self.document(file, "");
        let params = map([("textDocument", document), ("position", position)]);
        self.ask(&format!("textDocument/{method}"), params)
    }

    fn end(mut self) -> Answers {
        self.ask("shutdown", Json::Null);
        self.tell("exit", Json::Null);
        let mut out = Vec::new();
        assert_eq!(serve(self.sent.as_bytes(), &mut out), 0);
        std::fs::remove_dir_all(&self.dir).unwrap();
        let mut left = std::str::from_utf8(&out).unwrap();
        let mut all = Vec::new();
        while let Some((head, rest)) = left.split_once("\r\n\r\n") {
            let size = head.strip_prefix("Content-Length: ").unwrap().parse().unwrap();
            all.push(Json::parse(&rest[..size]).unwrap());
            left = &rest[size..];
        }
        Answers { dir: self.dir, all }
    }
}

struct Answers {
    dir: PathBuf,
    all: Vec<Json>,
}

impl Answers {
    fn to(&self, id: usize) -> &Json {
        self.all.iter().find(|m| m.get("id").num() == Some(id)).unwrap().get("result")
    }

    /// The messages that a file got, one list for each time.
    fn errors(&self, file: &str) -> Vec<Vec<String>> {
        let uri = to_uri(&self.dir.join(file));
        let mine = self.all.iter().filter(|m| m.get("params.uri").str() == Some(&uri));
        let texts = |m: &Json| {
            let ds = m.get("params.diagnostics").list().iter();
            ds.map(|d| d.get("message").str().unwrap().to_string()).collect()
        };
        mine.map(texts).collect()
    }

    /// The file and line of a location.
    fn place(&self, at: &Json) -> (String, usize) {
        let path = to_path(at.get("uri").str().unwrap()).unwrap();
        let file = path.strip_prefix(&self.dir).unwrap().display().to_string();
        (file, at.get("range.start.line").num().unwrap())
    }

    fn hover(&self, id: usize) -> &str {
        self.to(id).get("contents.value").str().unwrap_or("nothing")
    }
}

const MAIN: &str = r#"mod shapes;

use shapes::Square;

fn main() {
    let größe = "🙂é"; let side = 3;
    let s = Square::new(side);
    println("{s.area()} {s.side} {größe}");
}
"#;

const SHAPES: &str = r#"pub struct Square {
    pub side: i32,
}

impl Square {
    /// Makes one.
    /// It never fails.
    pub fn new(side: i32) -> Square
        requires side >= 0
    {
        Square { side }
    }

    pub fn area(&self) -> i32 {
        self.side * self.side
    }
}
"#;

#[test]
fn names_lead_to_declarations() {
    let mut s = Session::new("names", &[("src/main.ah", MAIN), ("src/shapes.ah", SHAPES)]);
    s.open("src/main.ah", MAIN);
    let new = s.about("definition", "src/main.ah", MAIN, "new(side)");
    let area = s.about("definition", "src/main.ah", MAIN, "area()");
    let field = s.about("definition", "src/main.ah", MAIN, "side} {");
    let square = s.about("definition", "src/main.ah", MAIN, "Square::new");
    let side = s.about("definition", "src/main.ah", MAIN, "side);");
    let uses = s.about("references", "src/shapes.ah", SHAPES, "side: i32,");
    let new_text = s.about("hover", "src/main.ah", MAIN, "new(side)");
    let side_text = s.about("hover", "src/main.ah", MAIN, "side);");
    let number = s.about("hover", "src/main.ah", MAIN, "3;");
    let nothing = s.about("hover", "src/main.ah", MAIN, "\nfn main");
    let a = s.end();
    assert!(a.errors("src/main.ah").iter().all(|e| e.is_empty()));
    assert_eq!(a.place(a.to(new)), ("src/shapes.ah".into(), 7));
    assert_eq!(a.place(a.to(area)), ("src/shapes.ah".into(), 13));
    assert_eq!(a.place(a.to(field)), ("src/shapes.ah".into(), 1));
    assert_eq!(a.place(a.to(square)), ("src/shapes.ah".into(), 0));
    assert_eq!(a.place(a.to(side)), ("src/main.ah".into(), 5));
    let uses: Vec<_> = a.to(uses).list().iter().map(|l| a.place(l)).collect();
    let shapes = |line| ("src/shapes.ah".to_string(), line);
    assert_eq!(
        uses,
        [("src/main.ah".to_string(), 7), shapes(1), shapes(10), shapes(14), shapes(14)]
    );
    let header = "pub fn new(side: i32) -> Square\n    requires side >= 0";
    let text = format!("```ahom\n{header}\n```\n\nMakes one.\nIt never fails.");
    assert_eq!(a.hover(new_text), text);
    assert_eq!(a.hover(side_text), "```ahom\nside: i32\n```");
    assert_eq!(a.hover(number), "```ahom\ni32\n```");
    assert_eq!(a.to(nothing), &Json::Null);
}

#[test]
fn errors_come_and_go() {
    let mut s = Session::new("errors", &[("src/main.ah", MAIN), ("src/shapes.ah", SHAPES)]);
    // What the editor holds counts, not what is on the disk.
    s.open("src/shapes.ah", &SHAPES.replace("-> i32", "-> u8"));
    s.change("src/shapes.ah", "pub struct {");
    s.change("src/shapes.ah", SHAPES);
    let a = s.end();
    let all = a.errors("src/shapes.ah");
    assert_eq!(all.len(), 3, "{all:?}");
    assert!(all[0][0].contains("`u8`") && all[0][0].contains("`i32`"), "{all:?}");
    assert_eq!(all[1].len(), 1);
    assert!(all[2].is_empty());
}

#[test]
fn a_file_alone_is_a_program() {
    let text = "fn main() {\n  let x: u8 = 300 ;\n}\n";
    let mut s = Session::new("alone", &[("one.ah", text)]);
    s.open("one.ah", text);
    let format =
        s.ask("textDocument/formatting", map([("textDocument", s.document("one.ah", ""))]));
    let outline =
        s.ask("textDocument/documentSymbol", map([("textDocument", s.document("one.ah", ""))]));
    let unknown = s.ask("textDocument/rename", Json::Null);
    let a = s.end();
    assert_eq!(a.errors("one.ah"), [["`300` does not fit in `u8`\nhelp: it holds 0 to 255"]]);
    let edits = a.to(format).list();
    assert_eq!(edits[0].get("newText").str(), Some("fn main() {\n    let x: u8 = 300;\n}\n"));
    assert_eq!(edits[0].get("range.end.line").num(), Some(3));
    assert_eq!(a.to(outline).list()[0].get("name").str(), Some("main"));
    assert_eq!(a.to(unknown), &Json::Null);
}

#[test]
fn paths_survive() {
    for p in ["/a b/ü.ah", "/x%y/#1.ah"] {
        assert_eq!(to_path(&to_uri(Path::new(p))).as_deref(), Some(Path::new(p)));
    }
    assert_eq!(to_path("untitled:1"), None);
    assert_eq!(to_path("file:///a%2"), None);
}

#[test]
fn json_is_read_and_written() {
    let text = r#"{"a":[1,-2.5,true,null],"b":"\u00e9\ud83d\ude42\n\"\\"}"#;
    let v = Json::parse(text).unwrap();
    assert_eq!(v.get("b").str(), Some("é🙂\n\"\\"));
    assert_eq!(Json::parse(&v.to_string()), Some(v));
    let deep = "[".repeat(100_000);
    for bad in ["", "{", "[1,]", "\"\\ud83d\"", "\"\\u12\"", "1 2", "{\"a\"}", "nul", "é", &deep] {
        assert_eq!(Json::parse(bad), None, "{bad:.20}");
    }
}

#[test]
fn strange_input_ends_the_session() {
    for input in ["", "Content-Length: x\r\n\r\n", "Content-Length: 99999999999\r\n\r\n", "\r\n"] {
        assert_eq!(serve(input.as_bytes(), Vec::new()), 1);
    }
}
