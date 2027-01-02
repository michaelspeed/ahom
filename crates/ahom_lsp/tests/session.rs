//! Plays what an editor sends, and looks at the answers.

use ahom_lsp::json::{Json, map};
use ahom_lsp::{serve, to_path, to_uri};
use std::path::{Path, PathBuf};

/// Gets each input with the status and output that it leads to. The tests of `ahom` contain these
/// ones too, and compare with the server that is written in Ahom there.
#[allow(dead_code)]
fn also(_input: &[u8], _status: u8, _output: &[u8]) {}

struct Session {
    dir: PathBuf,
    sent: String,
    next: usize,
}

impl Session {
    fn new(name: &str, files: &[(&str, &str)]) -> Session {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let name = format!("ahom lsp {} {name} {n}", std::process::id());
        let dir = std::env::temp_dir().join(name);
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
        self.at(method, file, text, text.find(what).unwrap())
    }

    fn at(&mut self, method: &str, file: &str, text: &str, at: usize) -> usize {
        let params = self.position(file, text, at);
        self.ask(&format!("textDocument/{method}"), params)
    }

    fn position(&self, file: &str, text: &str, at: usize) -> Json {
        let line = text[..at].matches('\n').count();
        let start = text[..at].rfind('\n').map_or(0, |i| i + 1);
        let column = text[start..at].encode_utf16().count();
        let position = map([("line", line.into()), ("character", column.into())]);
        map([("textDocument", self.document(file, "")), ("position", position)])
    }

    /// The server in Ahom has to say the same.
    fn end(mut self) -> Answers {
        self.ask("shutdown", Json::Null);
        self.tell("exit", Json::Null);
        let mut out = Vec::new();
        assert_eq!(serve(self.sent.as_bytes(), &mut out), 0);
        crate::also(self.sent.as_bytes(), 0, &out);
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
        crate::also(input.as_bytes(), 1, b"");
    }
}

/// An answer repeats the number of its question, which can be anything.
#[test]
fn strange_messages_are_answered() {
    let deep = |n| format!("{}{}", "[".repeat(n), "]".repeat(n));
    let ids = [
        "1.5",
        "1e21",
        "1e-7",
        "123456789012345678901",
        "-0",
        "1e400",
        "5e-324",
        ".5",
        "true",
        r#""\\\"\n\t\u0001\u00e9\ud83d\ude42ü""#,
        r#"[1, {"a": null, "b": []}, {}]"#,
        &deep(199),
    ];
    let ask = |id: &&str| format!(r#"{{"id":{id},"method":"nö"}}"#);
    let mut all: Vec<String> = ids.iter().map(ask).collect();
    // None of these has an answer.
    let bad = ["", "{", "[1,]", r#"{"id":1,"method":"x"} 2"#, r#"{"id":"\ud83d","method":"x"}"#];
    all.extend(bad.map(String::from));
    all.push(ask(&&*deep(201)));
    all.push(r#"{"method":"exit"}"#.into());
    let framed = |m: &String| format!("Content-Length: {}\r\n\r\n{m}", m.len());
    let input: String = all.iter().map(framed).collect();
    let mut out = Vec::new();
    assert_eq!(serve(input.as_bytes(), &mut out), 1);
    let text = String::from_utf8(out).unwrap();
    assert_eq!(text.matches("Content-Length").count(), ids.len());
    assert!(text.contains(r#""id":1000000000000000000000,"#));
    assert!(text.contains(r#""id":0.0000001,"#));
    crate::also(input.as_bytes(), 1, text.as_bytes());
}

/// Names of files and texts with letters that take several bytes.
#[test]
fn columns_count_like_in_the_editor() {
    let text = "fn main() {\n    let größe = \"🙂é\"; let s = 3; // 🙂\n    \
                println(\"{größe} {s}\");\r\n}\n";
    let file = "ü #%.ah";
    let mut s = Session::new("columns", &[(file, text)]);
    s.open(file, text);
    let hover = s.about("hover", file, text, "s = 3");
    for (at, _) in text.char_indices() {
        for method in ["hover", "references", "prepareRename"] {
            s.at(method, file, text, at);
        }
    }
    let a = s.end();
    assert_eq!(a.hover(hover), "```ahom\ni32\n```");
}

const POINT: &str = r#"use std::sync::Lock;

struct Point {
    x: i32,
    y: i32,
}

/// Says hello.
fn greet(name: &str, times: u32) -> String {
    "{name} {times}"
}

impl Point {
    const ZERO: Point = Point { x: 0, y: 0 };

    fn sum(&self, by: i32) -> i32 {
        self.x + self.y * by
    }

    fn at(x: i32) -> Point {
        Point { x, y: 1 }
    }

    fn both(self) -> i32 {
        let Point { x, y } = self;
        x * y
    }
}

enum Colour {
    Red,
    Green,
}

service Store {
    fn load(key: &str) -> String;
}

fn main() {
    let points = Vec::from([Point::at(1)]);
    for point in &points {
        // HERE
    }
}
"#;

/// The names that are offered where `|` stands in `line`, which replaces `// HERE`.
fn offers(line: &str) -> Vec<String> {
    let text = POINT.replace("// HERE", line);
    let text = &text.replacen('|', "", 1);
    let mut s = Session::new("offers", &[("a.ah", text)]);
    s.open("a.ah", text);
    let at = POINT.find("// HERE").unwrap() + line.find('|').unwrap();
    let id = s.at("completion", "a.ah", text, at);
    let a = s.end();
    a.to(id).list().iter().map(|c| c.get("label").str().unwrap().to_string()).collect()
}

fn check_offers(line: &str, wanted: &[&str], unwanted: &[&str]) {
    let all = offers(line);
    for w in wanted {
        assert!(all.iter().any(|a| a == w), "{line}: no {w} in {all:?}");
    }
    for w in unwanted {
        assert!(!all.iter().any(|a| a == w), "{line}: {w} in {all:?}");
    }
}

#[test]
fn members_are_offered() {
    check_offers("point.|", &["x", "y", "sum"], &["at", "point", "let", "push"]);
    check_offers("let a = point.s|;", &["x", "sum"], &["greet"]);
    check_offers("points.|\n        let b = 1;", &["push", "len", "iter"], &["x", "chars"]);
    check_offers("greet(point.|", &["x", "sum"], &["greet"]);
    check_offers("if point.| {}", &["x"], &["if"]);
    check_offers("points.iter().|", &["map", "filter", "enumerate", "rev"], &["x"]);
    check_offers("Lock::new(1).|", &["with", "when", "set"], &["words", "value", "enter"]);
    check_offers("println(\"{point.|}\");", &["x", "sum"], &[]);
}

#[test]
fn names_are_offered() {
    check_offers("|", &["point", "points", "greet", "Point", "println", "let", "Lock"], &["x"]);
    check_offers("let z = gr|", &["greet", "point"], &["load"]);
    check_offers("let z = Point::|", &["ZERO", "at", "sum"], &["greet"]);
    check_offers("let z = Colour::|;", &["Red", "Green"], &["greet", "let"]);
    check_offers("let z: Po|", &["Point", "Colour", "String", "i32"], &["points"]);
    check_offers("let z = std::sync::|;", &["Lock", "channel", "Shared"], &["Pipe", "greet"]);
    check_offers("use std::|;", &["sync", "time"], &["Point"]);
    check_offers("let z = Point { | };", &["x", "y"], &["greet"]);
    check_offers("Store::|", &["load"], &["greet"]);
    check_offers("// po|", &[], &["let", "point"]);
}

#[test]
fn calls_show_their_parameters() {
    let ask = |line: &str| {
        let text = &POINT.replace("// HERE", line);
        let mut s = Session::new("calls", &[("a.ah", text)]);
        s.open("a.ah", text);
        let at = POINT.find("// HERE").unwrap() + line.len();
        let id = s.at("signatureHelp", "a.ah", text, at);
        let a = s.end();
        let r = a.to(id);
        let one = r.get("signatures").list().first();
        let label = one.map(|o| o.get("label").str().unwrap().to_string());
        let params = one.map_or(0, |o| o.get("parameters").list().len());
        (label.unwrap_or_default(), params, r.get("activeParameter").num().unwrap_or(9))
    };
    let greet = "fn greet(name: &str, times: u32) -> String".to_string();
    assert_eq!(ask("greet("), (greet.clone(), 2, 0));
    assert_eq!(ask("let a = greet(\"a, b\", "), (greet, 2, 1));
    assert_eq!(ask("point.sum("), ("fn sum(&self, by: i32) -> i32".to_string(), 1, 0));
    assert_eq!(ask("let a = 1;"), (String::new(), 0, 9));
}

fn rename(what: &str, new: &str) -> Result<String, String> {
    let mut s = Session::new("rename", &[("a.ah", POINT)]);
    s.open("a.ah", POINT);
    let mut params = s.position("a.ah", POINT, POINT.find(what).unwrap());
    if let Json::Map(m) = &mut params {
        m.push(("newName".into(), new.into()));
    }
    let id = s.ask("textDocument/rename", params);
    let uri = to_uri(&s.dir.join("a.ah"));
    let a = s.end();
    let answer = a.all.iter().find(|m| m.get("id").num() == Some(id)).unwrap();
    if let Some(message) = answer.get("error.message").str() {
        return Err(message.to_string());
    }
    let Json::Map(changes) = answer.get("result.changes") else { panic!("no changes") };
    let mut text: Vec<String> = POINT.lines().map(str::to_string).collect();
    for e in changes.iter().find(|c| c.0 == uri).unwrap().1.list() {
        let at = |p: &str| e.get(&format!("range.{p}")).num().unwrap();
        let line = &mut text[at("start.line")];
        line.replace_range(
            at("start.character")..at("end.character"),
            e.get("newText").str().unwrap(),
        );
    }
    Ok(text.join("\n") + "\n")
}

#[test]
fn names_can_change() {
    let greeted = rename("greet(", "hail").unwrap();
    assert_eq!(greeted, POINT.replace("greet", "hail"));
    let field = rename("x: i32,", "left").unwrap();
    assert!(field.contains("    left: i32,\n"), "{field}");
    assert!(field.contains("Point { left: 0, y: 0 }"), "{field}");
    assert!(field.contains("self.left + self.y"), "{field}");
    assert!(
        field.contains("fn at(x: i32)") && field.contains("Point { left: x, y: 1 }"),
        "{field}"
    );
    assert!(field.contains("let Point { left: x, y } = self;\n        x * y"), "{field}");
    let param = rename("x: i32)", "left").unwrap();
    assert!(param.contains("fn at(left: i32)") && param.contains("Point { x: left, y: 1 }"));
    assert!(rename("greet(", "a b").unwrap_err().contains("not a name"));
    assert!(rename("greet(", "match").unwrap_err().contains("not a name"));
    assert!(rename("greet(", "main").unwrap_err().contains("change what"));
    assert!(rename("Lock;", "Door").unwrap_err().contains("belongs to the language"));
}

#[test]
fn names_change_in_every_file() {
    let mut s = Session::new("files", &[("src/main.ah", MAIN), ("src/shapes.ah", SHAPES)]);
    s.open("src/main.ah", MAIN);
    let mut params = s.position("src/main.ah", MAIN, MAIN.find("Square::new").unwrap());
    if let Json::Map(m) = &mut params {
        m.push(("newName".into(), "Box2".into()));
    }
    let id = s.ask("textDocument/rename", params);
    let a = s.end();
    let Json::Map(changes) = a.to(id).get("changes") else { panic!("no changes") };
    let counts: Vec<usize> = changes.iter().map(|c| c.1.list().len()).collect();
    let uses = |text: &str| text.matches("Square").count();
    assert_eq!(counts, [uses(MAIN), uses(SHAPES)]);
}

#[test]
fn text_has_colours() {
    let text = "// é\nfn f(a: i32) {\n    \"{a} b\";\n}\n";
    let mut s = Session::new("colours", &[("a.ah", text)]);
    s.open("a.ah", text);
    let id =
        s.ask("textDocument/semanticTokens/full", map([("textDocument", s.document("a.ah", ""))]));
    let a = s.end();
    let data: Vec<usize> = a.to(id).get("data").list().iter().map(|n| n.num().unwrap()).collect();
    let wanted = [
        [0, 0, 4, 3, 0], // the comment
        [1, 0, 2, 0, 0], // `fn`
        [0, 3, 1, 4, 0], // `f`
        [0, 2, 1, 7, 0], // `a`
        [0, 3, 3, 5, 0], // `i32`
        [1, 4, 2, 1, 0], // `"{`
        [0, 2, 1, 7, 0], // `a`
        [0, 1, 4, 1, 0], // `} b"`
    ];
    assert_eq!(data, wanted.concat());
}

const SHOP: &str = r#"/// A place.
struct Point { x: i32, y: Vec<(i32, u8)> }

struct Size {
    /// How wide.
    pub wide: HashMap<i32, String>, // in metres
    high: fn(i32) -> i32
}

enum Shape {
    Dot,
    Line(i32, i32),
    Named { name: String },
}

/// Keeps things.
service Store {
    /// Gets one.
    fn load(key: i32) -> i32;
}

/// Always the same.
layer Store::fixed(n: i32) {
    fn load(key: i32) -> i32 { n + key }
}

fn tell(text: &str) needs { Stdio } { println(text); }

fn next(n: i32) -> i32
    ensures result > n
{
    n + 1
}

mod linear {
    pub const BYTE: u8 = 7;
}

fn main() {
    let big = next(2);
    let p = Point { x: big, y: Vec::new() };
    let s = Size { wide: HashMap::new(), high: |n| n };
    let all = [Shape::Dot, Shape::Line(p.x, 1), Shape::Named { name: "a".to_string() }];
    provide { Store::fixed(3) } {
        tell("{Store::load(big)} {all.len()} {linear::BYTE}");
    }
}

test "adds" {
    assert(1 + 1 == 2);
}
"#;

/// A declaration is shown as a whole, without its neighbours and without its body.
#[test]
fn declarations_are_shown_as_a_whole() {
    let text = &format!("use std::collections::HashMap;\n\n{SHOP}");
    let mut s = Session::new("whole", &[("a.ah", text)]);
    s.open("a.ah", text);
    let wanted = [
        ("x: big", "x: i32", ""),
        ("y: Vec::new", "y: Vec<(i32, u8)>", ""),
        ("wide: HashMap::new", "pub wide: HashMap<i32, String>", "How wide."),
        ("high: |n|", "high: fn(i32) -> i32", ""),
        ("Dot, Shape", "Dot", ""),
        ("Line(p", "Line(i32, i32)", ""),
        ("Named { name: \"", "Named { name: String }", ""),
        ("Point { x: big", "struct Point", "A place."),
        ("tell(\"", "fn tell(text: &str) needs { Stdio }", ""),
        ("text); }", "text: &str", ""),
        ("next(2", "fn next(n: i32) -> i32\n    ensures result > n", ""),
        ("big, y", "big: i32", ""),
        ("Store::load(big", "service Store", "Keeps things."),
        ("load(big", "fn load(key: i32) -> i32", "Gets one."),
        ("fixed(3", "layer Store::fixed(n: i32)", "Always the same."),
        ("BYTE}", "pub const BYTE: u8 = 7", ""),
    ];
    let ids = wanted.map(|(at, ..)| s.about("hover", "a.ah", text, at));
    let a = s.end();
    assert_eq!(a.errors("a.ah"), [Vec::<String>::new()]);
    for (id, (at, header, docs)) in ids.into_iter().zip(wanted) {
        let docs = if docs.is_empty() { String::new() } else { format!("\n\n{docs}") };
        assert_eq!(a.hover(id), format!("```ahom\n{header}\n```{docs}"), "{at}");
    }
}

/// The functions of a service, and its layers, have names like all others.
#[test]
fn services_have_names() {
    let text = &format!("use std::collections::HashMap;\n\n{SHOP}");
    let mut s = Session::new("services", &[("a.ah", text)]);
    s.open("a.ah", text);
    let document = map([("textDocument", s.document("a.ah", ""))]);
    let outline = s.ask("textDocument/documentSymbol", document);
    let load = s.about("definition", "a.ah", text, "load(big");
    let fixed = s.about("definition", "a.ah", text, "fixed(3");
    let uses = s.about("references", "a.ah", text, "load(key: i32) -> i32 { n");
    let own = s.about("prepareRename", "a.ah", text, "load(big");
    let foreign = s.about("prepareRename", "a.ah", text, "println(");
    let a = s.end();
    let line = |what: &str| text[..text.find(what).unwrap()].matches('\n').count();
    let (declared, made) = (line("fn load(key: i32) -> i32;"), line("fn load(key: i32) -> i32 {"));
    assert_eq!(a.place(a.to(load)).1, declared);
    assert_eq!(a.place(a.to(fixed)).1, line("layer Store"));
    let uses: Vec<_> = a.to(uses).list().iter().map(|l| a.place(l).1).collect();
    assert_eq!(uses, [declared, made, line("load(big")]);
    assert_eq!(a.to(own).get("start.line").num(), Some(line("load(big")));
    assert_eq!(a.to(foreign), &Json::Null);
    let names = |all: &Json| -> Vec<String> {
        all.list().iter().map(|s| s.get("name").str().unwrap().to_string()).collect()
    };
    let wanted = [
        "Point",
        "Size",
        "Shape",
        "Store",
        "Store::fixed",
        "tell",
        "next",
        "linear",
        "main",
        "test \"adds\"",
    ];
    assert_eq!(names(a.to(outline)), wanted);
    for i in [3, 4] {
        assert_eq!(names(a.to(outline).list()[i].get("children")), ["load"]);
    }
}

/// Words that only mean something in certain places.
#[test]
fn words_have_colours_where_they_are_words() {
    let text = "mod linear;\nfn f(a: &str, service: i32) -> &str from a {\n    \
                let Some(x) = service else {\n    derive::x\n}\n\
                service Clock {\nfn g(a: &str) -> Option<Option<&str>> from a {\n";
    let mut s = Session::new("words", &[("a.ah", text)]);
    s.open("a.ah", text);
    let document = map([("textDocument", s.document("a.ah", ""))]);
    let id = s.ask("textDocument/semanticTokens/full", document);
    let a = s.end();
    let data: Vec<usize> = a.to(id).get("data").list().iter().map(|n| n.num().unwrap()).collect();
    let lines: Vec<&str> = text.lines().collect();
    let (mut line, mut column) = (0, 0);
    let mut found = Vec::new();
    for t in data.chunks(5) {
        column = if t[0] > 0 { t[1] } else { column + t[1] };
        line += t[0];
        let word = &lines[line][column..column + t[2]];
        if ["linear", "from", "service", "derive"].contains(&word) {
            found.push((word, t[3]));
        }
    }
    let wanted = [
        ("linear", 7),
        ("service", 7),
        ("from", 0),
        ("service", 7),
        ("derive", 7),
        ("service", 0),
        ("from", 0),
    ];
    assert_eq!(found, wanted);
}

/// Needs the solver Z3, and does nothing without it.
#[test]
fn failed_proofs_are_shown() {
    if ahom_verify::find().is_none() {
        return;
    }
    let text =
        "#[verified]\nfn next(n: i32) -> i32 {\n    n + 1\n}\n\nfn main() {\n    next(1);\n}\n";
    let mut s = Session::new("proofs", &[("a.ah", text)]);
    s.open("a.ah", text);
    let a = s.end();
    let errors = a.errors("a.ah");
    assert!(errors[0][0].contains("may overflow"), "{errors:?}");
}

/// Errors come with changes that mend them, and names with their types.
#[test]
fn errors_can_be_fixed() {
    let text = "//! About.\n\n/// The start.\nfn main() {\n    let total = 1;\n    \
                let c = Color::hex(totla);\n    for x in [1u8] {}\n    let y: i32 = 2;\n}\n";
    let mut s = Session::new("fixes", &[("a.ah", text)]);
    s.open("a.ah", text);
    let end = |line: usize| map([("line", line.into()), ("character", 0.into())]);
    let ask = |s: &mut Session, line: usize| {
        let range = map([("start", end(line)), ("end", end(line))]);
        let params = map([("textDocument", s.document("a.ah", "")), ("range", range)]);
        s.ask("textDocument/codeAction", params)
    };
    let (fixes, none) = (ask(&mut s, 5), ask(&mut s, 4));
    let hints = s.ask("textDocument/inlayHint", map([("textDocument", s.document("a.ah", ""))]));
    let uri = to_uri(&s.dir.join("a.ah"));
    let a = s.end();
    assert!(a.to(none).list().is_empty());
    let mut found: Vec<(String, String, usize, usize)> = Vec::new();
    for f in a.to(fixes).list() {
        let Json::Map(files) = f.get("edit.changes") else { panic!("no changes") };
        let edit = &files.iter().find(|(k, _)| **k == uri).unwrap().1.list()[0];
        found.push((
            f.get("title").str().unwrap().into(),
            edit.get("newText").str().unwrap().into(),
            edit.get("range.start.line").num().unwrap(),
            edit.get("range.start.character").num().unwrap(),
        ));
    }
    let wanted = [
        ("Add `use std::ui::Color;`", "use std::ui::Color;\n\n", 2, 0),
        ("Change it to `total`", "total", 5, 23),
    ];
    let wanted = wanted.map(|(a, b, c, d)| (a.to_string(), b.to_string(), c, d));
    assert_eq!(found, wanted);
    let hints: Vec<(usize, &str)> = a
        .to(hints)
        .list()
        .iter()
        .map(|h| (h.get("position.line").num().unwrap(), h.get("label").str().unwrap()))
        .collect();
    assert_eq!(hints, [(4, ": i32"), (6, ": u8")]);
}
