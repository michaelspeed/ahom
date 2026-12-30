//! As much of JSON as the protocol needs.

use std::fmt::Write;

#[derive(Clone, PartialEq, Debug)]
pub enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    List(Vec<Json>),
    Map(Vec<(String, Json)>),
}

/// Deeper input is refused, so that it cannot use up the stack.
const MAX_DEPTH: usize = 200;

pub fn map<const N: usize>(items: [(&str, Json); N]) -> Json {
    Json::Map(items.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

impl From<&str> for Json {
    fn from(s: &str) -> Json {
        Json::Str(s.to_string())
    }
}

impl From<String> for Json {
    fn from(s: String) -> Json {
        Json::Str(s)
    }
}

impl From<usize> for Json {
    fn from(n: usize) -> Json {
        Json::Num(n as f64)
    }
}

impl Json {
    pub fn parse(text: &str) -> Option<Json> {
        let mut p = Parser { text, at: 0 };
        let v = p.value(0)?;
        p.space();
        (p.at == text.len()).then_some(v)
    }

    /// Follows keys. Gives `Null` where one is missing.
    pub fn get(&self, path: &str) -> &Json {
        path.split('.').fold(self, |v, key| match v {
            Json::Map(items) => items.iter().find(|i| i.0 == key).map_or(&Json::Null, |i| &i.1),
            _ => &Json::Null,
        })
    }

    pub fn str(&self) -> Option<&str> {
        if let Json::Str(s) = self { Some(s) } else { None }
    }

    pub fn num(&self) -> Option<usize> {
        if let Json::Num(n) = self { Some(*n as usize) } else { None }
    }

    pub fn list(&self) -> &[Json] {
        if let Json::List(v) = self { v } else { &[] }
    }

    fn write(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Num(n) => write!(out, "{n}").unwrap(),
            Json::Str(s) => quote(s, out),
            Json::List(vs) => {
                out.push('[');
                for (i, v) in vs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    v.write(out);
                }
                out.push(']');
            }
            Json::Map(items) => {
                out.push('{');
                for (i, (k, v)) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    quote(k, out);
                    out.push(':');
                    v.write(out);
                }
                out.push('}');
            }
        }
    }
}

impl std::fmt::Display for Json {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut out = String::new();
        self.write(&mut out);
        f.write_str(&out)
    }
}

fn quote(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if c < ' ' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
}

struct Parser<'a> {
    text: &'a str,
    at: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.at += 1;
        }
    }

    fn eat(&mut self, c: u8) -> Option<()> {
        self.space();
        (self.peek()? == c).then(|| self.at += 1)
    }

    fn word(&mut self, word: &str, v: Json) -> Option<Json> {
        self.text[self.at..].starts_with(word).then(|| self.at += word.len())?;
        Some(v)
    }

    fn value(&mut self, depth: usize) -> Option<Json> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.space();
        match self.peek()? {
            b'n' => self.word("null", Json::Null),
            b't' => self.word("true", Json::Bool(true)),
            b'f' => self.word("false", Json::Bool(false)),
            b'"' => self.string().map(Json::Str),
            b'[' => {
                self.at += 1;
                let mut out = Vec::new();
                if self.eat(b']').is_some() {
                    return Some(Json::List(out));
                }
                loop {
                    out.push(self.value(depth + 1)?);
                    if self.eat(b',').is_none() {
                        self.eat(b']')?;
                        return Some(Json::List(out));
                    }
                }
            }
            b'{' => {
                self.at += 1;
                let mut out = Vec::new();
                if self.eat(b'}').is_some() {
                    return Some(Json::Map(out));
                }
                loop {
                    self.space();
                    let key = self.string()?;
                    self.eat(b':')?;
                    out.push((key, self.value(depth + 1)?));
                    if self.eat(b',').is_none() {
                        self.eat(b'}')?;
                        return Some(Json::Map(out));
                    }
                }
            }
            _ => {
                let from = self.at;
                while matches!(self.peek(), Some(b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E')) {
                    self.at += 1;
                }
                self.text[from..self.at].parse().ok().map(Json::Num)
            }
        }
    }

    fn hex(&mut self) -> Option<u32> {
        let v = u32::from_str_radix(self.text.get(self.at..self.at + 4)?, 16).ok()?;
        self.at += 4;
        Some(v)
    }

    fn string(&mut self) -> Option<String> {
        (self.peek()? == b'"').then(|| self.at += 1)?;
        let mut out = String::new();
        loop {
            let c = self.text[self.at..].chars().next()?;
            self.at += c.len_utf8();
            match c {
                '"' => return Some(out),
                '\\' => {
                    let c = self.peek()?;
                    self.at += 1;
                    out.push(match c {
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'u' => {
                            let mut v = self.hex()?;
                            if (0xD800..0xDC00).contains(&v) {
                                self.word("\\u", Json::Null)?;
                                let low = self.hex()?.checked_sub(0xDC00).filter(|l| *l < 0x400)?;
                                v = 0x10000 + ((v - 0xD800) << 10) + low;
                            }
                            char::from_u32(v)?
                        }
                        b'"' | b'\\' | b'/' => c as char,
                        _ => return None,
                    });
                }
                c => out.push(c),
            }
        }
    }
}
