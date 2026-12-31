use crate::diag::Diagnostic;
use crate::source::{FileId, Span};

#[derive(Clone, PartialEq, Debug)]
pub enum Tok {
    /// A name or a reserved word. `raw` marks `r#name`, which is never a reserved word.
    Ident {
        name: String,
        raw: bool,
    },
    Label(String),
    Int {
        value: u128,
        suffix: Option<String>,
    },
    Float {
        text: String,
        suffix: Option<String>,
    },
    Char(char),
    Str(Vec<StrTok>),
    RawStr(String),
    /// Punctuation. Multi-character operators are single tokens.
    P(&'static str),
    Eof,
}

#[derive(Clone, PartialEq, Debug)]
pub enum StrTok {
    Text(String),
    Expr { tokens: Vec<Token>, debug: bool },
}

#[derive(Clone, PartialEq, Debug)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
    /// No space between this token and the next one.
    pub joint: bool,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Comment {
    pub text: String,
    pub span: Span,
}

pub const RESERVED: &[&str] = &[
    "as", "break", "catch", "const", "continue", "crate", "defer", "dyn", "else", "enum",
    "errdefer", "extern", "fail", "false", "fn", "for", "ghost", "if", "impl", "in", "let", "loop",
    "match", "mod", "move", "mut", "provide", "pub", "race", "return", "scope", "self", "Self",
    "static", "struct", "super", "trait", "true", "try", "type", "unsafe", "use", "where", "while",
];

/// Longest first, so that the first match is the right one.
const PUNCT: &[&str] = &[
    "==>", "<<=", ">>=", "..=", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "..", "{", "}", "(", ")", "[", "]", "<", ">",
    "=", "+", "-", "*", "/", "%", "&", "|", "^", "!", "?", ".", ",", ";", ":", "#", "@",
];

pub struct Lexed {
    pub tokens: Vec<Token>,
    pub comments: Vec<Comment>,
    pub diags: Vec<Diagnostic>,
}

pub fn lex(file: FileId, text: &str) -> Lexed {
    let mut lx = Lexer { file, text, pos: 0, comments: Vec::new(), diags: Vec::new() };
    let mut tokens = Vec::new();
    while let Some(t) = lx.next() {
        tokens.push(t);
    }
    let end = text.len();
    tokens.push(Token { tok: Tok::Eof, span: Span::new(file, end, end), joint: false });
    Lexed { tokens, comments: lx.comments, diags: lx.diags }
}

struct Lexer<'a> {
    file: FileId,
    text: &'a str,
    pos: usize,
    comments: Vec<Comment>,
    diags: Vec<Diagnostic>,
}

fn ident_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

fn ident_part(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

impl<'a> Lexer<'a> {
    fn rest(&self) -> &'a str {
        &self.text[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn peek2(&self) -> Option<char> {
        self.rest().chars().nth(1)
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    fn span(&self, lo: usize) -> Span {
        Span::new(self.file, lo, self.pos)
    }

    fn error(&mut self, lo: usize, message: impl Into<String>) {
        let span = self.span(lo);
        self.diags.push(Diagnostic::error("E0001", span, message));
    }

    fn take_while(&mut self, f: impl Fn(char) -> bool) -> &'a str {
        let rest = self.rest();
        let len = rest.find(|c| !f(c)).unwrap_or(rest.len());
        self.pos += len;
        &rest[..len]
    }

    fn skip_trivia(&mut self) {
        loop {
            self.take_while(char::is_whitespace);
            let lo = self.pos;
            if self.rest().starts_with("//") {
                let line = self.take_while(|c| c != '\n').trim_end();
                self.comments.push(Comment {
                    text: line.to_string(),
                    span: Span::new(self.file, lo, lo + line.len()),
                });
            } else if self.rest().starts_with("/*") {
                let mut depth = 0usize;
                loop {
                    if self.rest().starts_with("/*") {
                        depth += 1;
                        self.pos += 2;
                    } else if self.rest().starts_with("*/") {
                        depth -= 1;
                        self.pos += 2;
                        if depth == 0 {
                            break;
                        }
                    } else if self.bump().is_none() {
                        self.error(lo, "this comment is never closed");
                        break;
                    }
                }
                self.comments.push(Comment {
                    text: self.text[lo..self.pos].to_string(),
                    span: self.span(lo),
                });
            } else {
                return;
            }
        }
    }

    fn next(&mut self) -> Option<Token> {
        loop {
            self.skip_trivia();
            let lo = self.pos;
            let c = self.peek()?;
            if let Some(tok) = self.token(c) {
                let span = self.span(lo);
                let joint = self.peek().is_some_and(|c| !c.is_whitespace());
                return Some(Token { tok, span, joint });
            }
        }
    }

    /// `None` means that an error was reported and the text skipped.
    fn token(&mut self, c: char) -> Option<Tok> {
        let lo = self.pos;
        if c == 'r' {
            let hashes = self.rest()[1..].chars().take_while(|&c| c == '#').count();
            let after = self.rest()[1 + hashes..].chars().next();
            if after == Some('"') {
                self.pos += 2 + hashes;
                let close = format!("\"{}", "#".repeat(hashes));
                return Some(match self.rest().find(&close) {
                    Some(end) => {
                        let body = self.rest()[..end].to_string();
                        self.pos += end + close.len();
                        Tok::RawStr(body)
                    }
                    None => {
                        self.pos = self.text.len();
                        self.error(lo, "this raw string is never closed");
                        Tok::RawStr(String::new())
                    }
                });
            }
            if hashes == 1 && after.is_some_and(ident_start) {
                self.pos += 2;
                let name = self.take_while(ident_part).to_string();
                return Some(Tok::Ident { name, raw: true });
            }
        }
        if ident_start(c) {
            let name = self.take_while(ident_part).to_string();
            return Some(Tok::Ident { name, raw: false });
        }
        if c.is_ascii_digit() {
            return Some(self.number());
        }
        if c == '"' {
            self.bump();
            return Some(self.string(lo));
        }
        if c == '\'' {
            return self.char_or_label(lo);
        }
        for p in PUNCT {
            if self.rest().starts_with(p) {
                self.pos += p.len();
                return Some(Tok::P(p));
            }
        }
        self.bump();
        self.error(lo, format!("`{}` is not used in Ahom", c.escape_debug()));
        None
    }

    fn number(&mut self) -> Tok {
        let lo = self.pos;
        let radix = match self.rest().get(..2) {
            Some("0x") => 16,
            Some("0o") => 8,
            Some("0b") => 2,
            _ => 10,
        };
        if radix != 10 {
            self.pos += 2;
            let digits: String = self
                .take_while(|c| c.is_digit(radix) || c == '_')
                .chars()
                .filter(|&c| c != '_')
                .collect();
            let value = self.int_value(lo, &digits, radix);
            return Tok::Int { value, suffix: self.suffix(lo) };
        }
        let digit = |c: char| c.is_ascii_digit() || c == '_';
        self.take_while(digit);
        let mut float = false;
        // `1..2` is a range and `1.max(2)` a call, so a dot needs a digit after it.
        if self.peek() == Some('.') && self.peek2().is_some_and(|c| c.is_ascii_digit()) {
            float = true;
            self.bump();
            self.take_while(digit);
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            let after = &self.rest()[1..];
            let after = after.strip_prefix(['+', '-']).unwrap_or(after);
            if after.starts_with(|c: char| c.is_ascii_digit()) {
                float = true;
                self.pos = self.text.len() - after.len();
                self.take_while(digit);
            }
        }
        let text: String = self.text[lo..self.pos].chars().filter(|&c| c != '_').collect();
        let suffix = self.suffix(lo);
        if float || matches!(suffix.as_deref(), Some("f32" | "f64")) {
            return Tok::Float { text, suffix };
        }
        Tok::Int { value: self.int_value(lo, &text, 10), suffix }
    }

    fn int_value(&mut self, lo: usize, digits: &str, radix: u32) -> u128 {
        match u128::from_str_radix(digits, radix) {
            Ok(v) => v,
            Err(_) if digits.is_empty() => {
                self.error(lo, "this number has no digits");
                0
            }
            Err(_) => {
                self.error(lo, "this number does not fit in 128 bits");
                0
            }
        }
    }

    fn suffix(&mut self, lo: usize) -> Option<String> {
        let s = self.take_while(ident_part);
        if s.is_empty() {
            return None;
        }
        const OK: &[&str] = &[
            "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize",
            "f32", "f64",
        ];
        if !OK.contains(&s) {
            self.error(lo, format!("`{s}` is not a number type"));
            return None;
        }
        Some(s.to_string())
    }

    fn char_or_label(&mut self, lo: usize) -> Option<Tok> {
        self.bump();
        let c = self.peek();
        let next = self.peek2();
        if c.is_some_and(ident_start) && next != Some('\'') {
            return Some(Tok::Label(self.take_while(ident_part).to_string()));
        }
        let value = match self.bump() {
            Some('\\') => self.escape(),
            Some(c) if c != '\'' && c != '\n' => c,
            _ => {
                self.error(lo, "a character literal holds exactly one character");
                return None;
            }
        };
        if self.peek() == Some('\'') {
            self.bump();
        } else {
            self.error(lo, "this character literal is never closed");
        }
        Some(Tok::Char(value))
    }

    /// Reads the part of an escape after its backslash.
    fn escape(&mut self) -> char {
        let lo = self.pos - 1;
        match self.bump() {
            Some('n') => '\n',
            Some('r') => '\r',
            Some('t') => '\t',
            Some('0') => '\0',
            Some('\\') => '\\',
            Some('"') => '"',
            Some('\'') => '\'',
            Some('x') => {
                let hex = self.rest().get(..2).and_then(|h| u8::from_str_radix(h, 16).ok());
                match hex {
                    Some(v) if v < 0x80 => {
                        self.pos += 2;
                        v as char
                    }
                    _ => {
                        self.error(lo, "`\\x` needs two hex digits, up to `7f`");
                        '\0'
                    }
                }
            }
            Some('u') if self.peek() == Some('{') => {
                self.bump();
                let hex = self.take_while(|c| c.is_ascii_hexdigit());
                let c = u32::from_str_radix(hex, 16).ok().and_then(char::from_u32);
                if self.peek() == Some('}') {
                    self.bump();
                }
                c.unwrap_or_else(|| {
                    self.error(lo, "this is not a Unicode character");
                    '\0'
                })
            }
            _ => {
                self.error(lo, "unknown escape");
                '\0'
            }
        }
    }

    fn string(&mut self, lo: usize) -> Tok {
        let mut parts = Vec::new();
        let mut text = String::new();
        loop {
            let at = self.pos;
            match self.bump() {
                None => {
                    self.error(lo, "this string is never closed");
                    break;
                }
                Some('"') => break,
                Some('\\') if self.peek() == Some('\n') => {
                    self.take_while(char::is_whitespace);
                }
                Some('\\') => text.push(self.escape()),
                Some(c @ ('{' | '}')) if self.peek() == Some(c) => {
                    self.bump();
                    text.push(c);
                }
                Some('}') => {
                    self.error(at, "a lone `}` in a string; write `}}` for a plain brace");
                }
                Some('{') => {
                    if !text.is_empty() {
                        parts.push(StrTok::Text(std::mem::take(&mut text)));
                    }
                    if let Some(part) = self.insertion(at) {
                        parts.push(part);
                    }
                }
                Some(c) => text.push(c),
            }
        }
        if !text.is_empty() {
            parts.push(StrTok::Text(text));
        }
        Tok::Str(parts)
    }

    fn insertion(&mut self, lo: usize) -> Option<StrTok> {
        let mut tokens = Vec::new();
        let mut depth = 0usize;
        let mut debug = false;
        loop {
            let Some(t) = self.next() else {
                self.error(lo, "this insertion is never closed; write `{{` for a plain brace");
                return None;
            };
            match t.tok {
                Tok::P("{" | "(" | "[") => depth += 1,
                Tok::P("}") if depth == 0 => {
                    let end = Token { tok: Tok::Eof, span: t.span, joint: false };
                    tokens.push(end);
                    break;
                }
                Tok::P("}" | ")" | "]") => depth = depth.saturating_sub(1),
                Tok::P(":") if depth == 0 => {
                    if self.rest().starts_with("?}") {
                        self.bump();
                        debug = true;
                        continue;
                    }
                    self.error(t.span.lo as usize, "the only format here is `:?`");
                    continue;
                }
                _ => {}
            }
            tokens.push(t);
        }
        if tokens.len() == 1 {
            self.error(
                lo,
                "empty insertion; the value goes inside, as in `{x}`, and `{{}}` are plain braces",
            );
            return None;
        }
        Some(StrTok::Expr { tokens, debug })
    }
}
