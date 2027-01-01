//! Packages: a folder with a file `ahom.toml`, which names other packages that it uses.

use crate::diag::Diagnostic;
use crate::source::{SourceMap, Span};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const MANIFEST: &str = "ahom.toml";
pub const LOCK: &str = "ahom.lock";
/// The edition of the language that this compiler knows.
pub const EDITION: &str = "1";
/// What a package may be allowed to do.
pub const RIGHTS: [&str; 2] = ["unsafe", "system"];

#[derive(Clone, Debug, PartialEq)]
pub enum Origin {
    Path(PathBuf),
    /// An address and a tag, branch or commit there.
    Git(String, String),
}

#[derive(Clone, Debug)]
pub struct Dependency {
    pub name: String,
    pub span: Span,
    pub origin: Origin,
    pub allow: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Manifest {
    pub dir: PathBuf,
    pub name: String,
    pub version: String,
    pub dependencies: Vec<Dependency>,
}

enum Value {
    Text(String),
    List(Vec<String>),
    Table(Vec<(String, Span, Value)>),
}

/// The part of TOML that manifests need: tables, texts, lists of texts, and tables on one line.
struct Reader<'t> {
    text: &'t str,
    at: usize,
    whole: Span,
}

type Read<T> = Result<T, (Span, String)>;

impl Reader<'_> {
    fn span(&self, lo: usize) -> Span {
        Span::new(self.whole.file, lo, self.at.max(lo + 1).min(self.text.len()))
    }

    fn wrong<T>(&self, message: &str) -> Read<T> {
        Err((self.span(self.at), message.to_string()))
    }

    fn peek(&self) -> Option<char> {
        self.text[self.at..].chars().next()
    }

    fn eat(&mut self, c: char) -> bool {
        let found = self.peek() == Some(c);
        self.at += if found { c.len_utf8() } else { 0 };
        found
    }

    /// Skips spaces and comments, and with `lines` also ends of lines.
    fn space(&mut self, lines: bool) {
        while let Some(c) = self.peek() {
            if c == '#' {
                self.at += self.text[self.at..].find('\n').unwrap_or(self.text.len() - self.at);
            } else if c.is_whitespace() && (lines || c != '\n') {
                self.at += c.len_utf8();
            } else {
                return;
            }
        }
    }

    fn key(&mut self) -> Read<(String, Span)> {
        let start = self.at;
        while self.peek().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
            self.at += 1;
        }
        if start == self.at {
            return self.wrong("expected a name here");
        }
        Ok((self.text[start..self.at].to_string(), self.span(start)))
    }

    fn string(&mut self) -> Read<String> {
        if !self.eat('"') {
            return self.wrong("expected a text in quotes");
        }
        let mut out = String::new();
        loop {
            let Some(c) = self.peek().filter(|c| *c != '\n') else {
                return self.wrong("this text has no end");
            };
            self.at += c.len_utf8();
            match c {
                '"' => return Ok(out),
                '\\' => match self.peek() {
                    Some(c @ ('"' | '\\')) => {
                        self.at += 1;
                        out.push(c);
                    }
                    _ => return self.wrong("only `\\\"` and `\\\\` are known here"),
                },
                c => out.push(c),
            }
        }
    }

    fn value(&mut self) -> Read<Value> {
        if self.eat('[') {
            let mut out = Vec::new();
            loop {
                self.space(true);
                if self.eat(']') {
                    return Ok(Value::List(out));
                }
                out.push(self.string()?);
                self.space(true);
                if !self.eat(',') && self.peek() != Some(']') {
                    return self.wrong("expected `,` or `]`");
                }
            }
        }
        if self.eat('{') {
            let mut out = Vec::new();
            loop {
                self.space(false);
                if self.eat('}') {
                    return Ok(Value::Table(out));
                }
                out.push(self.pair()?);
                self.space(false);
                if !self.eat(',') && self.peek() != Some('}') {
                    return self.wrong("expected `,` or `}`");
                }
            }
        }
        Ok(Value::Text(self.string()?))
    }

    fn pair(&mut self) -> Read<(String, Span, Value)> {
        let (name, span) = self.key()?;
        self.space(false);
        if !self.eat('=') {
            return self.wrong("expected `=`");
        }
        self.space(false);
        Ok((name, span, self.value()?))
    }

    fn manifest(&mut self, dir: &Path) -> Read<Manifest> {
        let mut out = Manifest { dir: dir.to_path_buf(), ..Manifest::default() };
        let mut table = String::new();
        let mut edition = None;
        loop {
            self.space(true);
            if self.peek().is_none() {
                break;
            }
            if self.eat('[') {
                let (name, span) = self.key()?;
                if !["package", "dependencies"].contains(&name.as_str()) {
                    return Err((span, format!("there is no table `{name}`")));
                }
                if !self.eat(']') {
                    return self.wrong("expected `]`");
                }
                table = name;
            } else {
                let (name, span, value) = self.pair()?;
                match (table.as_str(), name.as_str(), value) {
                    ("package", "name", Value::Text(t)) => {
                        if !is_name(&t) {
                            let message = "a package is named with small letters, digits and `_`, but not like a word of the language";
                            return Err((span, message.into()));
                        }
                        out.name = t;
                    }
                    ("package", "version", Value::Text(t)) => out.version = t,
                    ("package", "edition", Value::Text(t)) => edition = Some((t, span)),
                    ("dependencies", _, Value::Table(parts)) => {
                        out.dependencies.push(dependency(dir, name, span, parts)?);
                    }
                    ("dependencies", ..) => {
                        let message = "a dependency is `{ path = \"..\" }` or `{ git = \"..\", \
                                       rev = \"..\" }`";
                        return Err((span, message.into()));
                    }
                    ("", ..) => return Err((span, "this belongs under `[package]`".into())),
                    _ => return Err((span, format!("`{name}` has no meaning here"))),
                }
            }
            self.space(false);
            if self.peek().is_some_and(|c| c != '\n') {
                return self.wrong("expected the end of the line");
            }
        }
        if out.name.is_empty() {
            return Err((self.whole, "the `[package]` has no `name`".into()));
        }
        if out.version.is_empty() {
            out.version = "0.0.0".into();
        }
        if let Some((e, span)) = edition
            && e != EDITION
        {
            let message = format!("this `ahom` only knows edition {EDITION}, and not {e}");
            return Err((span, message));
        }
        Ok(out)
    }
}

/// Whether something can be the name of a package.
pub fn is_name(t: &str) -> bool {
    let plain = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_';
    t.starts_with(|c: char| c.is_ascii_lowercase())
        && t.chars().all(plain)
        && !crate::lexer::RESERVED.contains(&t)
        && t != "std"
}

fn dependency(
    dir: &Path,
    name: String,
    span: Span,
    parts: Vec<(String, Span, Value)>,
) -> Read<Dependency> {
    if !is_name(&name) {
        return Err((span, format!("`{name}` cannot be the name of a package")));
    }
    let (mut path, mut git, mut rev, mut allow) = (None, None, None, Vec::new());
    for (key, span, value) in parts {
        match (key.as_str(), value) {
            ("path", Value::Text(t)) => path = Some(t),
            ("git", Value::Text(t)) => {
                let known = ["https://", "ssh://", "file://"].iter().any(|s| t.starts_with(s));
                // `git@host:path` is short for `ssh`.
                let short = t.starts_with("git@") && t.contains(':');
                if !known && !short || t.chars().any(char::is_whitespace) {
                    let message = "an address starts with `https://`, `ssh://` or `git@`";
                    return Err((span, message.into()));
                }
                git = Some(t);
            }
            ("rev", Value::Text(t)) => {
                let plain = |c: char| c.is_ascii_alphanumeric() || "._-/".contains(c);
                if t.is_empty() || t.starts_with('-') || !t.chars().all(plain) {
                    return Err((span, "this is not a tag, branch or commit".into()));
                }
                rev = Some(t);
            }
            ("allow", Value::List(all)) => {
                if let Some(a) = all.iter().find(|a| !RIGHTS.contains(&a.as_str())) {
                    let message =
                        format!("`{a}` cannot be allowed; there are `unsafe` and `system`");
                    return Err((span, message));
                }
                allow = all;
            }
            _ => return Err((span, format!("`{key}` has no meaning here"))),
        }
    }
    let origin = match (path, git, rev) {
        (Some(p), None, None) => Origin::Path(dir.join(p)),
        (None, Some(g), Some(r)) => Origin::Git(g, r),
        (None, Some(_), None) => {
            let message = "`rev` has to name a tag, branch or commit";
            return Err((span, message.into()));
        }
        _ => {
            return Err((
                span,
                "this needs either a `version`, a `path`, or `git` and `rev`".into(),
            ));
        }
    };
    Ok(Dependency { name, span, origin, allow })
}

/// Reads a manifest. What is wrong with it goes to `diags`.
pub fn read(
    path: &Path,
    text: String,
    map: &mut SourceMap,
    diags: &mut Vec<Diagnostic>,
) -> Option<Manifest> {
    let file = map.add(path.display().to_string(), text.clone());
    let whole = Span::new(file, 0, text.len().min(1));
    let dir = path.parent().unwrap_or(Path::new(""));
    match (Reader { text: &text, at: 0, whole }).manifest(dir) {
        Ok(m) => Some(m),
        Err((span, message)) => {
            diags.push(Diagnostic::error("E0011", span, message));
            None
        }
    }
}

/// The path of a file without any detours, if it is there.
pub fn real(path: &Path) -> Option<PathBuf> {
    let full = path.canonicalize().ok()?;
    // Windows gives a long form that few programs understand.
    let short =
        full.to_str().and_then(|p| p.strip_prefix(r"\\?\")).filter(|p| !p.starts_with("UNC"));
    Some(short.map(PathBuf::from).unwrap_or(full))
}

/// Where programs of this user keep what they can make again.
pub fn caches() -> Option<PathBuf> {
    let var = |name| std::env::var_os(name).map(PathBuf::from);
    if cfg!(windows) {
        return var("LOCALAPPDATA");
    }
    let home = var("HOME")?;
    if cfg!(target_os = "macos") {
        return Some(home.join("Library/Caches"));
    }
    Some(var("XDG_CACHE_HOME").unwrap_or(home.join(".cache")))
}

/// The folder of the package that a file belongs to.
pub fn home(file: &Path) -> Option<PathBuf> {
    let find = |file: &Path| {
        file.ancestors().skip(1).find(|d| d.join(MANIFEST).is_file()).map(Path::to_path_buf)
    };
    // Short paths read better in messages.
    find(file).or_else(|| find(&std::path::absolute(file).ok()?))
}

/// The commits that the packages of a program come from, by address and name there.
#[derive(Default, Clone, PartialEq)]
pub struct Lock(Vec<[String; 3]>);

impl Lock {
    pub fn open(dir: &Path) -> Lock {
        let text = std::fs::read_to_string(dir.join(LOCK)).unwrap_or_default();
        let line = |l: &str| {
            let words: Vec<String> = l.split_whitespace().map(str::to_string).collect();
            let all: [String; 3] = words.try_into().ok()?;
            is_commit(&all[2]).then_some(all)
        };
        Lock(text.lines().filter_map(line).collect())
    }

    fn get(&self, url: &str, rev: &str) -> Option<&str> {
        self.0.iter().find(|l| l[0] == url && l[1] == rev).map(|l| l[2].as_str())
    }

    fn text(&self) -> String {
        let mut lines: Vec<String> = self.0.iter().map(|l| l.join(" ") + "\n").collect();
        lines.sort();
        "# Written by `ahom`: where the packages come from, and their commits.\n".to_string()
            + &lines.concat()
    }
}

fn is_commit(t: &str) -> bool {
    t.len() >= 40 && t.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Where packages from elsewhere are kept.
fn cache() -> Option<PathBuf> {
    if let Some(d) = std::env::var_os("AHOM_CACHE") {
        return Some(PathBuf::from(d).join("packages"));
    }
    Some(caches()?.join("ahom").join("packages"))
}

/// Finds the folders of packages, and fetches those that are missing.
pub struct Store {
    /// The package whose lock file counts.
    root: PathBuf,
    lock: Lock,
    used: Lock,
    fetch: bool,
}

impl Store {
    /// With `fetch`, packages that are missing are fetched.
    pub fn new(root: &Path, fetch: bool) -> Store {
        Store { root: root.to_path_buf(), lock: Lock::open(root), used: Lock::default(), fetch }
    }

    pub fn folder(&mut self, d: &Dependency) -> Result<PathBuf, String> {
        let (url, rev) = match &d.origin {
            Origin::Path(p) => {
                return real(p).ok_or_else(|| format!("there is no folder {}", p.display()));
            }
            Origin::Git(url, rev) => (url, rev),
        };
        let cache = cache().ok_or("there is no place for packages; set `AHOM_CACHE`")?;
        let known = self.lock.get(url, rev).or(self.used.get(url, rev)).map(str::to_string);
        if let Some(commit) = &known {
            let dir = cache.join(commit);
            if dir.is_dir() {
                self.keep(url, rev, commit);
                return Ok(dir);
            }
        }
        if !self.fetch {
            return Err("this package is not here yet; `ahom check` fetches it".into());
        }
        let commit = fetch(url, rev, known.as_deref(), &cache)?;
        self.keep(url, rev, &commit);
        Ok(cache.join(commit))
    }

    fn keep(&mut self, url: &str, rev: &str, commit: &str) {
        if self.used.get(url, rev).is_none() {
            self.used.0.push([url.into(), rev.into(), commit.into()]);
        }
    }

    /// Writes the lock file, if it changed.
    pub fn finish(self) -> std::io::Result<()> {
        if !self.fetch || self.used == self.lock || self.used.0.is_empty() && self.lock.0.is_empty()
        {
            return Ok(());
        }
        let text = self.used.text();
        let path = self.root.join(LOCK);
        if std::fs::read_to_string(&path).is_ok_and(|t| t == text) {
            return Ok(());
        }
        std::fs::write(path, text)
    }
}

/// Fetches a commit into a folder of its name, and says which it is.
fn fetch(url: &str, rev: &str, known: Option<&str>, cache: &Path) -> Result<String, String> {
    std::fs::create_dir_all(cache).map_err(|e| format!("cannot make {}: {e}", cache.display()))?;
    let dir = cache.join(format!(".new-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!("fetching {url} at {rev}");
    let git = |args: &[&str]| -> Result<String, String> {
        let mut git = Command::new("git");
        // Hooks and other settings of the user have no say in this, and nothing asks for passwords.
        git.arg("-C").arg(&dir).args(["-c", "core.hooksPath=/dev/null"]).args(args);
        git.env("GIT_TERMINAL_PROMPT", "0").env("GIT_ALLOW_PROTOCOL", "https:ssh:file");
        let out = git.output().map_err(|e| format!("cannot run `git`: {e}"))?;
        if out.status.success() {
            return Ok(String::from_utf8_lossy(&out.stdout).trim().to_string());
        }
        let text = String::from_utf8_lossy(&out.stderr);
        Err(text.lines().last().unwrap_or("`git` failed").to_string())
    };
    let get = || {
        std::fs::create_dir(&dir).map_err(|e| format!("cannot make {}: {e}", dir.display()))?;
        git(&["init", "-q"])?;
        // Not every server gives a commit by its number.
        let by_number =
            known.is_some_and(|k| git(&["fetch", "-q", "--depth=1", "--", url, k]).is_ok());
        if !by_number {
            git(&["fetch", "-q", "--depth=1", "--", url, rev])?;
        }
        let commit = git(&["rev-parse", "FETCH_HEAD^{commit}"])?;
        if known.is_some_and(|k| k != commit) {
            return Err(format!(
                "`{rev}` is another commit now than the one in {LOCK}; `ahom update` accepts it"
            ));
        }
        git(&["checkout", "-q", "--detach", &commit])?;
        // Only the files count from here on.
        std::fs::remove_dir_all(dir.join(".git")).map_err(|e| e.to_string())?;
        let to = cache.join(&commit);
        if !to.is_dir() {
            std::fs::rename(&dir, &to).map_err(|e| format!("cannot make {}: {e}", to.display()))?;
        }
        Ok(commit)
    };
    let out = get();
    let _ = std::fs::remove_dir_all(&dir);
    out
}
