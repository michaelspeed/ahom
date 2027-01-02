//! Talks to the solver Z3, and remembers what it proved.
//!
//! Everything goes to Z3 as text. The process only starts when an answer is not known yet, so a
//! program that did not change needs no solver at all.

use std::collections::HashSet;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Mutex;

/// An expression in the solver's language.
pub type Term = std::rc::Rc<str>;

/// How much work one question may take. Unlike a time, it gives the same answer on any machine.
const EFFORT: u32 = 6_000_000;
/// The same for a guess, which is worth less.
const LITTLE: u32 = 300_000;
/// Only for a question that makes little progress for its effort.
const PATIENCE: u32 = 120_000;
/// After so many seconds, the solver ends itself. In some steps it looks at no other limit. What is
/// left to ask about a function then counts as not proved.
const LONGEST: &str = "-T:300";
/// What the solver says then.
const LATE: &str = "timeout";

pub enum Answer {
    Proved,
    /// It can be false, as far as the solver can tell. Holds the values that were asked for.
    Fails(Vec<String>),
    /// Too hard.
    Unknown,
}

/// What was proved in earlier runs, by the hash of all that leads to it.
pub struct Cache {
    known: HashSet<u128>,
    file: Option<PathBuf>,
    new: Mutex<Vec<u128>>,
}

impl Cache {
    /// Without a file, nothing is remembered.
    pub fn open(file: Option<PathBuf>) -> Cache {
        let text = file.as_ref().and_then(|f| std::fs::read_to_string(f).ok()).unwrap_or_default();
        let known = text.lines().filter_map(|l| u128::from_str_radix(l, 16).ok()).collect();
        Cache { known, file, new: Mutex::new(Vec::new()) }
    }

    /// Where a user's proofs are kept.
    pub fn usual() -> Option<PathBuf> {
        let dir = match std::env::var_os("AHOM_CACHE") {
            Some(d) => PathBuf::from(d),
            None => ahom_syntax::package::caches()?.join("ahom"),
        };
        Some(dir.join("proofs"))
    }

    /// Writes down what is new. A proof that cannot be written is only made again.
    pub fn save(&self) {
        let new = std::mem::take(&mut *self.new.lock().unwrap());
        let Some(file) = self.file.as_ref().filter(|_| !new.is_empty()) else { return };
        let mut text = String::new();
        for h in new {
            text.push_str(&format!("{h:032x}\n"));
        }
        let _ = file.parent().map(std::fs::create_dir_all);
        // It starts anew when it gets large.
        let large = std::fs::metadata(file).is_ok_and(|m| m.len() > 32 << 20);
        let mut how = std::fs::OpenOptions::new();
        how.create(true).append(!large).write(true).truncate(large);
        let _ = how.open(file).and_then(|mut f| f.write_all(text.as_bytes()));
    }
}

/// Looks for the solver: what `AHOM_Z3` names, one next to `ahom`, or one on the path.
pub fn find() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("AHOM_Z3") {
        return Some(PathBuf::from(p));
    }
    let name = format!("z3{}", std::env::consts::EXE_SUFFIX);
    let here = std::env::current_exe().ok().and_then(|p| Some(p.parent()?.join(&name)));
    let paths = std::env::var_os("PATH").unwrap_or_default();
    here.into_iter()
        .chain(std::env::split_paths(&paths).map(|p| p.join(&name)))
        .find(|p| p.is_file())
}

struct Process {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

pub struct Solver<'a> {
    z3: Option<&'a Path>,
    cache: &'a Cache,
    process: Option<Process>,
    /// What Z3 has not seen yet.
    waiting: String,
    /// Two hashes of everything that is in force, for each open scope.
    hashes: Vec<(u64, u64)>,
    /// Where `waiting` was when a scope opened, if Z3 has seen nothing of the scope.
    opened: Vec<Option<usize>>,
    /// Something is wrong with the solver, or with what it was sent. Nothing is proved after that.
    pub broken: Option<String>,
    /// The solver ended because its time was up, so it knows nothing any more.
    pub late: bool,
}

fn mix(h: (u64, u64), text: &str) -> (u64, u64) {
    let one = |seed: u64| {
        let mut s = DefaultHasher::new();
        seed.hash(&mut s);
        text.hash(&mut s);
        s.finish()
    };
    (one(h.0), one(h.1 ^ 0x9e37_79b9_7f4a_7c15))
}

impl<'a> Solver<'a> {
    pub fn new(z3: Option<&'a Path>, cache: &'a Cache) -> Solver<'a> {
        let mut s = Solver {
            z3,
            cache,
            process: None,
            waiting: String::new(),
            hashes: vec![(1, 2)],
            opened: Vec::new(),
            broken: None,
            late: false,
        };
        // The version is part of the hash, because a new one may encode programs in another way.
        s.send(&format!("; ahom {}", env!("CARGO_PKG_VERSION")));
        s.send(&format!("(set-option :timeout {PATIENCE})"));
        // Without this, it looks for models of every `forall`, which can take forever.
        s.send("(set-option :smt.mbqi false)");
        s
    }

    pub fn send(&mut self, line: &str) {
        let h = self.hashes.last_mut().unwrap();
        *h = mix(*h, line);
        self.waiting.push_str(line);
        self.waiting.push('\n');
    }

    pub fn push(&mut self) {
        self.hashes.push(*self.hashes.last().unwrap());
        self.opened.push(Some(self.waiting.len()));
        self.waiting.push_str("(push)\n");
    }

    pub fn pop(&mut self) {
        self.hashes.pop();
        match self.opened.pop().unwrap() {
            Some(at) => self.waiting.truncate(at),
            None => self.waiting.push_str("(pop)\n"),
        }
    }

    /// Whether `goal` follows from everything that was asserted. If not, `shown` are terms whose
    /// values help to see why.
    pub fn ask(&mut self, goal: &str, shown: &[Term]) -> Answer {
        self.ask_with(EFFORT, goal, shown)
    }

    /// Whether `goal` follows, if that is easy to see.
    pub fn sees(&mut self, goal: &str) -> bool {
        matches!(self.ask_with(LITTLE, goal, &[]), Answer::Proved)
    }

    fn ask_with(&mut self, effort: u32, goal: &str, shown: &[Term]) -> Answer {
        let h = mix(*self.hashes.last().unwrap(), goal);
        let key = (h.0 as u128) << 64 | h.1 as u128;
        if self.cache.known.contains(&key) {
            return Answer::Proved;
        }
        if self.late || self.broken.is_some() {
            return Answer::Unknown;
        }
        match self.query(effort, goal, shown) {
            Ok(Answer::Proved) => {
                self.cache.new.lock().unwrap().push(key);
                Answer::Proved
            }
            Ok(a) => a,
            Err(message) => {
                if message == LATE {
                    self.late = true;
                } else {
                    self.broken = Some(message);
                }
                Answer::Unknown
            }
        }
    }

    fn query(&mut self, effort: u32, goal: &str, shown: &[Term]) -> Result<Answer, String> {
        if self.process.is_none() {
            let z3 = self.z3.ok_or("the solver Z3 is missing")?;
            let mut child = Command::new(z3)
                .args([LONGEST, "-in", "-smt2"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .map_err(|e| format!("cannot start {}: {e}", z3.display()))?;
            let input = child.stdin.take().unwrap();
            let output = BufReader::new(child.stdout.take().unwrap());
            self.process = Some(Process { child, input, output });
        }
        let mut text = std::mem::take(&mut self.waiting);
        self.opened.iter_mut().for_each(|o| *o = None);
        text.push_str(&format!(
            "(set-option :rlimit {effort})\n(push)\n(assert (not {goal}))\n(check-sat)\n"
        ));
        let said = self.exchange(&text)?;
        let answer = match said.trim() {
            "unsat" => Answer::Proved,
            "sat" | "unknown" => {
                let mut values = Vec::new();
                if !shown.is_empty() {
                    let said = self.exchange(&format!("(get-value ({}))\n", shown.join(" ")))?;
                    values = answers(&said).unwrap_or_default();
                }
                // Without a model there is nothing to say about how it fails.
                if values.is_empty() && said.trim() == "unknown" {
                    Answer::Unknown
                } else {
                    Answer::Fails(values)
                }
            }
            other => return Err(format!("the solver said: {other}")),
        };
        self.waiting.push_str("(pop)\n");
        Ok(answer)
    }

    /// Sends some lines, and reads all that they lead to.
    fn exchange(&mut self, text: &str) -> Result<String, String> {
        const END: &str = "--ahom--";
        let p = self.process.as_mut().unwrap();
        let gone = |_| "the solver ended".to_string();
        // If it is gone already, the last thing that it said tells why.
        let _ = p.input.write_all(format!("{text}(echo \"{END}\")\n").as_bytes());
        let _ = p.input.flush();
        let mut out = String::new();
        loop {
            let at = out.len();
            if p.output.read_line(&mut out).map_err(gone)? == 0 {
                let late = out.trim_end().ends_with(LATE);
                return Err(if late { LATE } else { "the solver ended" }.into());
            }
            if out[at..].trim() == END {
                out.truncate(at);
                return Ok(out);
            }
        }
    }
}

/// The values in `((term value) ..)`, in order.
fn answers(text: &str) -> Option<Vec<String>> {
    let inner = text.trim().strip_prefix('(')?.strip_suffix(')')?;
    parts(inner)
        .into_iter()
        .map(|pair| {
            let pair = pair.strip_prefix('(')?.strip_suffix(')')?;
            Some(parts(pair).get(1)?.to_string())
        })
        .collect()
}

/// Cuts a text into its expressions.
pub fn parts(text: &str) -> Vec<&str> {
    let (mut out, mut depth, mut start) = (Vec::new(), 0, None);
    // Names can hold anything between two `|`.
    let mut quoted = false;
    for (i, c) in text.char_indices() {
        quoted ^= c == '|';
        if quoted {
            start.get_or_insert(i);
            continue;
        }
        let space = c.is_whitespace();
        if depth == 0 && space {
            if let Some(s) = start.take() {
                out.push(&text[s..i]);
            }
            continue;
        }
        start.get_or_insert(i);
        depth += (c == '(') as i32 - (c == ')') as i32;
        if depth == 0 && c == ')' {
            out.push(&text[start.take().unwrap()..=i]);
        }
    }
    out.extend(start.map(|s| &text[s..]));
    out
}

/// How a program would write a value: `(- 3)` is `-3`. `None` for what has no such form.
pub fn plain(value: &str) -> Option<String> {
    if let Some(n) = value.strip_prefix("(- ").and_then(|v| v.strip_suffix(')')) {
        return n.bytes().all(|b| b.is_ascii_digit()).then(|| format!("-{n}"));
    }
    let ok = value == "true" || value == "false" || value.bytes().all(|b| b.is_ascii_digit());
    ok.then(|| value.to_string())
}

// Small expressions are simplified right away, which keeps the rest short.

pub fn t(s: impl Into<String>) -> Term {
    s.into().into()
}

pub fn yes() -> Term {
    "true".into()
}

pub fn no() -> Term {
    "false".into()
}

pub fn num(n: i128) -> Term {
    if n < 0 { t(format!("(- {})", n.unsigned_abs())) } else { t(n.to_string()) }
}

/// The number that a term is, if it is just that.
pub fn as_num(s: &str) -> Option<i128> {
    plain(s)?.parse().ok()
}

pub fn not(a: &str) -> Term {
    match a {
        "true" => no(),
        "false" => yes(),
        _ => match a.strip_prefix("(not ").and_then(|a| a.strip_suffix(')')) {
            Some(inner) if parts(inner).len() == 1 => t(inner),
            _ => t(format!("(not {a})")),
        },
    }
}

fn joined(op: &str, stop: &str, skip: &str, of: impl IntoIterator<Item = Term>) -> Term {
    let mut out: Vec<Term> = Vec::new();
    for a in of {
        if &*a == stop {
            return a;
        }
        if &*a != skip && !out.contains(&a) {
            out.push(a);
        }
    }
    match &out[..] {
        [] => t(skip),
        [one] => one.clone(),
        _ => t(format!("({op} {})", out.join(" "))),
    }
}

pub fn and(of: impl IntoIterator<Item = Term>) -> Term {
    joined("and", "false", "true", of)
}

pub fn or(of: impl IntoIterator<Item = Term>) -> Term {
    joined("or", "true", "false", of)
}

pub fn implies(a: &Term, b: &Term) -> Term {
    match (&**a, &**b) {
        ("true", _) => b.clone(),
        ("false", _) | (_, "true") => yes(),
        (_, "false") => not(a),
        _ if a == b => yes(),
        _ => t(format!("(=> {a} {b})")),
    }
}

pub fn ite(c: &Term, a: &Term, b: &Term) -> Term {
    match (&**c, &**a, &**b) {
        ("true", ..) => a.clone(),
        ("false", ..) => b.clone(),
        _ if a == b => a.clone(),
        (_, "true", "false") => c.clone(),
        (_, "false", "true") => not(c),
        _ => t(format!("(ite {c} {a} {b})")),
    }
}

pub fn eq(a: &Term, b: &Term) -> Term {
    if a == b {
        return yes();
    }
    match (as_num(a), as_num(b)) {
        (Some(_), Some(_)) => no(),
        _ => t(format!("(= {a} {b})")),
    }
}

pub fn less(a: &Term, b: &Term, or_equal: bool) -> Term {
    if let (Some(x), Some(y)) = (as_num(a), as_num(b)) {
        return if x < y || or_equal && x == y { yes() } else { no() };
    }
    if a == b {
        return if or_equal { yes() } else { no() };
    }
    t(format!("({} {a} {b})", if or_equal { "<=" } else { "<" }))
}

pub fn add(a: &Term, b: &Term) -> Term {
    match (as_num(a), as_num(b)) {
        (Some(0), _) => b.clone(),
        (_, Some(0)) => a.clone(),
        (Some(x), Some(y)) if x.checked_add(y).is_some() => num(x + y),
        _ => t(format!("(+ {a} {b})")),
    }
}

pub fn sub(a: &Term, b: &Term) -> Term {
    match (as_num(a), as_num(b)) {
        (_, Some(0)) => a.clone(),
        (Some(x), Some(y)) if x.checked_sub(y).is_some() => num(x - y),
        _ if a == b => num(0),
        _ => t(format!("(- {a} {b})")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_are_read() {
        let text = "((a 5)\n (|b c| (- 3))\n ((f x) true) (s (mk 1 2)))\n";
        assert_eq!(answers(text).unwrap(), ["5", "(- 3)", "true", "(mk 1 2)"]);
        assert_eq!(plain("(- 3)").unwrap(), "-3");
        assert_eq!(plain("(mk 1 2)"), None);
    }

    #[test]
    fn small_terms_are_simplified() {
        let x: Term = "x".into();
        assert_eq!(&*and([yes(), x.clone(), x.clone()]), "x");
        assert_eq!(&*or([no(), x.clone(), yes()]), "true");
        assert_eq!(&*not(&not(&x)), "x");
        assert_eq!(&*not("(= (not a) b)"), "(not (= (not a) b))");
        assert_eq!(&*implies(&x, &no()), "(not x)");
        assert_eq!(&*less(&num(-3), &num(2), false), "true");
        assert_eq!(&*add(&num(i128::MAX), &num(1)), format!("(+ {} 1)", i128::MAX));
    }
}
