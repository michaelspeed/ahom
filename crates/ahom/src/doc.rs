//! `ahom doc`: one page that tells what a package offers.

use ahom_check::public::Entry;
use std::collections::BTreeMap;
use std::fmt::Write;

const STYLE: &str = "\
:root { color-scheme: light dark; --ink: light-dark(#1d2329, #dfe4e8); \
--soft: light-dark(#5b6670, #98a4ae); --line: light-dark(#dde2e6, #30383f); \
--back: light-dark(#fff, #14181b); --code: light-dark(#f4f6f7, #1d2327); \
--link: light-dark(#0b6285, #7cc7e6); }
* { box-sizing: border-box; }
body { margin: 0; color: var(--ink); background: var(--back); \
font: 16px/1.6 system-ui, sans-serif; display: grid; grid-template-columns: 17rem minmax(0, 1fr); }
nav { position: sticky; top: 0; height: 100vh; overflow: auto; padding: 1.5rem 1rem; \
border-right: 1px solid var(--line); font-size: .9rem; }
nav a { display: block; padding: .15rem .5rem; overflow-wrap: anywhere; }
nav .mod { margin-top: 1rem; font-weight: 600; }
main { padding: 2rem clamp(1rem, 4vw, 3.5rem) 6rem; max-width: 60rem; }
a { color: var(--link); text-decoration: none; }
a:hover { text-decoration: underline; }
h1 { font-size: 2rem; margin: 0; line-height: 1.2; }
h2 { font-size: 1.5rem; margin: 4rem 0 .5rem; padding-top: 1rem; border-top: 1px solid var(--line); }
.version { color: var(--soft); margin: .25rem 0 2rem; }
article { margin: 2rem 0; scroll-margin-top: 1rem; }
article.part { margin-left: 1.25rem; }
pre { background: var(--code); padding: .75rem 1rem; border-radius: 6px; overflow-x: auto; \
margin: .5rem 0; font-size: .875rem; line-height: 1.55; }
code { font-family: ui-monospace, Menlo, Consolas, monospace; }
p code, li code { background: var(--code); padding: .1em .35em; border-radius: 4px; font-size: .9em; }
pre b { color: var(--link); }
input { width: 100%; font: inherit; color: inherit; background: var(--code); padding: .4rem .6rem; \
border: 1px solid var(--line); border-radius: 6px; }
.none { display: none; }
@media (max-width: 45rem) { body { display: block; } nav { position: static; height: auto; \
max-height: 40vh; border-right: 0; border-bottom: 1px solid var(--line); } }
";

/// Leaves out what does not match, as it is typed.
const SCRIPT: &str = "\
document.querySelector('input').addEventListener('input', e => {
  const words = e.target.value.toLowerCase().split(/\\s+/);
  for (const a of document.querySelectorAll('nav a')) {
    const text = a.dataset.path.toLowerCase();
    a.classList.toggle('none', !words.every(w => text.includes(w)));
  }
});
";

fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => out += "&amp;",
            '<' => out += "&lt;",
            '>' => out += "&gt;",
            '"' => out += "&quot;",
            c => out.push(c),
        }
    }
    out
}

/// Text with `code` in it.
fn inline(text: &str) -> String {
    let parts: Vec<&str> = text.split('`').collect();
    let mut out = String::new();
    for (i, p) in parts.iter().enumerate() {
        if i % 2 == 1 && i + 1 < parts.len() {
            let _ = write!(out, "<code>{}</code>", escape(p));
        } else {
            out += if i % 2 == 1 { "`" } else { "" };
            out += &escape(p);
        }
    }
    out
}

/// The part of Markdown that comments use: paragraphs, lists and blocks of code.
fn markdown(text: &str) -> String {
    let mut out = String::new();
    let (mut paragraph, mut list, mut code) = (Vec::new(), Vec::new(), None::<Vec<&str>>);
    fn flush(out: &mut String, paragraph: &mut Vec<&str>, list: &mut Vec<String>) {
        if !list.is_empty() {
            let items: String =
                list.drain(..).map(|l| format!("<li>{}</li>", inline(&l))).collect();
            let _ = writeln!(out, "<ul>{items}</ul>");
        }
        if !paragraph.is_empty() {
            let _ = writeln!(out, "<p>{}</p>", inline(&paragraph.join(" ")));
            paragraph.clear();
        }
    }
    for line in text.lines() {
        if let Some(lines) = &mut code {
            if line.trim_start().starts_with("```") {
                let _ = writeln!(out, "<pre><code>{}</code></pre>", escape(&lines.join("\n")));
                code = None;
            } else {
                lines.push(line);
            }
        } else if line.trim_start().starts_with("```") {
            flush(&mut out, &mut paragraph, &mut list);
            code = Some(Vec::new());
        } else if line.trim().is_empty() {
            flush(&mut out, &mut paragraph, &mut list);
        } else if let Some(item) = line.strip_prefix("- ") {
            if list.is_empty() {
                flush(&mut out, &mut paragraph, &mut list);
            }
            list.push(item.to_string());
        } else if let Some(last) = list.last_mut() {
            *last += " ";
            *last += line.trim();
        } else {
            paragraph.push(line.trim());
        }
    }
    flush(&mut out, &mut paragraph, &mut list);
    if let Some(lines) = code {
        let _ = writeln!(out, "<pre><code>{}</code></pre>", escape(&lines.join("\n")));
    }
    out
}

fn article(e: &Entry, names: &BTreeMap<String, String>, part: bool) -> String {
    let short = e.path.rsplit("::").next().unwrap_or(&e.path);
    let mut code = match e.kind.as_str() {
        "impl" => format!("impl {}", linked(&e.path, names)),
        k => format!("{k} <b>{}</b>{}", escape(short), linked(&e.rest, names)),
    };
    for f in &e.facts {
        let _ = write!(code, "\n    {}", linked(f, names));
    }
    let class = if part { " class=\"part\"" } else { "" };
    let id = escape(&anchor(e));
    format!(
        "<article id=\"{id}\"{class}><pre><code>{code}</code></pre>\n{}</article>\n",
        markdown(&e.docs)
    )
}

fn anchor(e: &Entry) -> String {
    format!("{}.{}", e.kind.replace(' ', "-"), e.path.replace(' ', "-"))
}

/// Code in which the names of types lead to where they are described.
fn linked(code: &str, names: &BTreeMap<String, String>) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        match names.get(word.as_str()) {
            Some(to) => {
                let _ = write!(out, "<a href=\"#{}\">{word}</a>", escape(to));
            }
            None => *out += &escape(word),
        }
        word.clear();
    };
    for c in code.chars() {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out += &escape(&c.to_string());
        }
    }
    flush(&mut word, &mut out);
    out
}

pub fn page(name: &str, version: &str, entries: &[Entry]) -> String {
    let types = ["struct", "linear struct", "enum", "trait", "type", "service"];
    let mut names = BTreeMap::new();
    for e in entries.iter().filter(|e| types.contains(&e.kind.as_str())) {
        let short = e.path.rsplit("::").next().unwrap_or(&e.path).to_string();
        names.entry(short).or_insert(anchor(e));
    }
    let modules: Vec<&Entry> = entries.iter().filter(|e| e.kind == "mod").collect();
    // The module or type that an entry belongs to.
    let above = |e: &Entry| e.path.rsplit_once("::").map_or("crate", |p| p.0).to_string();
    let is_module = |path: &str| modules.iter().any(|m| m.path == path);
    let (mut nav, mut body) = (String::new(), String::new());
    for m in &modules {
        let own: Vec<&Entry> = entries
            .iter()
            .filter(|e| !["mod", "impl"].contains(&e.kind.as_str()) && above(e) == m.path)
            .collect();
        if own.is_empty() && m.docs.is_empty() {
            continue;
        }
        let title = if m.path == "crate" { name } else { &m.path };
        let id = escape(&anchor(m));
        let _ = writeln!(
            nav,
            "<a class=\"mod\" href=\"#{id}\" data-path=\"{0}\">{0}</a>",
            escape(title)
        );
        if m.path == "crate" {
            let version =
                if version.is_empty() { String::new() } else { format!("Version {version}") };
            let _ = write!(
                body,
                "<h1 id=\"{id}\">{}</h1>\n<p class=\"version\">{}</p>\n",
                escape(title),
                escape(&version)
            );
        } else {
            let _ = writeln!(body, "<h2 id=\"{id}\">{}</h2>", escape(title));
        }
        body += &markdown(&m.docs);
        for e in own {
            let short = e.path.rsplit("::").next().unwrap_or(&e.path);
            let _ = writeln!(
                nav,
                "<a href=\"#{}\" data-path=\"{}\">{}</a>",
                escape(&anchor(e)),
                escape(&e.path),
                escape(short)
            );
            body += &article(e, &names, false);
            if e.kind == "use" {
                continue;
            }
            for p in entries.iter().filter(|p| above(p) == e.path && !is_module(&p.path)) {
                if p.kind != "impl" {
                    body += &article(p, &names, true);
                }
            }
            let of = format!(" for {short}");
            let impls = entries.iter().filter(|p| p.kind == "impl").filter(|p| {
                p.path.split_once(&of).is_some_and(|(_, rest)| {
                    !rest.starts_with(|c: char| c.is_alphanumeric() || c == '_')
                })
            });
            for p in impls {
                body += &article(p, &names, true);
            }
        }
    }
    format!(
        "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n\
         <title>{0}</title>\n<style>\n{STYLE}</style>\n</head>\n<body>\n\
         <nav aria-label=\"Items\"><input type=\"search\" placeholder=\"Search\" \
         aria-label=\"Search\">\n{nav}</nav>\n<main>\n{body}</main>\n\
         <script>\n{SCRIPT}</script>\n</body>\n</html>\n",
        escape(name)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comments_become_text() {
        let text = "Reads `a < b`.\nMore & more.\n\n- one\n  goes on\n- two\n\n```\nx < y\n```";
        let html = "<p>Reads <code>a &lt; b</code>. More &amp; more.</p>\n\
                    <ul><li>one goes on</li><li>two</li></ul>\n<pre><code>x &lt; y</code></pre>\n";
        assert_eq!(markdown(text), html);
        assert_eq!(markdown("<script>`"), "<p>&lt;script&gt;`</p>\n");
    }
}
