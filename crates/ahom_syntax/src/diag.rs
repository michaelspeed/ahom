use crate::source::{SourceMap, Span};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub span: Span,
    pub label: String,
    pub notes: Vec<(Option<Span>, String)>,
}

impl Diagnostic {
    pub fn error(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            severity: Severity::Error,
            code,
            message: message.into(),
            span,
            label: String::new(),
            notes: Vec::new(),
        }
    }

    pub fn warning(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic { severity: Severity::Warning, ..Diagnostic::error(code, span, message) }
    }

    pub fn label(mut self, label: impl Into<String>) -> Diagnostic {
        self.label = label.into();
        self
    }

    pub fn help(mut self, text: impl Into<String>) -> Diagnostic {
        self.notes.push((None, text.into()));
        self
    }

    pub fn see(mut self, span: Span, text: impl Into<String>) -> Diagnostic {
        self.notes.push((Some(span), text.into()));
        self
    }

    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }

    pub fn render(&self, map: &SourceMap) -> String {
        let mut out = String::new();
        let kind = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        let _ = writeln!(out, "{kind}[{}]: {}", self.code, self.message);
        snippet(&mut out, map, self.span, &self.label);
        for (span, text) in &self.notes {
            match span {
                Some(span) => {
                    let _ = writeln!(out, "  note: {text}");
                    snippet(&mut out, map, *span, "");
                }
                None => {
                    let _ = writeln!(out, "  help: {text}");
                }
            }
        }
        out
    }
}

fn snippet(out: &mut String, map: &SourceMap, span: Span, label: &str) {
    let p = map.position(span.file, span.lo);
    let _ = writeln!(out, "  --> {}:{}:{}", p.file, p.line, p.column);
    let number = p.line.to_string();
    let pad = " ".repeat(number.len());
    // Tabs are kept so that the marks line up in any terminal.
    let lead: String =
        p.text.chars().take(p.column - 1).map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
    let end = map.position(span.file, span.hi);
    let width = if end.line == p.line {
        end.column.saturating_sub(p.column)
    } else {
        p.text.chars().count() + 1 - p.column.min(p.text.chars().count() + 1)
    };
    let _ = writeln!(out, " {pad} |");
    let _ = writeln!(out, " {number} | {}", p.text);
    let marks = "^".repeat(width.max(1));
    let line = format!(" {pad} | {lead}{marks} {label}");
    let _ = writeln!(out, "{}", line.trim_end());
}
