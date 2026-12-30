//! A small layout language: a group is printed on one line if it fits, and otherwise broken.

#[derive(Clone, Debug)]
pub enum Doc {
    Text(String),
    /// A space, or a new line if the group is broken.
    Line,
    /// Nothing, or a new line if the group is broken.
    Soft,
    /// Always a new line.
    Hard,
    /// Always a new line, with an empty one before it.
    Blank,
    /// Printed only if the group is broken.
    IfBroken(&'static str),
    Group(Vec<Doc>),
    Indent(Vec<Doc>),
    Concat(Vec<Doc>),
}

pub fn text(s: impl Into<String>) -> Doc {
    Doc::Text(s.into())
}

const WIDTH: usize = 100;
const STEP: usize = 4;

fn has_hard(d: &Doc) -> bool {
    match d {
        Doc::Hard | Doc::Blank => true,
        Doc::Group(ds) | Doc::Indent(ds) | Doc::Concat(ds) => ds.iter().any(has_hard),
        _ => false,
    }
}

fn fits(mut room: isize, first: &[Doc], rest: &[(usize, bool, &Doc)]) -> bool {
    let mut stack: Vec<(bool, &Doc)> = rest.iter().map(|&(_, b, d)| (b, d)).collect();
    stack.extend(first.iter().rev().map(|d| (false, d)));
    while let Some((broken, d)) = stack.pop() {
        match d {
            Doc::Text(s) => match s.split_once('\n') {
                Some((line, _)) => return room >= line.chars().count() as isize,
                None => room -= s.chars().count() as isize,
            },
            Doc::Line | Doc::Soft if broken => return true,
            Doc::Hard | Doc::Blank => return true,
            Doc::Line => room -= 1,
            Doc::Soft => {}
            Doc::IfBroken(s) if broken => room -= s.len() as isize,
            Doc::IfBroken(_) => {}
            Doc::Group(ds) => {
                let broken = broken && has_hard(d);
                stack.extend(ds.iter().rev().map(|d| (broken, d)));
            }
            Doc::Indent(ds) | Doc::Concat(ds) => stack.extend(ds.iter().rev().map(|d| (broken, d))),
        }
        if room < 0 {
            return false;
        }
    }
    true
}

pub fn print(doc: &Doc) -> String {
    let mut out = String::new();
    let mut column = 0;
    // Each entry: indentation, whether its group is broken, and the document.
    let mut stack = vec![(0, true, doc)];
    while let Some((indent, broken, d)) = stack.pop() {
        match d {
            Doc::Text(s) => {
                if column == 0 && !s.is_empty() {
                    out.push_str(&" ".repeat(indent));
                    column = indent;
                }
                out.push_str(s);
                column = match s.rsplit_once('\n') {
                    Some((_, last)) => last.chars().count(),
                    None => column + s.chars().count(),
                };
            }
            Doc::Line if !broken => {
                out.push(' ');
                column += 1;
            }
            Doc::Soft if !broken => {}
            Doc::Line | Doc::Soft | Doc::Hard => {
                out.push('\n');
                column = 0;
            }
            Doc::Blank => {
                out.push_str("\n\n");
                column = 0;
            }
            Doc::IfBroken(s) => {
                if broken {
                    out.push_str(s);
                    column += s.len();
                }
            }
            Doc::Group(ds) => {
                let start = if column == 0 { indent } else { column };
                let broken = has_hard(d) || !fits(WIDTH as isize - start as isize, ds, &stack);
                stack.extend(ds.iter().rev().map(|d| (indent, broken, d)));
            }
            Doc::Indent(ds) => stack.extend(ds.iter().rev().map(|d| (indent + STEP, broken, d))),
            Doc::Concat(ds) => stack.extend(ds.iter().rev().map(|d| (indent, broken, d))),
        }
    }
    out
}
