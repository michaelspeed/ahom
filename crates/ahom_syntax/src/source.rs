use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct FileId(pub u32);

/// A byte range in one file.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Span {
    pub file: FileId,
    pub lo: u32,
    pub hi: u32,
}

impl Span {
    pub fn new(file: FileId, lo: usize, hi: usize) -> Span {
        Span { file, lo: lo as u32, hi: hi as u32 }
    }

    pub fn to(self, end: Span) -> Span {
        Span { file: self.file, lo: self.lo, hi: end.hi.max(self.lo) }
    }
}

/// Positions are left out so that the debug text of two trees is equal exactly when the trees have
/// the same shape. The formatter relies on this.
impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("_")
    }
}

pub struct SourceFile {
    pub name: String,
    pub text: String,
    line_starts: Vec<usize>,
}

impl SourceFile {
    pub fn new(name: String, text: String) -> SourceFile {
        let line_starts =
            std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect();
        SourceFile { name, text, line_starts }
    }

    /// The comments with `///` above the line of an offset.
    pub fn docs(&self, offset: usize) -> String {
        let start = self.line(offset).1;
        let mut docs = Vec::new();
        for line in self.text[..start].lines().rev() {
            match line.trim() {
                l if l.starts_with("///") => {
                    docs.push(l[3..].strip_prefix(' ').unwrap_or(&l[3..]).trim_end());
                }
                l if l.starts_with("#[") => {}
                _ => break,
            }
        }
        docs.reverse();
        docs.join("\n")
    }

    /// The line of an offset, counted from 0, and where it starts.
    pub fn line(&self, offset: usize) -> (usize, usize) {
        let line = self.line_starts.partition_point(|&s| s <= offset) - 1;
        (line, self.line_starts[line])
    }
}

#[derive(Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

pub struct Position<'a> {
    pub file: &'a str,
    /// Counted from 1.
    pub line: usize,
    /// Counted from 1, in characters.
    pub column: usize,
    pub text: &'a str,
}

impl SourceMap {
    pub fn add(&mut self, name: String, text: String) -> FileId {
        self.files.push(SourceFile::new(name, text));
        FileId(self.files.len() as u32 - 1)
    }

    pub fn files(&self) -> impl Iterator<Item = (FileId, &SourceFile)> {
        self.files.iter().enumerate().map(|(i, f)| (FileId(i as u32), f))
    }

    pub fn file(&self, id: FileId) -> &SourceFile {
        &self.files[id.0 as usize]
    }

    pub fn position(&self, file: FileId, offset: u32) -> Position<'_> {
        let f = self.file(file);
        let offset = (offset as usize).min(f.text.len());
        let (line, start) = f.line(offset);
        let text = f.text[start..].lines().next().unwrap_or("");
        let column = f.text[start..offset].chars().count() + 1;
        Position { file: &f.name, line: line + 1, column, text }
    }
}
