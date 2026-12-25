//! Render a completed diagnostic as plain or colored terminal output.

use std::fmt;
use std::path::Path;

use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

pub use code::{Class, Highlight, painted};

use super::{Diagnostic, Location, Severity, Types, WIDTH};

mod code;

const DIAGNOSTIC_TAB: &str = "    ";

/// The widest source line that is shown whole. A wider line is cut to this many
/// cells.
const LONGEST: usize = 2 * WIDTH;

/// The widest label with types that stays beside its mark even if it goes past
/// [`WIDTH`]. The types of a wider label move to a note.
const SHORT_LABEL: usize = 48;

/// The cells of a wide line that are shown before its first mark.
const BEFORE_MARK: usize = WIDTH / 2;

/// Returns the width of `text` in terminal cells. A [`Location`] counts
/// characters, and some characters are two cells wide.
pub fn cells(text: &str) -> usize {
    text.split('\t').map(UnicodeWidthStr::width).sum::<usize>()
        + text.bytes().filter(|&byte| byte == b'\t').count() * DIAGNOSTIC_TAB.len()
}

/// Replaces each control character, which a terminal would obey, and each
/// character that reorders the text around it. Newlines and tabs stay.
#[must_use]
pub fn visible(text: &str) -> String {
    text.chars()
        .map(|character| match character {
            '\n' | '\t' => character,
            '\0'..='\u{1f}' => {
                char::from_u32(0x2400 + u32::from(character)).unwrap_or(char::REPLACEMENT_CHARACTER)
            }
            '\u{7f}' => '\u{2421}',
            '\u{80}'..='\u{9f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}' => {
                char::REPLACEMENT_CHARACTER
            }
            _ => character,
        })
        .collect()
}

impl Location {
    /// Returns the line without a final `\r`, for printing. It has one
    /// character for each one in the source, so [`Location::column`] applies to
    /// it.
    fn shown_text(&self) -> String {
        visible(self.text.trim_end_matches('\r'))
    }

    fn display_marks(&self) -> (usize, usize) {
        let text = self.shown_text();
        let mut chars = text.char_indices();
        let start = chars.nth(self.column - 1).map_or(text.len(), |(at, _)| at);
        let end = chars.nth(self.width - 1).map_or(text.len(), |(at, _)| at);
        (cells(&text[..start]) + 1, cells(&text[start..end]).max(1))
    }
}

impl Diagnostic {
    fn types_below(&self, gutter: &str) -> Option<&Types> {
        let primary = self.labels.first()?;
        let types = primary.types.as_ref()?;
        let (column, width) = primary.location.display_marks();
        let wide = gutter.len() + 3 + column - 1 + width + 1 + cells(&primary.text);
        (wide > WIDTH && cells(&primary.text) > SHORT_LABEL && primary.text == types.label())
            .then_some(types)
    }

    #[must_use]
    pub const fn colored(&self, highlight: Highlight) -> Colored<'_> {
        Colored {
            diagnostic: self,
            highlight,
        }
    }

    fn write_snippets(
        &self,
        f: &mut fmt::Formatter<'_>,
        gutter: &str,
        paint: Paint,
        types_below: Option<&Types>,
    ) -> fmt::Result {
        let bar = paint.with(GUTTER, " |");
        let short_label = types_below.map(Types::short_label);
        for (index, FileLabels { path, mut labels }) in self
            .group_labels(short_label.as_deref())
            .into_iter()
            .enumerate()
        {
            labels.sort_by_key(|entry| (entry.location.line, entry.kind, entry.location.column));
            if index > 0 {
                let first = labels[0].location;
                write!(
                    f,
                    "\n{gutter}{} {}:{}:{}",
                    paint.with(GUTTER, ":::"),
                    shown(path),
                    first.line,
                    first.column
                )?;
            }
            write!(f, "\n{gutter}{bar}")?;
            let mut previous: Option<usize> = None;
            for line in labels.chunk_by_mut(|a, b| a.location.line == b.location.line) {
                let at = line[0].location;
                if previous.is_some_and(|number| at.line > number + 1) {
                    write!(f, "\n{}", paint.with(GUTTER, "..."))?;
                }
                previous = Some(at.line);
                let width = gutter.len();
                let number = paint.with(GUTTER, format_args!("{:<width$} |", at.line));
                let text = at.shown_text().replace('\t', DIAGNOSTIC_TAB);
                write!(f, "\n{number} {}", cut(&text, line).painted(&text, paint))?;
                write_marks(f, gutter, line, paint)?;
            }
        }
        Ok(())
    }

    fn group_labels<'a>(&'a self, short_label: Option<&'a str>) -> Vec<FileLabels<'a>> {
        let mut files: Vec<FileLabels<'_>> = Vec::new();
        for (index, label) in self.labels.iter().enumerate() {
            let path = label.location.path.as_path();
            let kind = if index == 0 {
                LabelKind::Primary
            } else {
                LabelKind::Secondary
            };
            let text = short_label
                .filter(|_| kind == LabelKind::Primary)
                .unwrap_or(&label.text);
            let label = SnippetLabel {
                kind,
                location: &label.location,
                text,
                marks: label.location.display_marks(),
            };
            match files.iter_mut().find(|file| file.path == path) {
                Some(file) => file.labels.push(label),
                None => files.push(FileLabels {
                    path,
                    labels: vec![label],
                }),
            }
        }
        files
    }

    fn write_footer(
        &self,
        types_below: Option<&Types>,
        f: &mut fmt::Formatter<'_>,
        gutter: &str,
        paint: Paint,
    ) -> fmt::Result {
        let equals = paint.with(GUTTER, " =");
        let type_note = types_below.map(Types::note);
        let notes = type_note
            .as_deref()
            .into_iter()
            .chain(self.notes.iter().map(String::as_str))
            .map(|note| (note, "note", NOTE));
        let help = self.help.iter().map(|help| (help.as_str(), "help", HELP));
        for (text, kind, style) in notes.chain(help) {
            let indent = " ".repeat(gutter.len() + " = : ".len() + kind.len());
            let text = visible(text).replace('\n', &format!("\n{indent}"));
            let kind = paint.with(style, kind);
            write!(f, "\n{gutter}{equals} {kind}: {text}")?;
        }
        Ok(())
    }

    fn render(&self, f: &mut fmt::Formatter<'_>, paint: Paint) -> fmt::Result {
        let message = paint.with(BOLD, format_args!(": {}", self.message));
        let severity = match self.severity {
            Severity::Error => paint.with(ERROR, "error"),
            Severity::Warning => paint.with(WARNING, "warning"),
        };
        write!(f, "{severity}{message}")?;
        let widest = self
            .labels
            .iter()
            .map(|label| label.location.line.to_string().len())
            .max();
        let gutter = " ".repeat(widest.unwrap_or(1));
        let bar = paint.with(GUTTER, " |");
        let types_below = self.types_below(&gutter);
        if let Some(at) = self.location() {
            write!(
                f,
                "\n{gutter}{} {}:{}:{}",
                paint.with(GUTTER, "-->"),
                shown(&at.path),
                at.line,
                at.column
            )?;
            self.write_snippets(f, &gutter, paint, types_below)?;
            if types_below.is_some() || !self.notes.is_empty() || !self.help.is_empty() {
                write!(f, "\n{gutter}{bar}")?;
            }
        }
        self.write_footer(types_below, f, &gutter, paint)?;
        for also in &self.also {
            write!(f, "\n\n")?;
            also.render(f, paint)?;
        }
        Ok(())
    }
}

#[derive(Debug)]
pub struct Colored<'a> {
    diagnostic: &'a Diagnostic,
    highlight: Highlight,
}

impl fmt::Display for Colored<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.diagnostic.render(f, Paint::Ansi(self.highlight))
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Paint {
    Plain,
    Ansi(Highlight),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum LabelKind {
    Primary,
    Secondary,
}

#[derive(Clone, Copy)]
struct SnippetLabel<'a> {
    kind: LabelKind,
    location: &'a Location,
    text: &'a str,
    marks: (usize, usize),
}

/// Cuts a very wide line, such as a line of data, to the part around its marks.
/// The marks move with the text, and a mark outside that part goes to its edge.
fn cut(text: &str, labels: &mut [SnippetLabel<'_>]) -> Cut {
    if cells(text) <= LONGEST {
        return Cut {
            skipped: 0,
            kept: text.chars().count(),
            before: "",
            after: "",
        };
    }
    let skipped = cells_before_marks(labels);
    let mut first_kept = None;
    let mut kept = 0;
    let mut kept_cells = 0;
    let mut at = 0;
    for (index, character) in text.chars().enumerate() {
        let end = at + character.width().unwrap_or(0);
        if at >= skipped && end <= skipped + LONGEST {
            first_kept.get_or_insert((index, at));
            kept += 1;
            kept_cells += end - at;
        }
        at = end;
    }
    let (first_kept, start) = first_kept.unwrap_or((0, skipped));
    let before = if start > 0 { "…" } else { "" };
    let after = if at > skipped + LONGEST { "…" } else { "" };
    let end = cells(before) + kept_cells + 1;
    for label in labels {
        let (column, width) = label.marks;
        let column = (column + cells(before)).saturating_sub(start).clamp(1, end);
        label.marks = (column, width.min(end - column).max(1));
    }
    Cut {
        skipped: first_kept,
        kept,
        before,
        after,
    }
}

/// Returns how many cells to leave out at the start of a wide line. The part
/// that is shown starts before the first mark that is close enough to the
/// primary one for both to fit.
fn cells_before_marks(labels: &[SnippetLabel<'_>]) -> usize {
    let columns = || labels.iter().map(|label| label.marks.0);
    let main = labels
        .iter()
        .find(|label| label.kind == LabelKind::Primary)
        .map_or_else(|| columns().min(), |label| Some(label.marks.0))
        .unwrap_or(1);
    let first = columns()
        .filter(|column| column + LONGEST / 2 >= main)
        .min()
        .unwrap_or(main);
    first.saturating_sub(1 + BEFORE_MARK)
}

/// The part of a line that is shown, in characters.
struct Cut {
    skipped: usize,
    kept: usize,
    before: &'static str,
    after: &'static str,
}

impl Cut {
    fn painted(&self, line: &str, paint: Paint) -> String {
        let code = painted(line, self.skipped, self.kept, paint);
        format!("{}{code}{}", self.before, self.after)
    }
}

struct FileLabels<'a> {
    path: &'a Path,
    labels: Vec<SnippetLabel<'a>>,
}

impl Paint {
    pub fn with(self, style: &str, text: impl fmt::Display) -> String {
        let text = visible(&text.to_string());
        match self {
            Self::Ansi(_) => format!("\x1b[{style}m{text}\x1b[0m"),
            Self::Plain => text,
        }
    }

    fn of(self, kind: LabelKind, text: impl fmt::Display) -> String {
        self.with(
            if kind == LabelKind::Primary {
                ERROR
            } else {
                GUTTER
            },
            text,
        )
    }
}

// These colors follow rustc's diagnostic palette.
const ERROR: &str = "1;31";
const WARNING: &str = "1;33";
const BOLD: &str = "1";
const GUTTER: &str = "1;34";
const NOTE: &str = "1;92";
const HELP: &str = "1;96";

fn write_marks(
    f: &mut fmt::Formatter<'_>,
    gutter: &str,
    labels: &[SnippetLabel<'_>],
    paint: Paint,
) -> fmt::Result {
    let mut labels = labels.to_vec();
    labels.sort_by_key(|entry| entry.marks.0);
    let apart = labels.windows(2).all(|pair| {
        let (left, width) = pair[0].marks;
        let (right, _) = pair[1].marks;
        left + width <= right
    });
    let bar = paint.with(GUTTER, " | ");
    if !apart {
        for entry in labels {
            write!(f, "\n{gutter}{bar}")?;
            write_row(f, &[entry], entry, paint)?;
        }
        return Ok(());
    }
    let (rightmost, hung) = labels.split_last().expect("a line has a place");
    write!(f, "\n{gutter}{bar}")?;
    write_row(f, &labels, *rightmost, paint)?;
    let hung: Vec<_> = hung.iter().filter(|entry| !entry.text.is_empty()).collect();
    if hung.is_empty() {
        return Ok(());
    }
    write!(f, "\n{gutter}{bar}")?;
    write_pipes(f, &hung, "", paint)?;
    for index in (0..hung.len()).rev() {
        write!(f, "\n{gutter}{bar}")?;
        let text = hung[index].text;
        write_pipes(f, &hung[..=index], text, paint)?;
    }
    Ok(())
}

fn write_row(
    f: &mut fmt::Formatter<'_>,
    labels: &[SnippetLabel<'_>],
    message: SnippetLabel<'_>,
    paint: Paint,
) -> fmt::Result {
    let mut written = 1;
    for &SnippetLabel {
        kind,
        marks: (column, width),
        ..
    } in labels
    {
        let mark = if kind == LabelKind::Primary { "^" } else { "-" };
        write!(
            f,
            "{}{}",
            " ".repeat(column - written),
            paint.of(kind, mark.repeat(width))
        )?;
        written = column + width;
    }
    if !message.text.is_empty() {
        write!(f, " {}", paint.of(message.kind, message.text))?;
    }
    Ok(())
}

fn write_pipes(
    f: &mut fmt::Formatter<'_>,
    labels: &[&SnippetLabel<'_>],
    text: &str,
    paint: Paint,
) -> fmt::Result {
    let mut written = 1;
    for (index, entry) in labels.iter().enumerate() {
        let (column, _) = entry.marks;
        let kind = entry.kind;
        let last = index + 1 == labels.len();
        let mark = if last && !text.is_empty() { text } else { "|" };
        write!(
            f,
            "{}{}",
            " ".repeat(column - written),
            paint.of(kind, mark)
        )?;
        written = column + 1;
    }
    Ok(())
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.render(f, Paint::Plain)
    }
}

/// Returns the path as a message shows it. An absolute path on Windows can
/// start with `\\?\`, which nobody types and many programs don't accept, so
/// that prefix is left out.
#[must_use]
pub fn shown(path: &Path) -> String {
    let path = visible(&path.display().to_string());
    if !cfg!(windows) {
        return path;
    }
    if let Some(server) = path.strip_prefix(r"\\?\UNC\") {
        return format!(r"\\{server}");
    }
    path.strip_prefix(r"\\?\").unwrap_or(&path).to_owned()
}
