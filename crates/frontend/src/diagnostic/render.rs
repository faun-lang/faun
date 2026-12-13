//! Render a completed diagnostic as plain or colored terminal output.

use std::fmt;
use std::path::Path;

use unicode_width::UnicodeWidthStr;

use super::{Diagnostic, Label, Location, Severity, TYPES_DIFFER, WIDTH};

const DIAGNOSTIC_TAB: &str = "    ";

// Locations count characters, but snippets use display cells.
fn cells(text: &str) -> usize {
    text.split('\t').map(UnicodeWidthStr::width).sum::<usize>()
        + text.bytes().filter(|&byte| byte == b'\t').count() * DIAGNOSTIC_TAB.len()
}

impl Location {
    fn display_marks(&self) -> (usize, usize) {
        let mut chars = self.text.char_indices();
        let start = chars
            .nth(self.column - 1)
            .map_or(self.text.len(), |(at, _)| at);
        let end = chars
            .nth(self.width - 1)
            .map_or(self.text.len(), |(at, _)| at);
        (
            cells(&self.text[..start]) + 1,
            cells(&self.text[start..end]).max(1),
        )
    }
}

impl Diagnostic {
    fn fitted(&self, gutter: &str) -> std::borrow::Cow<'_, Self> {
        let Some((primary, Some(types))) = self.labels.first().map(|label| (label, &label.types))
        else {
            return std::borrow::Cow::Borrowed(self);
        };
        let at = &primary.location;
        let (column, width) = at.display_marks();
        let wide = gutter.len() + 3 + column - 1 + width + 1 + cells(&primary.text);
        if primary.text != types.label() || wide <= WIDTH {
            return std::borrow::Cow::Borrowed(self);
        }
        let mut fitted = self.clone();
        TYPES_DIFFER.clone_into(&mut fitted.labels[0].text);
        fitted.notes.insert(0, types.note());
        std::borrow::Cow::Owned(fitted)
    }

    #[must_use]
    pub const fn colored(&self) -> Colored<'_> {
        Colored(self)
    }

    fn write_snippets(
        &self,
        f: &mut fmt::Formatter<'_>,
        gutter: &str,
        paint: Paint,
    ) -> fmt::Result {
        let bar = paint.with(GUTTER, " |");
        for (index, FileLabels { path, mut labels }) in self.group_labels().into_iter().enumerate()
        {
            labels.sort_by_key(|entry| {
                (
                    entry.label.location.line,
                    entry.kind,
                    entry.label.location.column,
                )
            });
            if index > 0 {
                let first = &labels[0].label.location;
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
            for line in labels.chunk_by(|a, b| a.label.location.line == b.label.location.line) {
                let at = &line[0].label.location;
                if previous.is_some_and(|number| at.line > number + 1) {
                    write!(f, "\n{}", paint.with(GUTTER, "..."))?;
                }
                previous = Some(at.line);
                let width = gutter.len();
                let number = paint.with(GUTTER, format_args!("{:<width$} |", at.line));
                write!(f, "\n{number} {}", at.text.replace('\t', DIAGNOSTIC_TAB))?;
                write_marks(f, gutter, line, paint)?;
            }
        }
        Ok(())
    }

    fn group_labels(&self) -> Vec<FileLabels<'_>> {
        let mut files: Vec<FileLabels<'_>> = Vec::new();
        for (index, label) in self.labels.iter().enumerate() {
            let path = label.location.path.as_path();
            let kind = if index == 0 {
                LabelKind::Primary
            } else {
                LabelKind::Secondary
            };
            let label = SnippetLabel { kind, label };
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

    fn write_footer(&self, f: &mut fmt::Formatter<'_>, gutter: &str, paint: Paint) -> fmt::Result {
        let equals = paint.with(GUTTER, " =");
        let notes = self.notes.iter().map(|note| (note, "note", NOTE));
        let help = self.help.iter().map(|help| (help, "help", HELP));
        for (text, kind, style) in notes.chain(help) {
            let indent = " ".repeat(gutter.len() + " = : ".len() + kind.len());
            let text = text.replace('\n', &format!("\n{indent}"));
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
        let fitted = self.fitted(&gutter);
        let this = fitted.as_ref();
        if let Some(at) = this.location() {
            write!(
                f,
                "\n{gutter}{} {}:{}:{}",
                paint.with(GUTTER, "-->"),
                shown(&at.path),
                at.line,
                at.column
            )?;
            this.write_snippets(f, &gutter, paint)?;
            if !this.notes.is_empty() || !this.help.is_empty() {
                write!(f, "\n{gutter}{bar}")?;
            }
        }
        this.write_footer(f, &gutter, paint)?;
        for also in &self.also {
            write!(f, "\n\n")?;
            also.render(f, paint)?;
        }
        Ok(())
    }
}

#[derive(Debug)]
pub struct Colored<'a>(&'a Diagnostic);

impl fmt::Display for Colored<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.render(f, Paint::Ansi)
    }
}

#[derive(Clone, Copy)]
enum Paint {
    Plain,
    Ansi,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum LabelKind {
    Primary,
    Secondary,
}

#[derive(Clone, Copy)]
struct SnippetLabel<'a> {
    kind: LabelKind,
    label: &'a Label,
}

struct FileLabels<'a> {
    path: &'a Path,
    labels: Vec<SnippetLabel<'a>>,
}

impl Paint {
    fn with(self, style: &str, text: impl fmt::Display) -> String {
        if matches!(self, Self::Ansi) {
            format!("\x1b[{style}m{text}\x1b[0m")
        } else {
            text.to_string()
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
    labels.sort_by_key(|entry| entry.label.location.display_marks().0);
    let apart = labels.windows(2).all(|pair| {
        let (left, width) = pair[0].label.location.display_marks();
        let (right, _) = pair[1].label.location.display_marks();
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
    let hung: Vec<_> = hung
        .iter()
        .filter(|entry| !entry.label.text.is_empty())
        .collect();
    if hung.is_empty() {
        return Ok(());
    }
    write!(f, "\n{gutter}{bar}")?;
    write_pipes(f, &hung, "", paint)?;
    for index in (0..hung.len()).rev() {
        write!(f, "\n{gutter}{bar}")?;
        let text = &hung[index].label.text;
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
    for SnippetLabel { kind, label } in labels {
        let (column, width) = label.location.display_marks();
        let mark = if *kind == LabelKind::Primary {
            "^"
        } else {
            "-"
        };
        write!(
            f,
            "{}{}",
            " ".repeat(column - written),
            paint.of(*kind, mark.repeat(width))
        )?;
        written = column + width;
    }
    if !message.label.text.is_empty() {
        write!(f, " {}", paint.of(message.kind, &message.label.text))?;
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
    for (index, SnippetLabel { kind, label }) in labels.iter().enumerate() {
        let (column, _) = label.location.display_marks();
        let last = index + 1 == labels.len();
        let mark = if last && !text.is_empty() { text } else { "|" };
        write!(
            f,
            "{}{}",
            " ".repeat(column - written),
            paint.of(*kind, mark)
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

/// Windows makes a path absolute by a prefix, `\\?\`, that no reader wrote and
/// many programs do not take.
fn shown(path: &Path) -> String {
    let path = path.display().to_string();
    if !cfg!(windows) {
        return path;
    }
    if let Some(server) = path.strip_prefix(r"\\?\UNC\") {
        return format!(r"\\{server}");
    }
    path.strip_prefix(r"\\?\").unwrap_or(&path).to_owned()
}
