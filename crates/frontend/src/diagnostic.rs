//! What the frontend says when it refuses a program.
//!
//! A [`Diagnostic`] is a message, the places it points at, and what else
//! helps understand or fix it, rendered as rustc renders one: the message,
//! `path:line:column`, each line a place is on with marks under the place
//! and what is there beside them, then its notes and help. Where it
//! happened is marked `^`; other places explaining it `-`. Places are
//! resolved when the diagnostic is made, while the source is at hand, so a
//! diagnostic renders on its own. One made where no source is known
//! renders as its message. Either way it starts `error: `, as each
//! diagnostic found with it does.
//!
//! A mismatch says what was expected and what was found beside the place,
//! where that fits: when saying both there would run a line of marks past
//! [`WIDTH`] columns, the place says only that they differ, and the two
//! types are told below it, one above the other, as rustc tells long ones.
//!
//! Reading a file refuses with a syntax error, and every pass after loading
//! with a `PassError`: a place in a module rather than in a source, so it is
//! made without the sources at hand. Either gathers the same [`Advice`],
//! carried over when it is told as a diagnostic.

use std::fmt;
use std::path::{Path, PathBuf};

use unicode_width::UnicodeWidthStr;

use crate::ast::Span;
use crate::source::Source;

/// How wide a line of marks may run with a mismatch's types beside it,
/// in columns: the width of a terminal by default, which is the width
/// rustc's and Elm's messages keep to.
pub const WIDTH: usize = 80;

/// What a mismatch says, and below its snippet where that is too wide.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Types {
    pub expected: String,
    pub found: String,
}

impl Types {
    /// Said beside the place: `` expected `Nat`, found `Bool` ``.
    #[must_use]
    pub fn label(&self) -> String {
        format!("expected `{}`, found `{}`", self.expected, self.found)
    }

    /// Said below the snippet, the two types aligned.
    #[must_use]
    pub fn note(&self) -> String {
        format!("expected `{}`\n   found `{}`", self.expected, self.found)
    }
}

/// What a place says when its types are told below it instead.
pub const TYPES_DIFFER: &str = "expected one type, found another";

/// What a refusal says besides its message, gathered by a pass before the
/// source is at hand: what is at its place, what explains it, and what
/// would fix it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Advice {
    /// What is at the place; may be empty.
    pub label: String,
    /// The types a mismatch expected and found, said beside the place as
    /// its label, or below it where that is too wide. Boxed, as few
    /// refusals have them, to keep a `Result` carrying one small.
    pub types: Option<Box<Types>>,
    pub notes: Vec<String>,
    pub help: Vec<String>,
}

/// A pass's refusal, which carries [`Advice`] to its diagnostic.
pub trait Advised: Sized {
    fn advice(&mut self) -> &mut Advice;

    /// The same, saying what is at its place.
    #[must_use]
    fn label(mut self, label: impl Into<String>) -> Self {
        self.advice().label = label.into();
        self
    }

    /// The same, saying what type was expected at its place and what was
    /// found there.
    #[must_use]
    fn expected_found(mut self, expected: impl Into<String>, found: impl Into<String>) -> Self {
        let types = Types {
            expected: expected.into(),
            found: found.into(),
        };
        let advice = self.advice();
        advice.label = types.label();
        advice.types = Some(Box::new(types));
        self
    }

    #[must_use]
    fn note(mut self, note: impl Into<String>) -> Self {
        self.advice().notes.push(note.into());
        self
    }

    #[must_use]
    fn help(mut self, help: impl Into<String>) -> Self {
        self.advice().help.push(help.into());
        self
    }
}

/// `count` of `noun`, as a sentence says it: `1 argument`, `2 arguments`.
pub(crate) fn counted(count: usize, noun: &str) -> String {
    if count == 1 {
        format!("1 {noun}")
    } else {
        format!("{count} {noun}s")
    }
}

/// How many `were given`, as a sentence says it: `1 was`, `2 were`.
pub(crate) fn given(count: usize) -> String {
    if count == 1 {
        "1 was".to_owned()
    } else {
        format!("{count} were")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct ModuleSite {
    pub(crate) module: crate::ModuleId,
    pub(crate) span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SiteLabel {
    pub(crate) site: ModuleSite,
    pub(crate) text: String,
}

/// Why a pass after loading refuses a program: what it says, where, and
/// what else helps. Places are a module and a span, so a refusal is made
/// without the sources at hand and told as a [`Diagnostic`] by whoever holds
/// them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PassError {
    pub message: String,
    /// Where it happened. A refusal made where that is not known is placed
    /// by whoever knows it; one never placed is told without a place.
    pub at: Option<ModuleSite>,
    /// Boxed, as it is only filled on the way out, so a `Result` carrying
    /// the refusal stays small on the path that succeeds.
    pub advice: Box<Advice>,
    /// Other places explaining it, and what is at each.
    pub secondary: Vec<SiteLabel>,
}

impl PassError {
    /// A refusal at `span` in `module`.
    pub(crate) fn at(module: crate::ModuleId, span: Span, message: impl Into<String>) -> Self {
        Self::from(message.into()).placed(module, span)
    }

    /// The same, at `span` in `module`.
    #[must_use]
    pub(crate) const fn placed(mut self, module: crate::ModuleId, span: Span) -> Self {
        self.at = Some(ModuleSite { module, span });
        self
    }

    /// The same, saying too what is at another place explaining it.
    #[must_use]
    pub(crate) fn also(
        mut self,
        module: crate::ModuleId,
        span: Span,
        text: impl Into<String>,
    ) -> Self {
        self.secondary.push(SiteLabel {
            site: ModuleSite { module, span },
            text: text.into(),
        });
        self
    }

    /// The same, saying another thing first.
    #[must_use]
    pub(crate) fn retitled(mut self, message: impl Into<String>) -> Self {
        self.message = message.into();
        self
    }

    /// Told as a diagnostic, each place read from the source of its module.
    pub(crate) fn into_diagnostic<'s>(
        self,
        source: impl Fn(crate::ModuleId) -> &'s Source,
    ) -> Diagnostic {
        let diagnostic = Diagnostic::new(self.message);
        let diagnostic = match self.at {
            Some(ModuleSite { module, span }) => diagnostic.at(source(module), span),
            None => diagnostic,
        };
        let mut diagnostic = diagnostic.advised(*self.advice);
        for SiteLabel {
            site: ModuleSite { module, span },
            text,
        } in self.secondary
        {
            diagnostic = diagnostic.secondary(source(module), span, text);
        }
        diagnostic
    }
}

impl From<String> for PassError {
    fn from(message: String) -> Self {
        Self {
            message,
            at: None,
            advice: Box::default(),
            secondary: Vec::new(),
        }
    }
}

impl From<&str> for PassError {
    fn from(message: &str) -> Self {
        Self::from(message.to_owned())
    }
}

impl Advised for PassError {
    fn advice(&mut self) -> &mut Advice {
        &mut self.advice
    }
}

/// A span resolved against its source: where it is, and the line it is on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Location {
    pub path: PathBuf,
    /// One-based.
    pub line: usize,
    /// One-based, in characters.
    pub column: usize,
    /// The whole line the span starts on, without its newline.
    pub text: String,
    /// How many characters of that line the span covers, at least one.
    pub width: usize,
}

const DIAGNOSTIC_TAB: &str = "    ";

/// Display width after substituting each tab by four literal spaces. Source
/// locations still count characters; only the displayed snippet uses cells.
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

    /// Resolve `span` in `source`.
    #[must_use]
    pub fn of(source: &Source, span: Span) -> Self {
        let text = source.text();
        let start = usize::try_from(span.start).map_or(text.len(), |at| at.min(text.len()));
        let end = usize::try_from(span.end).map_or(start, |at| at.clamp(start, text.len()));
        let line_start = text[..start].rfind('\n').map_or(0, |at| at + 1);
        let line_end = text[start..].find('\n').map_or(text.len(), |at| start + at);
        let before = &text[line_start..start];
        let covered = &text[start..end.min(line_end)];
        Self {
            path: source.name().to_path_buf(),
            line: text[..start].matches('\n').count() + 1,
            column: before.chars().count() + 1,
            text: text[line_start..line_end].to_owned(),
            width: covered.chars().count().max(1),
        }
    }
}

/// A place a diagnostic points at, and what it says of it there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub location: Location,
    /// Written after the marks under the place; may be empty.
    pub text: String,
    /// Where it happened and is a mismatch, the types expected and found
    /// there, which `text` says unless that would be too wide.
    pub types: Option<Types>,
}

/// Why a program was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub message: String,
    /// The places it points at, where a source is known: first where it
    /// happened, marked `^`, then any others explaining it, marked `-`.
    pub labels: Vec<Label>,
    /// What else explains it.
    pub notes: Vec<String>,
    /// What would fix it.
    pub help: Vec<String>,
    /// The diagnostics found with this one, told after it: the other lines
    /// of a file that could not be read.
    pub also: Vec<Self>,
}

impl Diagnostic {
    /// A diagnostic with no place in the source.
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            help: Vec::new(),
            also: Vec::new(),
        }
    }

    /// The same, at `span` in `source`.
    #[must_use]
    pub fn at(self, source: &Source, span: Span) -> Self {
        let location = Location::of(source, span);
        self.at_location(location)
    }

    /// The same, at a place already resolved.
    #[must_use]
    pub fn at_location(mut self, location: Location) -> Self {
        let primary = Label {
            location,
            text: String::new(),
            types: None,
        };
        if self.labels.is_empty() {
            self.labels.push(primary);
        } else {
            self.labels[0] = primary;
        }
        self
    }

    /// The same, saying what is at the place it happened. Where no place is
    /// known there is nowhere to say it.
    #[must_use]
    pub fn label(mut self, text: impl Into<String>) -> Self {
        if let Some(primary) = self.labels.first_mut() {
            primary.text = text.into();
        }
        self
    }

    /// The same, with what a pass said besides its message.
    #[must_use]
    pub fn advised(self, advice: Advice) -> Self {
        let mut diagnostic = self.label(advice.label);
        if let (Some(types), Some(primary)) = (advice.types, diagnostic.labels.first_mut()) {
            primary.types = Some(*types);
        }
        diagnostic.notes.extend(advice.notes);
        diagnostic.help.extend(advice.help);
        diagnostic
    }

    /// The same, pointing too at `span` in `source`, which explains it.
    #[must_use]
    pub fn secondary(self, source: &Source, span: Span, text: impl Into<String>) -> Self {
        let location = Location::of(source, span);
        self.secondary_at(location, text)
    }

    /// The same, pointing too at a place already resolved. One given before
    /// any place it happened would be read as that place, so it is dropped.
    #[must_use]
    pub fn secondary_at(mut self, location: Location, text: impl Into<String>) -> Self {
        if !self.labels.is_empty() {
            let text = text.into();
            self.labels.push(Label {
                location,
                text,
                types: None,
            });
        }
        self
    }

    /// Where it happened, when a source is known.
    #[must_use]
    pub fn location(&self) -> Option<&Location> {
        self.labels.first().map(|label| &label.location)
    }

    /// The same, each place in it shown from `base` where it lies beneath:
    /// as a command shows paths from where it was run.
    #[must_use]
    pub fn relative_to(mut self, base: &Path) -> Self {
        for label in &mut self.labels {
            if let Ok(relative) = label.location.path.strip_prefix(base) {
                label.location.path = relative.to_path_buf();
            }
        }
        let also = std::mem::take(&mut self.also);
        self.also = also
            .into_iter()
            .map(|also| also.relative_to(base))
            .collect();
        self
    }

    /// The same, saying what type was expected where it happened and what
    /// was found there.
    #[must_use]
    pub fn expected_found(self, expected: impl Into<String>, found: impl Into<String>) -> Self {
        let types = Types {
            expected: expected.into(),
            found: found.into(),
        };
        let mut diagnostic = self.label(types.label());
        if let Some(primary) = diagnostic.labels.first_mut() {
            primary.types = Some(types);
        }
        diagnostic
    }

    #[must_use]
    pub fn note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// The same, with a mismatch whose types would run its line of marks
    /// past [`WIDTH`] columns telling them below the snippet rather than
    /// beside the place.
    fn fitted(&self, gutter: &str) -> std::borrow::Cow<'_, Self> {
        let Some((primary, Some(types))) = self.labels.first().map(|label| (label, &label.types))
        else {
            return std::borrow::Cow::Borrowed(self);
        };
        let at = &primary.location;
        // The gutter, ` | `, what is before the place, its marks, a space,
        // and the label.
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
    pub fn help(mut self, help: impl Into<String>) -> Self {
        self.help.push(help.into());
        self
    }

    /// The same, rendered for a terminal: in rustc's colours, `error` red,
    /// the message bold, the gutter and other places blue, where it
    /// happened red, and `note` and `help` green and cyan.
    #[must_use]
    pub const fn colored(&self) -> Colored<'_> {
        Colored(self)
    }

    /// Write the lines its labels are on, each followed by the marks under
    /// its places, file by file with the file it happened in first. Lines
    /// not next to each other are parted by `...`.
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
                    path.display(),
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

    /// Write its notes, then its help. One of several lines is aligned
    /// after its `note: `.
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

    /// Write it, in colour where `paint` says so.
    fn render(&self, f: &mut fmt::Formatter<'_>, paint: Paint) -> fmt::Result {
        let message = paint.with(BOLD, format_args!(": {}", self.message));
        write!(f, "{}{message}", paint.with(ERROR, "error"))?;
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
                at.path.display(),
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

/// A diagnostic rendered for a terminal; see [`Diagnostic::colored`].
#[derive(Debug)]
pub struct Colored<'a>(&'a Diagnostic);

impl fmt::Display for Colored<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.render(f, Paint::Ansi)
    }
}

/// Whether a rendering is coloured, and how text is when it is: an ANSI
/// select-graphic-rendition code around it.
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

    /// The style of a place's marks and what it says: where it happened,
    /// or another place.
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

/// rustc's colours: bold red for an error and where it happened, bold for
/// the message, bold blue for the gutter and other places, and the bright
/// colours of its `note` and `help` levels.
const ERROR: &str = "1;31";
const BOLD: &str = "1";
const GUTTER: &str = "1;34";
const NOTE: &str = "1;92";
const HELP: &str = "1;96";

/// Write the marks under one line's places. Places apart from each other
/// share a row, the rightmost saying what it is beside its marks and each
/// other below, hung from a `|`; places that overlap each get a row.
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

/// The marks under `labels`, `^` for where it happened and `-` elsewhere,
/// then `text` after them, in the style of the place that says it.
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

/// A `|` under the start of each of `labels`, the last replaced by `text`
/// where there is one.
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

impl std::error::Error for Diagnostic {}

/// A diagnostic told to someone is its rendering.
impl From<Diagnostic> for String {
    fn from(diagnostic: Diagnostic) -> Self {
        diagnostic.to_string()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::Sources;

    #[test]
    fn a_located_diagnostic_shows_its_line_and_span() {
        let mut sources = Sources::default();
        let id = sources.add(
            "main.fn",
            "main! : Host -> []\nmain!(host) ->\n  host.exit!(True)\n",
        );
        let source = sources.get(id).unwrap();
        let text = source.text();
        let start = text.find("True").unwrap();
        let diagnostic = Diagnostic::new("mismatched types")
            .at(source, Span::new(start, start + 4))
            .label("expected `U8`, found `Bool`")
            .help("exit with a number");
        assert_eq!(
            diagnostic.to_string(),
            "error: mismatched types\n \
             --> main.fn:3:14\n  \
             |\n\
             3 |   host.exit!(True)\n  \
             |              ^^^^ expected `U8`, found `Bool`\n  \
             |\n  \
             = help: exit with a number"
        );
    }

    /// Other places explaining it are marked `-`, in line order, with lines
    /// not next to each other parted by `...`, and the gutter as wide as the
    /// widest line number.
    #[test]
    fn a_diagnostic_points_too_at_what_explains_it() {
        let mut sources = Sources::default();
        let text = "f : Nat -> Nat\nf(n) ->\n  n\n\n\n\n\n\n\nx = f(True)\n";
        let id = sources.add("main.fn", text);
        let source = sources.get(id).unwrap();
        let at = |word: &str| {
            let start = text.find(word).unwrap();
            Span::new(start, start + word.len())
        };
        let diagnostic = Diagnostic::new("mismatched types")
            .at(source, at("True"))
            .label("expected `Nat`, found `Bool`")
            .secondary(source, at("Nat"), "expected because of this")
            .note("a numeral is a `Nat`");
        assert_eq!(
            diagnostic.to_string(),
            "error: mismatched types\n  \
             --> main.fn:10:7\n   \
             |\n\
             1  | f : Nat -> Nat\n   \
             |     --- expected because of this\n\
             ...\n\
             10 | x = f(True)\n   \
             |       ^^^^ expected `Nat`, found `Bool`\n   \
             |\n   \
             = note: a numeral is a `Nat`"
        );
    }

    /// Places on one line share a row of marks; the rightmost says what it
    /// is beside them, and the others below, hung from a `|`.
    #[test]
    fn places_on_one_line_share_a_row() {
        let mut sources = Sources::default();
        let text = "x = both!(file, file)\n";
        let id = sources.add("main.fn", text);
        let source = sources.get(id).unwrap();
        let diagnostic = Diagnostic::new("used after it was used up")
            .at(source, Span::new(16, 20))
            .label("used again here")
            .secondary(source, Span::new(10, 14), "used up here");
        assert_eq!(
            diagnostic.to_string(),
            "error: used after it was used up\n \
             --> main.fn:1:17\n  \
             |\n\
             1 | x = both!(file, file)\n  \
             |           ----  ^^^^ used again here\n  \
             |           |\n  \
             |           used up here"
        );
    }

    /// A mismatch whose types beside its place would run the line of marks
    /// past `WIDTH` says only that they differ there, and tells them below,
    /// aligned; one that fits says them beside it.
    #[test]
    fn a_wide_mismatch_tells_its_types_below() {
        let mut sources = Sources::default();
        let text = "x = parse(\"some long text\", 12345, name)\n";
        let id = sources.add("main.fn", text);
        let source = sources.get(id).unwrap();
        let start = text.find("name").unwrap();
        let span = Span::new(start, start + "name".len());
        let mismatch = |expected: &str| {
            Diagnostic::new("mismatched types")
                .at(source, span)
                .expected_found(expected, "Str")
        };
        assert_eq!(
            mismatch("Nat").to_string(),
            "error: mismatched types\n \
             --> main.fn:1:36\n  \
             |\n\
             1 | x = parse(\"some long text\", 12345, name)\n  \
             |                                    ^^^^ expected `Nat`, found `Str`"
        );
        assert_eq!(
            mismatch("List(Nat) -> Nat").to_string(),
            "error: mismatched types\n \
             --> main.fn:1:36\n  \
             |\n\
             1 | x = parse(\"some long text\", 12345, name)\n  \
             |                                    ^^^^ expected one type, found another\n  \
             |\n  \
             = note: expected `List(Nat) -> Nat`\n             \
             found `Str`"
        );
    }

    /// Places side by side share a row with no space between their marks,
    /// as a method's name and its argument list do.
    #[test]
    fn places_side_by_side_share_a_row() {
        let mut sources = Sources::default();
        let text = "x = xs.blocks()\n";
        let id = sources.add("main.fn", text);
        let source = sources.get(id).unwrap();
        let diagnostic = Diagnostic::new("`blocks` takes 1 argument, but 0 were given")
            .at(source, Span::new(7, 13))
            .secondary(
                source,
                Span::new(13, 15),
                "an argument of type `Nat` is missing",
            );
        assert_eq!(
            diagnostic.to_string(),
            "error: `blocks` takes 1 argument, but 0 were given\n \
             --> main.fn:1:8\n  \
             |\n\
             1 | x = xs.blocks()\n  \
             |        ^^^^^^-- an argument of type `Nat` is missing"
        );
    }

    #[test]
    fn an_unplaced_diagnostic_is_its_message() {
        assert_eq!(Diagnostic::new("no entry").to_string(), "error: no entry");
    }
}
