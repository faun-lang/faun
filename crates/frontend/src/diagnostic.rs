//! [`Diagnostic`] renders frontend errors in the style of rustc.
//!
//! Locations resolve while the source is available so diagnostics can
//! render independently of it. Wide type mismatches move to a note to
//! keep the snippet within [`WIDTH`] columns.

use std::fmt;
use std::path::{Path, PathBuf};

use unicode_width::UnicodeWidthStr;

use crate::ast::Span;
use crate::source::Source;

/// The width matches the default terminal width used by rustc and Elm.
pub const WIDTH: usize = 80;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Types {
    pub expected: String,
    pub found: String,
}

impl Types {
    #[must_use]
    pub fn label(&self) -> String {
        format!("expected `{}`, found `{}`", self.expected, self.found)
    }

    #[must_use]
    pub fn note(&self) -> String {
        format!("expected `{}`\n   found `{}`", self.expected, self.found)
    }
}

pub const TYPES_DIFFER: &str = "expected one type, found another";

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Advice {
    pub label: String,
    /// The types are boxed to keep the common error representation small.
    pub types: Option<Box<Types>>,
    pub notes: Vec<String>,
    pub help: Vec<String>,
}

pub trait Advised: Sized {
    fn advice(&mut self) -> &mut Advice;

    #[must_use]
    fn label(mut self, label: impl Into<String>) -> Self {
        self.advice().label = label.into();
        self
    }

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

    /// Exchange the expected type and the one found.
    #[must_use]
    fn swapped(mut self) -> Self {
        match self.advice().types.take() {
            Some(types) => self.expected_found(types.found, types.expected),
            None => self,
        }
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

    #[must_use]
    fn did_you_mean(self, similar: Option<&str>) -> Self {
        match similar {
            Some(similar) => self.help(format!("did you mean `{similar}`?")),
            None => self,
        }
    }
}

pub(crate) fn counted(count: usize, noun: &str) -> String {
    if count == 1 {
        format!("1 {noun}")
    } else {
        format!("{count} {noun}s")
    }
}

pub(crate) fn given(count: usize) -> String {
    if count == 1 {
        "1 was".to_owned()
    } else {
        format!("{count} were")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub(crate) struct ModuleSite {
    pub(crate) module: crate::ModuleId,
    pub(crate) span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SiteLabel {
    pub(crate) site: ModuleSite,
    pub(crate) text: String,
}

/// What an error says, before its place is known.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Unplaced {
    message: String,
    advice: Box<Advice>,
}

impl Unplaced {
    pub(crate) fn at(self, module: crate::ModuleId, span: Span) -> PassError {
        PassError {
            message: self.message,
            at: ModuleSite { module, span },
            advice: self.advice,
            secondary: Vec::new(),
        }
    }

    pub(crate) fn at_source(self, source: &Source, span: Span) -> Diagnostic {
        Diagnostic::new(self.message)
            .at(source, span)
            .advised(*self.advice)
    }

    pub(crate) fn without_place(self) -> Diagnostic {
        Diagnostic::new(self.message).advised(*self.advice)
    }
}

impl From<String> for Unplaced {
    fn from(message: String) -> Self {
        Self {
            message,
            advice: Box::default(),
        }
    }
}

impl From<&str> for Unplaced {
    fn from(message: &str) -> Self {
        Self::from(message.to_owned())
    }
}

impl Advised for Unplaced {
    fn advice(&mut self) -> &mut Advice {
        &mut self.advice
    }
}

/// Passes record module spans so they can report errors without source text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PassError {
    pub message: String,
    pub at: ModuleSite,
    /// Boxing keeps the result small on the success path.
    pub advice: Box<Advice>,
    pub secondary: Vec<SiteLabel>,
}

impl PassError {
    pub(crate) fn at(module: crate::ModuleId, span: Span, message: impl Into<String>) -> Self {
        Unplaced::from(message.into()).at(module, span)
    }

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

    #[must_use]
    pub(crate) fn retitled(mut self, message: impl Into<String>) -> Self {
        self.message = message.into();
        self
    }

    pub(crate) fn into_diagnostic<'s>(
        self,
        source: impl Fn(crate::ModuleId) -> &'s Source,
    ) -> Diagnostic {
        let ModuleSite { module, span } = self.at;
        let diagnostic = Diagnostic::new(self.message).at(source(module), span);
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

impl Advised for PassError {
    fn advice(&mut self) -> &mut Advice {
        &mut self.advice
    }
}

const REPORT_BUG: &str = "report the bug with the program that triggers it";

/// A rule of the compiler's own that it found broken after checking.
///
/// It is not a [`PassError`] until it has a place, so a pass cannot report
/// one without.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Defect {
    rule: String,
}

pub(crate) fn defect(rule: impl Into<String>) -> Defect {
    Defect { rule: rule.into() }
}

impl Defect {
    pub(crate) fn at(self, ModuleSite { module, span }: ModuleSite) -> PassError {
        PassError::at(module, span, "this code triggers a compiler bug")
            .note(self.rule)
            .help(REPORT_BUG)
    }
}

/// The error of a step that may not know its own place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum StepError {
    Located(PassError),
    Defect(Defect),
}

impl From<PassError> for StepError {
    fn from(error: PassError) -> Self {
        Self::Located(error)
    }
}

impl From<Defect> for StepError {
    fn from(defect: Defect) -> Self {
        Self::Defect(defect)
    }
}

pub(crate) trait LocateDefect<T> {
    /// Places a defect at `site`, and leaves an error its own place.
    fn or_defect_at(self, site: ModuleSite) -> Result<T, PassError>;
}

impl<T, E: Into<StepError>> LocateDefect<T> for Result<T, E> {
    fn or_defect_at(self, site: ModuleSite) -> Result<T, PassError> {
        self.map_err(|error| match error.into() {
            StepError::Located(error) => error,
            StepError::Defect(defect) => defect.at(site),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Location {
    pub path: PathBuf,
    /// Line numbers start at one.
    pub line: usize,
    /// Columns count characters starting at one.
    pub column: usize,
    /// The source line excludes its trailing newline.
    pub text: String,
    /// Width counts at least one character on the starting line.
    pub width: usize,
}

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub location: Location,
    pub text: String,
    /// Only the primary label can supply types for the mismatch note.
    pub types: Option<Types>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    pub message: String,
    /// The primary label precedes any secondary labels.
    pub labels: Vec<Label>,
    pub notes: Vec<String>,
    pub help: Vec<String>,
    /// Related diagnostics render after this one.
    pub also: Box<[Self]>,
}

impl Diagnostic {
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            help: Vec::new(),
            also: Box::default(),
        }
    }

    #[must_use]
    pub const fn into_warning(mut self) -> Self {
        self.severity = Severity::Warning;
        self
    }

    /// Reports a broken rule of a stage that has no source locations.
    #[must_use]
    pub fn compiler_bug(rule: impl Into<String>) -> Self {
        Self::new("this program triggers a compiler bug")
            .note(rule)
            .help(REPORT_BUG)
    }

    #[must_use]
    pub fn at(self, source: &Source, span: Span) -> Self {
        let location = Location::of(source, span);
        self.at_location(location)
    }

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

    /// Places a diagnostic that has no location of its own.
    #[must_use]
    pub fn or_at(self, source: &Source, span: Span) -> Self {
        self.or_at_location(Location::of(source, span))
    }

    #[must_use]
    pub fn or_at_location(self, location: Location) -> Self {
        if self.labels.is_empty() {
            self.at_location(location)
        } else {
            self
        }
    }

    /// The label requires a primary location.
    #[must_use]
    pub fn label(mut self, text: impl Into<String>) -> Self {
        if let Some(primary) = self.labels.first_mut() {
            primary.text = text.into();
        }
        self
    }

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

    #[must_use]
    pub fn secondary(self, source: &Source, span: Span, text: impl Into<String>) -> Self {
        let location = Location::of(source, span);
        self.secondary_at(location, text)
    }

    /// A secondary label requires a primary location.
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

    #[must_use]
    pub fn location(&self) -> Option<&Location> {
        self.labels.first().map(|label| &label.location)
    }

    /// Paths beneath `base` become relative.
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
    pub fn help(mut self, help: impl Into<String>) -> Self {
        self.help.push(help.into());
        self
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

impl std::error::Error for Diagnostic {}

impl From<Diagnostic> for String {
    fn from(diagnostic: Diagnostic) -> Self {
        diagnostic.to_string()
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ModuleId;

    #[test]
    fn places_only_defects() {
        let site = |start| ModuleSite {
            module: ModuleId::FIRST,
            span: Span::new(start, start + 1),
        };
        let broken: Result<(), _> = Err(defect("a rule"));
        let error = broken.or_defect_at(site(3)).unwrap_err();
        assert_eq!(error.at, site(3));
        assert_eq!(error.advice.notes, ["a rule"]);
        assert_eq!(
            Err::<(), _>(error.clone()).or_defect_at(site(9)),
            Err(error)
        );
    }
    use crate::source::Sources;

    #[test]
    fn marks_primary_span() {
        let mut sources = Sources::default();
        let id = sources.add(
            "main.fn",
            "main! : Host => []\nmain!(host) ->\n  host.exit!(True)\n",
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

    #[test]
    fn marks_secondary_span() {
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

    #[test]
    fn groups_spans_on_one_line() {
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

    #[test]
    fn moves_wide_mismatch_to_note() {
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

    #[test]
    fn joins_adjacent_span_marks() {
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
    fn omits_snippet_without_location() {
        assert_eq!(Diagnostic::new("no entry").to_string(), "error: no entry");
    }
}
