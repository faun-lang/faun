//! Errors and warnings, the code they mark, and the advice they give.
//!
//! A pass reports a [`PassError`], which has only a module's id and a span.
//! [`PassError::into_diagnostic`] looks up the path and the text of the line,
//! so a [`Diagnostic`] can be printed without the source. The types of a
//! mismatch move to a note if their label is long and would go past [`WIDTH`]
//! columns.

use std::path::{Path, PathBuf};

mod render;
mod rewrite;
mod style;

pub use render::{Class, Colored, Highlight, Paint, cells, painted, shown, visible};
pub use rewrite::{Piece, Rewrite};
use style::{DETAIL, MESSAGE, checked};

use crate::source::BYTE_ORDER_MARK;
use crate::source::Source;
use crate::source::Span;

/// The number of columns that a message is laid out for.
pub const WIDTH: usize = 80;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Types {
    pub expected: String,
    pub found: String,
    pub differing: Option<DifferingPart>,
}

/// A field or a tag in which two large types differ, such as `port: Nat`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DifferingPart {
    pub expected: String,
    pub found: String,
    /// Whether the types differ in nothing else.
    pub is_whole_difference: bool,
}

impl Types {
    fn swapped(self) -> Self {
        Self {
            expected: self.found,
            found: self.expected,
            differing: self.differing.map(|part| DifferingPart {
                expected: part.found,
                found: part.expected,
                ..part
            }),
        }
    }

    /// Returns the label for a message in which no note shows the types.
    fn label(&self) -> String {
        match &self.differing {
            Some(part) if part.is_whole_difference => part.label(),
            _ => expected_found(&self.expected, &self.found),
        }
    }

    /// Returns the label for a message in which a note shows the types.
    fn short_label(&self) -> String {
        self.differing
            .as_ref()
            .map_or_else(|| TYPES_DIFFER.to_owned(), DifferingPart::label)
    }

    fn note(&self) -> String {
        format!("expected `{}`\n   found `{}`", self.expected, self.found)
    }
}

impl DifferingPart {
    fn label(&self) -> String {
        expected_found(&self.expected, &self.found)
    }
}

fn expected_found(expected: &str, found: &str) -> String {
    format!("expected `{expected}`, found `{found}`")
}

const TYPES_DIFFER: &str = "expected one type, found another";

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Advice {
    pub(crate) label: String,
    /// The types are boxed to keep the common error representation small.
    pub(crate) types: Option<Box<Types>>,
    pub(crate) notes: Vec<String>,
    pub(crate) help: Vec<String>,
    /// Whether one change, such as an import, fixes every error in the module
    /// that has the same message.
    pub(crate) has_one_fix: bool,
}

impl Advice {
    #[must_use]
    pub fn notes(&self) -> &[String] {
        &self.notes
    }

    #[must_use]
    pub fn help(&self) -> &[String] {
        &self.help
    }
}

/// An error to which notes, help and a label can still be added.
pub trait HasAdvice: Sized {
    fn advice(&mut self) -> &mut Advice;

    /// Exchange the expected type and the one found.
    #[must_use]
    fn swapped(mut self) -> Self {
        match self.advice().types.take() {
            Some(types) => self.types(types.swapped()),
            None => self,
        }
    }

    #[must_use]
    fn did_you_mean(self, similar: Option<&str>) -> Self {
        match similar {
            Some(similar) => self.help(format!("did you mean `{similar}`?")),
            None => self,
        }
    }
}

/// The methods that add text to an error. They are private to this crate, so
/// that a pass can't write a message of its own.
pub(crate) trait Advised: HasAdvice {
    /// Marks an error that one change fixes everywhere in its module.
    /// [`PassErrors`](crate::PassErrors) then shows the first error with this
    /// message and lists the lines of the others that have no rewrite.
    #[must_use]
    fn with_one_fix(mut self) -> Self {
        self.advice().has_one_fix = true;
        self
    }

    #[must_use]
    fn label(mut self, label: impl Into<String>) -> Self {
        self.advice().label = checked(label, DETAIL);
        self
    }

    #[must_use]
    fn types(mut self, types: Types) -> Self {
        let advice = self.advice();
        advice.label = types.label();
        advice.types = Some(Box::new(types));
        self
    }

    #[must_use]
    fn note(mut self, note: impl Into<String>) -> Self {
        self.advice().notes.push(checked(note, DETAIL));
        self
    }

    #[must_use]
    fn help(mut self, help: impl Into<String>) -> Self {
        self.advice().help.push(checked(help, DETAIL));
        self
    }
}

impl<T: HasAdvice> Advised for T {}

#[must_use]
pub fn counted(count: usize, noun: &str) -> String {
    if count == 1 {
        format!("1 {noun}")
    } else {
        format!("{count} {noun}s")
    }
}

/// The names in backticks: `` `a`, `b` and `c` `` where `last` is `and`.
#[must_use]
pub fn listed(names: &[&str], last: &str) -> String {
    match names {
        [] => String::new(),
        [only] => format!("`{only}`"),
        [init @ .., end] => format!("`{}` {last} `{end}`", init.join("`, `")),
    }
}

/// Returns `ty` in backticks after the article it is read with, as in
/// `` a `Nat` `` and `` an `F32` ``.
#[must_use]
pub fn with_article(ty: &str) -> String {
    let article = if ty.starts_with(['A', 'E', 'I', 'O']) || matches!(ty, "F32" | "F64") {
        "an"
    } else {
        "a"
    };
    format!("{article} `{ty}`")
}

#[must_use]
pub fn given(count: usize) -> String {
    if count == 1 {
        "1 was".to_owned()
    } else {
        format!("{count} were")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct ModuleSite {
    pub module: crate::ModuleId,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SiteLabel {
    pub site: ModuleSite,
    pub text: String,
}

/// The text and the advice of an error that has no location yet.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Message {
    pub text: String,
    pub advice: Box<Advice>,
}

impl Message {
    pub(crate) fn new(text: impl Into<String>) -> Self {
        Self {
            text: checked(text, MESSAGE),
            advice: Box::default(),
        }
    }

    #[must_use]
    pub fn at(self, module: crate::ModuleId, span: Span) -> PassError {
        PassError {
            message: self.text,
            at: ModuleSite { module, span },
            advice: self.advice,
            secondary: Vec::new(),
            rewrite: None,
        }
    }

    #[must_use]
    pub fn at_source(self, source: &Source, span: Span) -> Diagnostic {
        Diagnostic::new(self.text)
            .at(source, span)
            .advised(*self.advice)
    }

    #[must_use]
    pub fn without_place(self) -> Diagnostic {
        Diagnostic::new(self.text).advised(*self.advice)
    }
}

impl HasAdvice for Message {
    fn advice(&mut self) -> &mut Advice {
        &mut self.advice
    }
}

/// An error at a span of a module, which a pass can report without having the
/// source text.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PassError {
    pub message: String,
    pub at: ModuleSite,
    /// Boxed so that a `Result` with this error stays small.
    pub advice: Box<Advice>,
    pub secondary: Vec<SiteLabel>,
    /// A help that shows the reader's own code with the fix applied.
    pub rewrite: Option<Box<Rewrite>>,
}

impl PassError {
    #[must_use]
    pub(crate) fn also(
        mut self,
        module: crate::ModuleId,
        span: Span,
        text: impl Into<String>,
    ) -> Self {
        self.secondary.push(SiteLabel {
            site: ModuleSite { module, span },
            text: checked(text, DETAIL),
        });
        self
    }

    /// Adds a help that shows the marked code with `suffix` after it. For the
    /// code `xs.size` and the suffix `()`, it shows `xs.size()`.
    #[must_use]
    pub(crate) fn complete(self, help: impl Into<String>, suffix: impl Into<String>) -> Self {
        let code = vec![Piece::Source(self.at.span), Piece::Text(suffix.into())];
        self.rewrite(help, code)
    }

    /// Adds a help that ends with `code`, in place of any earlier rewrite.
    #[must_use]
    pub(crate) fn rewrite(self, help: impl Into<String>, code: Vec<Piece>) -> Self {
        let help = help.into();
        self.rewritten(Rewrite { help, code })
    }

    #[must_use]
    pub fn rewritten(mut self, rewrite: Rewrite) -> Self {
        self.rewrite = Some(Box::new(rewrite));
        self
    }

    #[must_use]
    pub(crate) fn unrewritten(mut self) -> Self {
        self.rewrite = None;
        self
    }

    #[must_use]
    pub(crate) fn retitled(mut self, message: impl Into<String>) -> Self {
        self.message = checked(message, MESSAGE);
        self
    }

    pub fn into_diagnostic<'s>(self, source: impl Fn(crate::ModuleId) -> &'s Source) -> Diagnostic {
        let ModuleSite { module, span } = self.at;
        let mut advice = *self.advice;
        let help = self
            .rewrite
            .map(|rewrite| checked(rewrite.written(source(module).text()), DETAIL));
        advice.help.extend(help);
        let diagnostic = Diagnostic::new(self.message).at(source(module), span);
        let mut diagnostic = diagnostic.advised(advice);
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

impl HasAdvice for PassError {
    fn advice(&mut self) -> &mut Advice {
        &mut self.advice
    }
}

const REPORT_BUG: &str = "report the bug with the program that triggers it";

/// A rule of the compiler's own that turned out to be broken after checking.
///
/// It has no location. A pass reports a [`PassError`], so it has to call
/// [`Defect::at`] with one first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Defect {
    rule: String,
}

pub fn defect(rule: impl Into<String>) -> Defect {
    Defect { rule: rule.into() }
}

impl Defect {
    #[must_use]
    pub fn at(self, ModuleSite { module, span }: ModuleSite) -> PassError {
        let mut error = Message::new("this code triggers a compiler bug").at(module, span);
        error.advice.notes.push(self.rule);
        error.help(REPORT_BUG)
    }
}

/// An error from a step that may not know the location of its code. The caller
/// adds a location to a [`Defect`] with [`LocateDefect::or_defect_at`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepError {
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

pub trait LocateDefect<T> {
    /// Reports a defect at `site`. An error that already has a location keeps
    /// it.
    ///
    /// # Errors
    /// Returns the error with its location.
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
    /// The number of marked characters on this line, which is at least one.
    pub width: usize,
}

impl Location {
    #[must_use]
    pub fn of(source: &Source, span: Span) -> Self {
        let text = source.text();
        let start = usize::try_from(span.start).map_or(text.len(), |at| at.min(text.len()));
        let end = usize::try_from(span.end).map_or(start, |at| at.clamp(start, text.len()));
        let line_start = text[..start].rfind('\n').map_or(0, |at| at + 1);
        let line_end = text[start..].find('\n').map_or(text.len(), |at| start + at);
        let shown = |line: &str| line.trim_start_matches(BYTE_ORDER_MARK).to_owned();
        let before = shown(&text[line_start..start]);
        let covered = &text[start..end.min(line_end)];
        Self {
            path: source.name().to_path_buf(),
            line: text[..start].matches('\n').count() + 1,
            column: before.chars().count() + 1,
            text: shown(&text[line_start..line_end]),
            width: covered.chars().count().max(1),
        }
    }

    pub fn make_relative_to(&mut self, base: &Path) {
        if let Ok(relative) = self.path.strip_prefix(base) {
            self.path = relative.to_path_buf();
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
#[non_exhaustive]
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
    /// Creates an error with this message and no location. This is public for
    /// tools, which write their own messages. The compiler's are in this crate.
    ///
    /// The text for this, [`Self::secondary`], [`Self::note`] and
    /// [`Self::help`] follows `docs/diagnostics.md`. It starts with a lowercase
    /// letter and has no full stop at the end.
    ///
    /// # Panics
    /// Panics in a debug build if the message breaks a rule that is checked.
    #[must_use]
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            message: checked(message, MESSAGE),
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
        let mut diagnostic = Self::new("this program triggers a compiler bug");
        diagnostic.notes.push(rule.into());
        diagnostic.help(REPORT_BUG)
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

    /// Adds a location, unless the diagnostic already has one.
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

    /// Sets the text of the primary label. Does nothing without a location.
    #[must_use]
    pub(crate) fn label(mut self, text: impl Into<String>) -> Self {
        if let Some(primary) = self.labels.first_mut() {
            primary.text = checked(text, DETAIL);
        }
        self
    }

    #[must_use]
    pub(crate) fn advised(self, advice: Advice) -> Self {
        let mut diagnostic = self.label(advice.label);
        if let (Some(types), Some(primary)) = (advice.types, diagnostic.labels.first_mut()) {
            primary.types = Some(*types);
        }
        diagnostic.notes.extend(advice.notes);
        diagnostic.help.extend(advice.help);
        diagnostic
    }

    /// Marks other code that explains the error, with a label that describes
    /// it. This is public for tools.
    ///
    /// Does nothing if the error has no location yet.
    ///
    /// # Panics
    /// Panics as [`Self::new`] does.
    #[must_use]
    pub fn secondary(self, source: &Source, span: Span, text: impl Into<String>) -> Self {
        let location = Location::of(source, span);
        self.secondary_at(location, text)
    }

    /// Does nothing if the error has no location yet.
    #[must_use]
    pub(crate) fn secondary_at(mut self, location: Location, text: impl Into<String>) -> Self {
        if !self.labels.is_empty() {
            let text = checked(text, DETAIL);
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
            label.location.make_relative_to(base);
        }
        let also = std::mem::take(&mut self.also);
        self.also = also
            .into_iter()
            .map(|also| also.relative_to(base))
            .collect();
        self
    }

    /// Adds a statement of the fact that makes the code wrong. This is public
    /// for tools.
    ///
    /// # Panics
    /// Panics as [`Self::new`] does.
    #[must_use]
    pub fn note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(checked(note, DETAIL));
        self
    }

    /// Adds an instruction for what to type instead. This is public for tools.
    ///
    /// # Panics
    /// Panics as [`Self::new`] does.
    #[must_use]
    pub fn help(mut self, help: impl Into<String>) -> Self {
        self.help.push(checked(help, DETAIL));
        self
    }
}

impl std::error::Error for Diagnostic {}

impl From<Diagnostic> for String {
    fn from(diagnostic: Diagnostic) -> Self {
        diagnostic.to_string()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ModuleId;

    fn source(text: &str) -> Source {
        Source::detached(Path::new("main.fn"), text.to_owned())
    }

    fn mismatch(expected: &str, found: &str) -> Message {
        Message::new("mismatched types").types(Types {
            expected: expected.to_owned(),
            found: found.to_owned(),
            differing: None,
        })
    }

    #[test]
    fn a_message_is_reported_at_its_span() {
        let source = source("x = -1");
        let error = Message::new("this number is negative")
            .help("use `Int`")
            .at(ModuleId::new(0), Span::new(4, 6));
        let report = error.into_diagnostic(|_| &source);
        assert_eq!(report.location().unwrap().column, 5);
        assert_eq!(report.help, ["use `Int`"]);
    }

    #[test]
    fn wide_labels_keep_secondary_text_and_note_order() {
        let source = source("x = f(True)");
        let report = mismatch(&"A".repeat(WIDTH), "Bool")
            .at_source(&source, Span::new(6, 10))
            .secondary(&source, Span::new(4, 5), "called here")
            .note("more information")
            .help("try again");
        let plain = report.to_string();
        let colored = report.colored(|code| vec![(None, code)]).to_string();
        for output in [plain, colored] {
            assert!(output.contains(TYPES_DIFFER));
            assert!(output.contains("called here"));
            assert!(
                output.find("found `Bool`").unwrap() < output.find("more information").unwrap()
            );
            assert!(output.contains("try again"));
        }
    }

    #[test]
    fn source_controls_no_terminal() {
        let source = source("x = \"\x1b[31m\u{202e}\" 1\r\ny = 2");
        let report = Diagnostic::new("found `\x1b`")
            .at(&source, Span::new(15, 16))
            .note("one\ntwo\x07")
            .to_string();
        let shown = "error: found `␛`\n --> main.fn:1:14\n  |\n\
                     1 | x = \"␛[31m\u{fffd}\" 1\n  |              ^\n  |\n  \
                     = note: one\n          two␇";
        assert_eq!(report, shown);
    }

    #[test]
    fn places_only_defects() {
        let site = |start| ModuleSite {
            module: ModuleId::new(0),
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

    #[test]
    fn marks_primary_span() {
        let source = source("main!(host) ->\n  host.exit!(True)\n");
        let text = source.text();
        let start = text.find("True").unwrap();
        let diagnostic = Diagnostic::new("mismatched types")
            .at(&source, Span::new(start, start + 4))
            .label("expected `U8`, found `Bool`")
            .help("exit with a number");
        assert_eq!(
            diagnostic.to_string(),
            "error: mismatched types\n \
             --> main.fn:2:14\n  \
             |\n\
             2 |   host.exit!(True)\n  \
             |              ^^^^ expected `U8`, found `Bool`\n  \
             |\n  \
             = help: exit with a number"
        );
    }

    #[test]
    fn marks_secondary_span() {
        let text = "f : Nat -> Nat\nf(n) ->\n  n\n\n\n\n\n\n\nx = f(True)\n";
        let source = source(text);
        let at = |word: &str| {
            let start = text.find(word).unwrap();
            Span::new(start, start + word.len())
        };
        let diagnostic = Diagnostic::new("mismatched types")
            .at(&source, at("True"))
            .label("expected `Nat`, found `Bool`")
            .secondary(&source, at("Nat"), "expected because of this")
            .note("a number is a `Nat`");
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
             = note: a number is a `Nat`"
        );
    }

    #[test]
    fn groups_spans_on_one_line() {
        let text = "x = both!(file, file)\n";
        let source = source(text);
        let diagnostic = Diagnostic::new("used after it was used up")
            .at(&source, Span::new(16, 20))
            .label("used again here")
            .secondary(&source, Span::new(10, 14), "used up here");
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
        let text = "x = parse(\"some long text\", 12345, name)\n";
        let source = source(text);
        let start = text.find("name").unwrap();
        let span = Span::new(start, start + "name".len());
        let mismatch = |expected: &str| mismatch(expected, "Str").at_source(&source, span);
        assert_eq!(
            mismatch("Nat").to_string(),
            "error: mismatched types\n \
             --> main.fn:1:36\n  \
             |\n\
             1 | x = parse(\"some long text\", 12345, name)\n  \
             |                                    ^^^^ expected `Nat`, found `Str`"
        );
        assert_eq!(
            mismatch("(List(Nat), Nat) -> List(Nat)").to_string(),
            "error: mismatched types\n \
             --> main.fn:1:36\n  \
             |\n\
             1 | x = parse(\"some long text\", 12345, name)\n  \
             |                                    ^^^^ expected one type, found another\n  \
             |\n  \
             = note: expected `(List(Nat), Nat) -> List(Nat)`\n             \
             found `Str`"
        );
    }

    #[test]
    fn joins_adjacent_span_marks() {
        let text = "x = xs.blocks()\n";
        let source = source(text);
        let diagnostic = Diagnostic::new("`blocks` takes 1 argument, but 0 were given")
            .at(&source, Span::new(7, 13))
            .secondary(
                &source,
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
