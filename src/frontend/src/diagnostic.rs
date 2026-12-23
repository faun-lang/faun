//! Structured frontend diagnostics and the source locations they refer to.
//!
//! Locations resolve while the source is available so diagnostics can
//! render independently of it. Wide type mismatches move to a note to
//! keep the snippet within [`WIDTH`] columns.

use std::path::{Path, PathBuf};

mod render;

pub(crate) use render::{Paint, cells, shown, visible};
mod rewrite;
pub use render::Colored;
pub(crate) use rewrite::{Piece, Rewrite};

use crate::ast::Span;
use crate::lex::BYTE_ORDER_MARK;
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

/// `ty` in backticks after `a` or `an`, as it is read aloud.
pub(crate) fn with_article(ty: &str) -> String {
    let article = if ty.starts_with(['A', 'E', 'I', 'O']) || matches!(ty, "F32" | "F64") {
        "an"
    } else {
        "a"
    };
    format!("{article} `{ty}`")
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
            rewrite: None,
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
    /// A help that writes the reader's own code fixed.
    pub rewrite: Option<Box<Rewrite>>,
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

    /// Add a help that writes the marked code as the reader wrote it, with
    /// `suffix` after it.
    #[must_use]
    pub(crate) fn complete(self, help: impl Into<String>, suffix: impl Into<String>) -> Self {
        let code = vec![Piece::Source(self.at.span), Piece::Text(suffix.into())];
        self.rewrite(help, code)
    }

    /// Add a help that ends in `code`. It replaces an earlier one.
    #[must_use]
    pub(crate) fn rewrite(self, help: impl Into<String>, code: Vec<Piece>) -> Self {
        let help = help.into();
        self.rewritten(Rewrite { help, code })
    }

    #[must_use]
    pub(crate) fn rewritten(mut self, rewrite: Rewrite) -> Self {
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
        self.message = message.into();
        self
    }

    pub(crate) fn into_diagnostic<'s>(
        self,
        source: impl Fn(crate::ModuleId) -> &'s Source,
    ) -> Diagnostic {
        let ModuleSite { module, span } = self.at;
        let mut advice = *self.advice;
        let help = self
            .rewrite
            .map(|rewrite| rewrite.written(source(module).text()));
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

    pub(crate) fn make_relative_to(&mut self, base: &Path) {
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
            label.location.make_relative_to(base);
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

    #[must_use]
    pub fn help(mut self, help: impl Into<String>) -> Self {
        self.help.push(help.into());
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
    use crate::{ModuleId, Sources};

    #[test]
    fn literal_advice_reaches_the_report_at_the_written_span() {
        let mut sources = Sources::default();
        let id = sources.add("main.fn", "x = -1");
        let source = sources.get(id).unwrap();
        let failure = crate::blessed::LiteralElaborationError::NegativeNat;
        let error = failure.at(ModuleId::FIRST, Span::new(4, 6));
        let report = error.into_diagnostic(|_| source);
        assert_eq!(report.location().unwrap().column, 5);
        assert_eq!(report.help, ["use `Int`, which has negative numbers"]);
    }

    #[test]
    fn wide_labels_keep_secondary_text_and_note_order() {
        let mut sources = Sources::default();
        let id = sources.add("main.fn", "x = f(True)");
        let source = sources.get(id).unwrap();
        let report = Diagnostic::new("mismatch")
            .at(source, Span::new(6, 10))
            .expected_found("A".repeat(WIDTH), "Bool")
            .secondary(source, Span::new(4, 5), "called here")
            .note("more information")
            .help("try again");
        let plain = report.to_string();
        let colored = report.colored().to_string();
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
        let mut sources = Sources::default();
        let id = sources.add("main.fn", "x = \"\x1b[31m\u{202e}\" 1\r\ny = 2");
        let source = sources.get(id).unwrap();
        let report = Diagnostic::new("found `\x1b`")
            .at(source, Span::new(15, 16))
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

    #[test]
    fn marks_primary_span() {
        let mut sources = Sources::default();
        let id = sources.add("main.fn", "main!(host) ->\n  host.exit!(True)\n");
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
