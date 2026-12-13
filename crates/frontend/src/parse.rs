use std::fmt;

use super::ast::{Module, Span};
use super::diagnostic::{Advice, Advised, Diagnostic};
use super::source::{Source, SourceId};

/// A lexical or grammatical error at a source position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub offset: usize,
    /// Where what it is about ends, which is `offset` where it is about a
    /// place rather than a stretch of text.
    pub end: usize,
    pub line: usize,
    pub column: usize,
    pub message: String,
    /// Boxed, as it is rarely more than empty, so a `Result` carrying the
    /// error stays small on the path that succeeds.
    pub advice: Box<Advice>,
    /// The errors after this one in the same source, for a parse that went
    /// on past it: each line that could not be read is one.
    pub also: Vec<Self>,
}

impl Advised for ParseError {
    fn advice(&mut self) -> &mut Advice {
        &mut self.advice
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.column, self.message)
    }
}

impl std::error::Error for ParseError {}

/// Parse a standalone Faun module.
///
/// The parser retains byte spans into `source`; it does not allocate strings
/// for names. Parsing performs no name resolution, typing, or lowering.
///
/// # Errors
///
/// Report syntax errors with one-based lines and columns, collecting those
/// found by grammar recovery. Reject invalid literals and discarded pure values.
pub fn parse(source: &str) -> Result<Module, ParseError> {
    parse_in(source, SourceId::DETACHED)
}

/// Parse source already owned by a source collection.
///
/// The returned module records `source_id`; all spans inside it are byte ranges
/// into `source`.
///
/// # Errors
///
/// Report syntax errors as [`parse`] does. Reject invalid literals and
/// discarded pure values.
///
/// # Panics
///
/// Panics only on a target whose address space cannot represent a `u32` byte
/// offset; such a target cannot hold a maximum-size accepted source.
pub fn parse_in(source: &str, source_id: SourceId) -> Result<Module, ParseError> {
    parse_watched(source, source_id, || {})
}

pub(crate) fn parse_watched(
    source: &str,
    source_id: SourceId,
    lexed: impl FnOnce(),
) -> Result<Module, ParseError> {
    let module =
        faun_syntax::parse_watched(source, lexed).map_err(|errors| parse_errors(source, errors))?;
    Ok(Module {
        source: source_id,
        items: module.items,
        tree: module.tree,
    })
}

pub(crate) fn parse_module(file: &Source) -> Result<Module, Diagnostic> {
    parse_in(file.text(), file.id()).map_err(|error| error.into_diagnostic(file))
}

fn parse_errors(source: &str, errors: Vec<faun_syntax::SyntaxError>) -> ParseError {
    let mut errors = errors.into_iter().map(|error| parse_error(source, error));
    let mut first = errors
        .next()
        .expect("a failed parse reports at least one error");
    first.also = errors.collect();
    first
}

fn parse_error(source: &str, error: faun_syntax::SyntaxError) -> ParseError {
    let error = error.into_inner();
    let offset = usize::try_from(error.span.start).expect("u32 fits usize");
    let end = usize::try_from(error.span.end).expect("u32 fits usize");
    let before = &source[..offset.min(source.len())];
    let line = before.bytes().filter(|byte| *byte == b'\n').count() + 1;
    let line_start = before.rfind('\n').map_or(0, |at| at + 1);
    let column = before[line_start..].chars().count() + 1;
    ParseError {
        offset,
        end,
        line,
        column,
        message: error.message,
        advice: Box::new(Advice {
            label: error.advice.label,
            types: None,
            notes: error.advice.notes,
            help: error.advice.help,
        }),
        also: Vec::new(),
    }
}

impl ParseError {
    pub(crate) fn into_diagnostic(self, file: &Source) -> Diagnostic {
        let mut diagnostic = Diagnostic::new(self.message)
            .at(file, Span::new(self.offset, self.end))
            .advised(*self.advice);
        diagnostic.also = self
            .also
            .into_iter()
            .map(|error| error.into_diagnostic(file))
            .collect();
        diagnostic
    }
}
