//! Parses Faun source text into a tree of what is written.
//!
//! [`lex`] splits a source into tokens, and [`parse`] builds a [`Module`] of
//! items and a [`Tree`](ast::Tree) of their expressions and patterns. Names
//! and literals are byte ranges into the source; nothing is resolved or
//! typed here. The tree keeps the source as written, for a formatter or a
//! linter as much as for the compiler. Nothing is desugared: the frontend
//! does that as it resolves names. [`parse_file`] keeps tokens, comments and
//! diagnostics available to tools even while a file is being written.

/// Defines an enum and, for a test to pin, `ALL`: its variants in order.
macro_rules! listed {
    (
        $(#[$meta:meta])*
        $visibility:vis enum $name:ident {
            $($(#[$doc:meta])* $variant:ident,)+
        }
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $visibility enum $name {
            $($(#[$doc])* $variant,)+
        }

        #[cfg(test)]
        impl $name {
            pub(crate) const ALL: &[Self] = &[$(Self::$variant,)+];
        }
    };
}

pub mod ast;
mod block_line;
mod discarded;
mod error;
mod foreign;
mod grammar;
pub mod highlight;
pub mod lex;
mod likely;
mod lines;
pub mod literal;
mod nearby;
mod reordered;
mod unexpected;
pub mod visit;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod ebnf;

/// What a test that pins a grammar invariant says when it fails.
#[cfg(test)]
const INVARIANT: &str = "this changes a grammar invariant: \
    update the README section and this number on purpose";

pub use ast::{Module, Span};
pub use error::{ErrorDetails, LateCheck, SyntaxError};

/// Parsing skips the rest of a file once it has this many syntax errors.
pub use faun_diagnostics::ERRORS_SHOWN;
use faun_diagnostics::syntax::tokens::source_too_large;

/// Parse `source` into a module.
///
/// # Errors
///
/// Returns the errors [`parse_lenient`] finds, if it finds any.
pub fn parse(source: &str) -> Result<Module, Vec<SyntaxError>> {
    let (module, errors) = recovered(parse_file(source));
    if errors.is_empty() {
        Ok(module)
    } else {
        Err(errors)
    }
}

/// Parse `source`, making each line that fails an [`ast::Item::Error`].
///
/// It reports up to [`ERRORS_SHOWN`] failed lines, else the first later error.
#[must_use]
pub fn parse_lenient(source: &str) -> (Module, Vec<SyntaxError>) {
    recovered(parse_file(source))
}

fn recovered(file: Result<ParsedFile<'_>, lex::SourceTooLarge>) -> (Module, Vec<SyntaxError>) {
    match file {
        Ok(file) => (file.module, file.errors),
        Err(lex::SourceTooLarge) => (
            Module::default(),
            vec![SyntaxError::new(Span::default(), source_too_large())],
        ),
    }
}

/// A syntax tree and its original text, including trivia between tokens.
#[derive(Debug)]
pub struct ParsedFile<'a> {
    source: &'a str,
    tokens: Vec<lex::Token>,
    pub module: Module,
    pub errors: Vec<SyntaxError>,
}

impl<'a> ParsedFile<'a> {
    #[must_use]
    pub const fn source(&self) -> &'a str {
        self.source
    }

    #[must_use]
    pub fn tokens(&self) -> &[lex::Token] {
        &self.tokens
    }

    pub fn comments(&self) -> impl Iterator<Item = Span> + '_ {
        lex::comments(self.source, &self.tokens)
    }
}

/// Recover the tree and diagnostics without resolving imports or names.
///
/// # Errors
/// Returns an error only if the source is too large for byte spans.
pub fn parse_file(source: &str) -> Result<ParsedFile<'_>, lex::SourceTooLarge> {
    let tokens = lex::lex(source)?;
    let syntax = grammar::parse(&tokens, source);
    Ok(validate(syntax, tokens, source))
}

fn validate(file: grammar::File, tokens: Vec<lex::Token>, source: &str) -> ParsedFile<'_> {
    let grammar::File {
        mut module,
        first_error,
        mut errors,
        joints,
    } = file;
    // Broken lines take precedence over errors that need a complete tree.
    if errors.is_empty() {
        let error = first_error
            .or_else(|| validate_module(&mut module, &tokens, source).err())
            .map(|error| explain_discard(error, &joints, &tokens, source));
        errors.extend(error);
    }
    ParsedFile {
        source,
        tokens,
        module,
        errors,
    }
}

/// A discarded value that shares its row with another line is most likely part
/// of one line of another language, as `f x` is.
fn explain_discard(
    error: SyntaxError,
    joints: &[grammar::Joint],
    tokens: &[lex::Token],
    source: &str,
) -> SyntaxError {
    if error.late != Some(LateCheck::DiscardedValue) {
        return error;
    }
    joints
        .iter()
        .filter(|joint| {
            tokens[joint.at].start == error.span.start || tokens[joint.at - 1].end == error.span.end
        })
        .find_map(|joint| joint.mistake(&error, tokens, source))
        .unwrap_or(error)
}

fn validate_module(
    module: &mut Module,
    tokens: &[lex::Token],
    source: &str,
) -> Result<(), SyntaxError> {
    lines::validate(&module.items, &mut module.tree, source)?;
    reordered::validate(tokens, source)?;
    literal::validate(tokens, source)
}
