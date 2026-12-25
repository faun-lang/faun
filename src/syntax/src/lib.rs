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
mod brackets;
mod declarations;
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
mod patterns;
mod placement;
mod reordered;
mod unexpected;
pub mod ungrouped;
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
pub use grammar::DEEPEST;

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

/// Parse `source` for a caller that resolves its names.
///
/// The errors of a module that parses are its discarded values, which the
/// caller reports last: most follow from a name or a method that is wrong.
///
/// # Errors
///
/// Returns the errors that leave no module to resolve.
pub fn parse_to_resolve(source: &str) -> Result<(Module, Vec<SyntaxError>), Vec<SyntaxError>> {
    match parse_file(source) {
        Ok(file) if file.errors.is_empty() => Ok((file.module, file.discarded)),
        file => Err(recovered(file).1),
    }
}

fn recovered(file: Result<ParsedFile<'_>, lex::SourceTooLarge>) -> (Module, Vec<SyntaxError>) {
    match file {
        Ok(mut file) => {
            if file.errors.is_empty() {
                file.errors.extend(file.discarded.into_iter().next());
            }
            (file.module, file.errors)
        }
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
    /// Lines whose values nothing reads, looked for where nothing else fails.
    pub discarded: Vec<SyntaxError>,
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
        module,
        first_item_error,
        mut errors,
        joints,
    } = file;
    // Broken lines take precedence over errors that need a complete tree.
    if errors.is_empty() {
        errors.extend(first_item_error.or_else(|| validate_module(&module, &tokens, source).err()));
    } else {
        brackets::blame(&mut errors, &tokens, source);
    }
    let mut discarded = Vec::new();
    if errors.is_empty() {
        for discard in placement::discarded_values(&module.tree, source) {
            let mistake = foreign_line(&discard.error, &joints, &tokens, source);
            if mistake.is_some() || discard.is_certain {
                errors.push(mistake.unwrap_or(discard.error));
                break;
            }
            discarded.push(discard.error);
        }
    }
    ParsedFile {
        source,
        tokens,
        module,
        errors,
        discarded,
    }
}

/// A discarded value that shares its row with another line is most likely part
/// of one line of another language, as `f x` is.
fn foreign_line(
    discard: &SyntaxError,
    joints: &[grammar::Joint],
    tokens: &[lex::Token],
    source: &str,
) -> Option<SyntaxError> {
    joints
        .iter()
        .filter(|joint| {
            tokens[joint.at].start == discard.span.start
                || tokens[joint.at - 1].end == discard.span.end
        })
        .find_map(|joint| joint.mistake(discard, tokens, source))
}

fn validate_module(
    module: &Module,
    tokens: &[lex::Token],
    source: &str,
) -> Result<(), SyntaxError> {
    placement::validate(&module.items, &module.tree, source)?;
    reordered::validate(tokens, source)?;
    literal::validate(tokens, source)
}
