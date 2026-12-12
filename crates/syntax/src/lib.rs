//! Parses Faun source text into a tree of what is written.
//!
//! [`lex`] splits a source into tokens, and [`parse`] builds a [`Module`] of
//! items and a [`Tree`](ast::Tree) of their expressions and patterns. Names
//! and literals are byte ranges into the source; nothing is resolved or
//! typed here. The tree keeps the source as written, for a formatter or a
//! linter as much as for the compiler. Nothing is desugared: the frontend
//! does that as it resolves names. Comments are whitespace between tokens,
//! where [`lex::comments`] finds them. [`parse_lenient`] serves tools that
//! read a file while it is being written.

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
mod error;
mod foreign;
mod grammar;
pub mod lex;
mod lines;
pub mod literal;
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
pub use error::{Advice, Advised, ErrorDetails, LateCheck, SyntaxError};

/// Parsing skips the rest of a file once it has this many syntax errors.
pub const ERRORS_SHOWN: usize = grammar::ERRORS_SHOWN;

/// Parse `source` into a module.
///
/// # Errors
///
/// Returns the errors [`parse_lenient`] finds, if it finds any.
pub fn parse(source: &str) -> Result<Module, Vec<SyntaxError>> {
    let (module, errors) = parse_lenient(source);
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
    parse_file(source).unwrap_or_else(|error| {
        let error = SyntaxError::new(Span::default(), error.to_string());
        (Module::default(), vec![error])
    })
}

fn parse_file(source: &str) -> Result<(Module, Vec<SyntaxError>), lex::SourceTooLarge> {
    let tokens = lex::lex(source)?;
    let file = grammar::parse(&tokens, source);
    Ok(validate(file))
}

fn validate(file: grammar::File<'_>) -> (Module, Vec<SyntaxError>) {
    let grammar::File {
        mut module,
        mut errors,
        grouping,
        tokens,
        source,
    } = file;
    // Only a complete file can be checked for invalid patterns and literals.
    if !errors.is_empty() {
        return (module, errors);
    }
    let result = grouping
        .and_then(|()| lines::validate(&module.items, &mut module.tree, source))
        .and_then(|()| literal::validate(tokens, source));
    if let Err(error) = result {
        errors.push(error);
    }
    (module, errors)
}
