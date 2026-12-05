//! Faun's syntax: source text read into a tree of what is written.
//!
//! [`lex`] splits a source into tokens, and [`parse`] reads them into a
//! [`Module`]: its items, and a [`Tree`](ast::Tree) holding every
//! expression and pattern they are written with. Names and literals are
//! byte ranges into the source; nothing is resolved or typed here.
//!
//! The tree is the source as written, for a formatter or a linter to read
//! as much as for the compiler: a block holds its lines in order, leaving
//! lines among them; parentheses and sections are nodes of their own; a
//! type's examples stay in its method block; and every node has the span
//! it is written at. Comments are space, and stand in the gaps between
//! tokens, where [`lex::comments`] finds them. Nothing is desugared: the
//! frontend does that as it resolves names.
//!
//! [`parse_lenient`] reads a source however much of it reads, each line
//! that does not an error item, for tools that read a file as it is being
//! written. [`visit`] walks what a module holds, and [`literal`] decodes
//! what a literal's text says, where a reader asks.

pub mod ast;
mod error;
mod grammar;
pub mod lex;
mod lines;
pub mod literal;
pub mod visit;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod ebnf;

pub use ast::{Module, Span};
pub use error::{Advice, Advised, ErrorDetails, SyntaxError};

/// How many syntax errors a file is read for: the rest of it is passed over
/// once there are this many.
pub const ERRORS_SHOWN: usize = grammar::ERRORS_SHOWN;

/// Read `source` into a module.
///
/// # Errors
///
/// What [`parse_lenient`] finds, where it finds anything.
pub fn parse(source: &str) -> Result<Module, Vec<SyntaxError>> {
    let (module, errors) = parse_lenient(source);
    if errors.is_empty() {
        Ok(module)
    } else {
        Err(errors)
    }
}

/// Read `source` into a module however much of it reads, with what is
/// wrong.
///
/// Each line that does not read is an [`Item::Error`](ast::Item::Error).
/// What is wrong is every line that could not be read, up to
/// [`ERRORS_SHOWN`], each with what it advises; or, where every line reads,
/// the first that makes no item, the first expression no expression may be,
/// or the first literal that does not decode.
#[must_use]
pub fn parse_lenient(source: &str) -> (Module, Vec<SyntaxError>) {
    let tokens = match lex::lex(source) {
        Ok(tokens) => tokens,
        Err(error) => {
            let lex_error = SyntaxError::new(Span::default(), error.to_string());
            return (Module::default(), vec![lex_error]);
        }
    };
    let grammar::File {
        items,
        first_error,
        mut tree,
        mut errors,
    } = grammar::file(&tokens, source);
    if !errors.is_empty() {
        if errors.len() >= ERRORS_SHOWN {
            errors.truncate(ERRORS_SHOWN);
            errors[0].advice.notes.push(format!(
                "the file is read no further than its first {ERRORS_SHOWN} errors"
            ));
        }
        return (Module { items, tree }, errors);
    }
    let first_error = first_error
        .map_or_else(|| lines::validate(&items, &mut tree, source), Err)
        .err()
        .or_else(|| {
            literal::validate(&tokens, source)
                .err()
                .map(|error| SyntaxError::new(error.span, error.message))
        });
    (Module { items, tree }, first_error.into_iter().collect())
}
