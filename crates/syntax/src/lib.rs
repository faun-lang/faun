//! Faun's syntax: source text read into a tree.
//!
//! [`lex`] splits a source into tokens, and [`parse`] reads them into a
//! [`Module`]: its items, and a [`Tree`](ast::Tree) holding every
//! expression and pattern they are written with. Names and literals are
//! byte ranges into the source; nothing is resolved or typed here.
//!
//! [`literal`] decodes what a literal's text says, where a reader asks.

pub mod ast;
mod error;
mod grammar;
pub mod lex;
mod lines;
pub mod literal;

#[cfg(test)]
mod ebnf;

pub use ast::{Module, Span};
pub use error::{Advice, Advised, Refused, SyntaxError};

/// How many syntax errors a file is read for: the rest of it is passed over
/// once there are this many.
pub const ERRORS_SHOWN: usize = grammar::ERRORS_SHOWN;

/// Read `source` into a module.
///
/// # Errors
///
/// Every line that could not be read, up to [`ERRORS_SHOWN`], each with
/// what it advises; or, where every line reads, the first that makes no
/// item, the first expression no expression may be, or the first literal
/// that does not decode.
pub fn parse(source: &str) -> Result<Module, Vec<SyntaxError>> {
    let tokens = lex::lex(source)
        .map_err(|error| vec![SyntaxError::new(Span::default(), error.to_string())])?;
    let grammar::File {
        items,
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
        return Err(errors);
    }
    let items = items.map_err(|error| vec![error])?;
    lines::validate(&items, &mut tree, source).map_err(|error| vec![error])?;
    literal::validate(&tokens, source)
        .map_err(|error| vec![SyntaxError::new(error.span, error.message)])?;
    Ok(Module { items, tree })
}
