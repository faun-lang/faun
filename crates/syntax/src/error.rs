//! Errors from parsing a source: a [`SyntaxError`] at a span, with its
//! [`Advice`].

use super::ast::Span;

/// What an error reports besides its message: notes explain it, and help
/// says what would fix it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Advice {
    /// Describes what is at the span. It may be empty.
    pub label: String,
    pub notes: Vec<String>,
    pub help: Vec<String>,
}

/// An error that carries [`Advice`], added while the error is built.
pub trait Advised: Sized {
    fn advice(&mut self) -> &mut Advice;

    #[must_use]
    fn label(mut self, label: impl Into<String>) -> Self {
        self.advice().label = label.into();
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

/// Why a line could not be parsed, or could not be made an item.
///
/// It is boxed so that a parser that can fail with it returns a value no
/// larger than what it returns on success.
#[derive(Debug)]
pub struct SyntaxError(Box<ErrorDetails>);

#[derive(Debug)]
pub struct ErrorDetails {
    pub span: Span,
    pub message: String,
    pub advice: Advice,
}

impl SyntaxError {
    pub(crate) fn new(span: Span, message: impl Into<String>) -> Self {
        Self(Box::new(ErrorDetails {
            span,
            message: message.into(),
            advice: Advice::default(),
        }))
    }

    #[must_use]
    pub fn into_inner(self) -> ErrorDetails {
        *self.0
    }
}

impl std::ops::Deref for SyntaxError {
    type Target = ErrorDetails;
    fn deref(&self) -> &ErrorDetails {
        &self.0
    }
}

impl std::ops::DerefMut for SyntaxError {
    fn deref_mut(&mut self) -> &mut ErrorDetails {
        &mut self.0
    }
}

impl Advised for SyntaxError {
    fn advice(&mut self) -> &mut Advice {
        &mut self.advice
    }
}
