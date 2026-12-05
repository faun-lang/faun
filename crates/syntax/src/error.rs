//! Why a source could not be read: a [`SyntaxError`] at a span, with what
//! it [advises](Advice).

use super::ast::Span;

/// What a refusal says besides its message: what is at its place, what
/// explains it, and what would fix it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Advice {
    /// What is at the place; may be empty.
    pub label: String,
    pub notes: Vec<String>,
    pub help: Vec<String>,
}

/// A refusal that carries [`Advice`], said as it is made.
pub trait Advised: Sized {
    fn advice(&mut self) -> &mut Advice;

    /// The same, saying what is at its place.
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

/// Why a line could not be read, or could not be made an item.
///
/// Held apart, so that what reads a line, which answers one of these where
/// it fails, answers a value no larger than what it reads where it does
/// not.
#[derive(Debug)]
pub struct SyntaxError(Box<ErrorDetails>);

/// What a [`SyntaxError`] says: where, what, and what it advises.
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

    /// What is refused, owned.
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
