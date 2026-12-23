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

listed! {
    /// A form the written grammar reads and a check after it rejects, each
    /// with a message of its own. A pattern is read as an expression, and a
    /// line's head as a name and a call, before either's role is known.
    pub enum LateCheck {
        /// `_`, `==name`, a range, `[*front, last]` or a `*` alone, as a value.
        PatternAsValue,
        /// An expression that spells no pattern, as a pattern.
        ValueAsPattern,
        /// A range pattern with no ends, or its larger end first.
        UselessRange,
        /// Arms that no `is` takes.
        ArmsWithoutIs,
        /// A binding or an early return as a tuple's member or an arm's
        /// pattern.
        LineAsMember,
        /// Operators with no order between them, ungrouped: a comparison
        /// compared, an `is` tested again or compared, `^` beside `&` or
        /// `|`, and a shift beside arithmetic, `&`, `|`, `^` or a shift.
        Unordered,
        /// `(a,)`, as a value or a type.
        OneMemberTuple,
        /// A block's line whose value nothing reads.
        DiscardedValue,
        /// `a is B | C`, where `| C` is outside the test.
        UngroupedAlternative,
        /// `?` or an effect's call where it might be skipped: on the right
        /// of `&` or `|`, or in a guard.
        SkippedStep,
        /// An arm that returns early where its `is` is not a line's value.
        ReturnInsideExpression,
        /// A clause or a value whose head cannot be one: `f() -> …`,
        /// `f(x) = …`, `f! = …`, an effect passed to a pure function.
        ClauseHead,
        /// A signature that names parameters or has a method block.
        SignatureHead,
        /// A type whose head or body cannot be a type's.
        TypeHead,
        /// A method block's line that is no method.
        MethodBlockLine,
        /// An escape, a character or an exponent that the lexer reads and
        /// decoding rejects.
        Literal,
        /// A character in a string or a comment that reorders the text shown
        /// around it.
        ReorderedText,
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
    /// `None` where the written grammar rejects the line too.
    pub late: Option<LateCheck>,
}

impl SyntaxError {
    pub(crate) fn new(span: Span, message: impl Into<String>) -> Self {
        Self(Box::new(ErrorDetails {
            span,
            message: message.into(),
            advice: Advice::default(),
            late: None,
        }))
    }

    pub(crate) fn late(check: LateCheck, span: Span, message: impl Into<String>) -> Self {
        let mut error = Self::new(span, message);
        error.late = Some(check);
        error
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
