//! Syntax errors.

use faun_diagnostics::diagnostic::Message;

use super::ast::Span;

listed! {
    /// The mistakes that `grammar.ebnf` allows and a later check finds. In a
    /// block, `f(x) + 1 = y` is read as two expressions. After the block's `)`,
    /// a check finds that the left one can't be a pattern.
    pub enum LateCheck {
        /// `_`, `==name`, `1..3`, or a `*` without a name as in `[a, *]`, used
        /// as a value.
        PatternAsValue,
        /// `f(x) + 1 = y`, whose left side can't be a pattern.
        ValueAsPattern,
        /// The pattern `_.._` or `9..1`.
        UselessRange,
        /// `(A then 1)` without `x is` before it.
        ArmsWithoutIs,
        /// `(x = 1, 2)`, an early return in a tuple or as an arm's pattern, or
        /// a line that starts with `return`.
        LineAsMember,
        /// Two operators that need parentheses, such as `a < b < c` or
        /// `a << b + c`.
        Unordered,
        /// The value or type `(x,)`.
        OneMemberTuple,
        /// A line of a block such as `f(x)`, whose value isn't used.
        DiscardedValue,
        /// `a is B | C` or `|B | C(_)| 1`, where `B | C` needs parentheses.
        UngroupedAlternative,
        /// A `?` or an effect that might not run, as in `a & f!(x)` or a guard.
        SkippedStep,
        /// An early return in a block that is part of an expression, as in
        /// `1 + (if a return 2 …)`.
        ReturnInsideExpression,
        /// A definition that starts wrongly, such as `f() -> 1` or `f(x) = 1`.
        ClauseHead,
        /// A signature such as `f(x) : Nat`, or one with methods.
        SignatureHead,
        /// A wrong definition of a type, such as `T(A) : Nat`, whose parameter
        /// must be a variable such as `a`.
        TypeHead,
        /// A line among a type's methods that isn't a method.
        MethodBlockLine,
        /// `"\q"`, `'\u{110000}'` or `1e99999`, whose value can't be decoded.
        Literal,
        /// Code that is nested deeper than [`DEEPEST`](crate::DEEPEST).
        Depth,
        /// A character that makes an editor show the text around it in another
        /// order.
        ReorderedText,
    }
}

/// A message and its place. It is boxed to keep the results of the parser's
/// functions small.
#[derive(Debug)]
pub struct SyntaxError(Box<ErrorDetails>);

#[derive(Debug)]
pub struct ErrorDetails {
    pub span: Span,
    pub message: Message,
    /// The check that found it, or `None` for an error of the parser itself,
    /// such as a missing `)`.
    pub late: Option<LateCheck>,
}

impl SyntaxError {
    pub(crate) fn new(span: Span, message: Message) -> Self {
        Self(Box::new(ErrorDetails {
            span,
            message,
            late: None,
        }))
    }

    pub(crate) fn late(check: LateCheck, span: Span, message: Message) -> Self {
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
