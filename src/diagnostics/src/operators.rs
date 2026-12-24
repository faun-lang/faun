//! Operators, and which operand each applies to.

use crate::Span;
use crate::diagnostic::{Advised, Message, PassError, Piece, Rewrite};

/// A prefix operator where a reader may expect another operand.
#[derive(Clone, Copy, Debug)]
pub enum Prefix {
    /// `!x is P` tests `!x`.
    Tested,
    /// `-x.abs()` negates the result of the call.
    BeforePostfix(&'static str),
}

#[must_use]
pub fn because_of_prefix(error: PassError, prefix: Prefix) -> PassError {
    match prefix {
        Prefix::Tested => error
            .note("`!` binds tighter than `is`")
            .help("negate the whole test: `!(x is P)`"),
        Prefix::BeforePostfix(operator) => error
            .note(format!(
                "a method call, a field and `?` bind tighter than `{operator}`"
            ))
            .help(format!(
                "group the operand to apply `{operator}` first: `({operator}x).f()`"
            )),
    }
}

/// Two operators that bind in another order than the reader meant.
#[derive(Clone, Debug)]
pub struct Regrouped {
    pub looser: &'static str,
    pub tighter: &'static str,
    /// The code, grouped as it was probably meant.
    pub code: String,
}

/// What an error of its own would advise, such as converting a numeral, does
/// not apply to an operand the author did not mean.
#[must_use]
pub fn because_of_grouping(
    mut error: PassError,
    Regrouped {
        looser,
        tighter,
        code,
    }: &Regrouped,
) -> PassError {
    error.advice.help.clear();
    error
        .unrewritten()
        .note(format!("`{looser}` binds looser than `{tighter}`"))
        .help(format!("group the `{looser}`: `{code}`"))
}

/// `method`, which the operator calls, is declared with two different types.
#[must_use]
pub fn operands_differ(method: &str) -> Message {
    Message::new("this operator takes two operands of one type")
        .note(format!("`{method}` takes two different types"))
}

#[derive(Clone, Copy, Debug)]
pub struct Operands {
    pub left: Span,
    pub right: Span,
}

/// `A + 3` as `A.add(A, 3)`, where the constructor `A` has the name of its
/// type, `owner`.
#[must_use]
pub fn called_on_type(owner: &str, method: &str, Operands { left, right }: Operands) -> Rewrite {
    Rewrite {
        help: "call the method".to_owned(),
        code: vec![
            Piece::Text(format!("{owner}.{method}(")),
            Piece::Source(left),
            Piece::text(", "),
            Piece::Source(right),
            Piece::text(")"),
        ],
    }
}

#[must_use]
pub fn called_as_method(method: &str, Operands { left, right }: Operands) -> Rewrite {
    Rewrite {
        help: "call the method".to_owned(),
        code: vec![
            Piece::Receiver(left),
            Piece::Text(format!(".{method}(")),
            Piece::Source(right),
            Piece::text(")"),
        ],
    }
}
