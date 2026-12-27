//! Suggestions for errors that have many likely causes.
//!
//! The parser chooses the [`Fix`] separately from the error's message, which
//! comes from another function in this crate. The code that it passes is the
//! reader's own, rewritten as Faun. The code is `None` if it is too long to
//! show.

use crate::diagnostic::{Advised, Message};

pub use super::catalog::fixes::*;

/// An instruction to the reader.
#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use]
pub struct Fix(String);

impl Fix {
    pub(super) const fn new(help: String) -> Self {
        Self(help)
    }

    pub(super) fn of(self, error: Message) -> Message {
        error.help(self.0)
    }
}

// Conditions, matches and loops.

/// The parts of `for x in xs`: the name `x` and the code of the list.
#[derive(Clone, Debug)]
pub struct Loop<'a> {
    pub item: &'a str,
    pub list: String,
}

/// `for x in xs`.
pub fn map_or_fold(written: Option<Loop<'_>>) -> Fix {
    let Loop { item, list } = written.unwrap_or_else(|| Loop {
        item: "x",
        list: "xs".to_owned(),
    });
    Fix(format!(
        "call a list's method: `{list}.map(|{item}| …)`, `.fold(start, |total, {item}| …)`, or `.each!(|{item}| …)` for an effect"
    ))
}
