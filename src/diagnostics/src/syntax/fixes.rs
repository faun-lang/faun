//! Suggestions for errors that have many likely causes.
//!
//! The parser chooses the [`Fix`] separately from the error's message, which
//! comes from another function in this crate. The code that it passes is the
//! reader's own, rewritten as Faun. The code is `None` if it is too long to
//! show.

use crate::diagnostic::{Advised, Message};

include!(concat!(env!("OUT_DIR"), "/fixes.rs"));

/// An instruction to the reader.
#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use]
pub struct Fix(String);

impl Fix {
    fn new(help: impl Into<String>) -> Self {
        Self(help.into())
    }

    pub(super) fn of(self, error: Message) -> Message {
        error.help(self.0)
    }
}

// Definitions.

/// `type T`.
pub fn start_with_type(name: &str, meaning: Option<&str>) -> Fix {
    let written = meaning.map_or_else(
        || format!("`{name} : …`, or `{name} = …` for another name of a type"),
        |meaning| format!("`{name} = {meaning}`"),
    );
    Fix(format!("start with the type's name: {written}"))
}

// Bindings.

/// `let name = value in …` or `… where name = value`.
pub fn bind_in_block(bound: Option<&str>) -> Fix {
    Fix(bound.map_or_else(
        || "bind the names above the result, in a block: `-> ( … )`".to_owned(),
        |bound| format!("bind the name above the result, in a block: `-> ( {bound} … )`"),
    ))
}

// Tests and failures.

/// `try { … }`.
pub fn match_result() -> Fix {
    Fix::new(
        "return an `Error` early with `?` after a call, or match its result: `value is (Ok(x) then … Error(e) then …)`",
    )
}

/// `new Point(…)`.
pub fn remove_new(call: Option<&str>) -> Fix {
    let left = call.map_or_else(String::new, |call| format!(": `{call}`"));
    Fix(format!("remove it{left}"))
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

/// `a b` between brackets. `written` is the same code with a comma.
pub fn write_comma(written: Option<&str>) -> Fix {
    let written = written.map_or_else(String::new, |written| format!(": `{written}`"));
    Fix(format!("write a comma between them{written}"))
}

// Lambdas and strings.

/// `` `text` ``.
pub fn write_double_quotes(text: Option<&str>) -> Fix {
    let written = text.map_or_else(String::new, |text| format!(": `\"{text}\"`"));
    Fix(format!("write a string in double quotes{written}"))
}
