//! Effects used where only pure code can be.

use crate::diagnostic::{Advised, Message, ModuleSite, PassError};

pub(crate) const CALLBACK_NOTE: &str = "only a parameter whose type has `=>` takes an effect";
pub(crate) const CALLBACK_HELP: &str =
    "pass it to a definition with such a parameter, such as `List.each!`";

/// The arrow in the type of `name` does not fit the name. A name that ends with
/// `!` needs `=>`, and any other name needs `->`.
#[must_use]
pub fn wrong_arrow(name: &str) -> Message {
    if name.ends_with('!') {
        Message::new(format!("the type of `{name}` needs `=>`, not `->`"))
            .note(effect_by_name(name))
            .help("write `=>`, or remove the `!` from the name")
    } else {
        Message::new(format!("the type of `{name}` needs `->`, not `=>`"))
            .note(pure_by_name(name))
            .help(format!("write `->`, or rename it to `{name}!`"))
    }
}

pub(crate) fn effect_by_name(name: &str) -> String {
    format!("`{name}` is an effect, since its name ends in `!`")
}

pub(crate) fn pure_by_name(name: &str) -> String {
    format!("`{name}` is pure, since its name does not end in `!`")
}

#[must_use]
pub fn named_as_effect(error: PassError, ModuleSite { module, span }: ModuleSite) -> PassError {
    error.also(module, span, "named as an effect here")
}

/// The code that shows that a parameter is a callback with effects.
#[derive(Clone, Copy, Debug)]
pub enum CallbackMark<'a> {
    Type,
    /// Another clause gives the parameter this name, which ends with `!`.
    Name(&'a str),
}

#[must_use]
pub fn unmarked_callback(at: ModuleSite, mark: CallbackMark<'_>, marked: ModuleSite) -> PassError {
    let (help, label) = match mark {
        CallbackMark::Type => (
            "end its name in `!`, or name it `_` if it is unused".to_owned(),
            "its type has `=>`".to_owned(),
        ),
        CallbackMark::Name(name) => (
            format!("name it `{name}`, or name it `_` if it is unused"),
            format!("another clause names it `{name}`"),
        ),
    };
    Message::new("this callback needs a `!` in its name")
        .help(help)
        .at(at.module, at.span)
        .also(marked.module, marked.span, label)
}

#[must_use]
pub fn effect_as_value(effect: &str) -> Message {
    Message::new(format!("`{effect}` is an effect, not a value"))
        .help(format!("call it: `{effect}(…)`"))
}

#[derive(Clone, Copy, Debug)]
pub enum EffectUse {
    Call,
    Pass,
}

impl EffectUse {
    const fn verb(self) -> &'static str {
        match self {
            Self::Call => "call",
            Self::Pass => "pass",
        }
    }
}

/// Code that cannot use an effect.
#[derive(Clone, Copy, Debug)]
pub enum PureCode<'a> {
    Function(&'a str),
    Value(&'a str),
    Expectation,
    /// A lambda in the function of this name, or in a value.
    Lambda(Option<&'a str>),
}

#[must_use]
pub fn in_pure_code(effect: &str, by: EffectUse, code: PureCode<'_>) -> Message {
    let verb = by.verb();
    match code {
        PureCode::Function(name) => {
            Message::new(format!("`{name}` cannot {verb} the effect `{effect}`"))
                .note(pure_by_name(name))
                .help(match by {
                    EffectUse::Call => {
                        format!("rename it to `{name}!`, here and where it is called")
                    }
                    // The effect is now passed to a function that takes only
                    // pure callbacks, so the help names an effect to use
                    // instead.
                    EffectUse::Pass => {
                        format!("rename it to `{name}!`, and pass `{effect}` to an effect such as `List.each!`")
                    }
                })
        }
        PureCode::Value(name) => {
            Message::new(format!("`{name}` cannot {verb} the effect `{effect}`"))
                .note(format!("`{name}` is a value, and a value is pure"))
                .help(format!(
                    "{verb} `{effect}` in an effect, and pass the result to what uses `{name}`"
                ))
        }
        PureCode::Expectation => Message::new(format!(
            "this expectation cannot {verb} the effect `{effect}`"
        ))
        .note("an expectation is a value, and a value is pure")
        .help(format!(
            "move what `{effect}` computes into a pure definition, and test that"
        )),
        PureCode::Lambda(function) => {
            let error = Message::new(format!("this lambda cannot {verb} the effect `{effect}`"))
                .note(CALLBACK_NOTE);
            match function {
                Some(name) => error.help(format!(
                    "rename `{name}` to `{name}!`, and pass the lambda to an effect such as `List.each!`"
                )),
                None => error,
            }
        }
    }
}
