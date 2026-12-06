//! What can be wrong with the use of an effect, and how it is worded.

use crate::diagnostic::{Advised, Unplaced};

pub(super) enum EffectError {
    /// Another clause names the same parameter with a `!`.
    UnmarkedCallback {
        function: String,
    },
    UncalledEffect {
        effect: String,
    },
    InPureCode {
        effect: String,
        by: EffectUse,
        code: PureCode,
    },
    NestedCall {
        effect: String,
        nesting: Nesting,
    },
}

#[derive(Clone, Copy)]
pub(super) enum EffectUse {
    Call,
    Pass,
}

pub(super) enum PureCode {
    Function(String),
    Value(String),
    Lambda,
}

pub(super) enum Nesting {
    Expression,
    /// The call is on a line of a block that is inside an expression.
    Block,
}

impl From<EffectError> for Unplaced {
    fn from(error: EffectError) -> Self {
        use EffectError as E;
        match error {
            E::UnmarkedCallback { function } => Self::from(format!(
                "`{function}` receives an effectful callback here and another clause names that parameter with `!`"
            ))
            .help("name the callback with a `!` in every clause that names it"),
            E::UncalledEffect { effect } => Self::from(own_line(&effect)),
            E::InPureCode { effect, by, code } => in_pure_code(&effect, by, &code),
            E::NestedCall {
                effect,
                nesting: Nesting::Expression,
            } => Self::from(own_line(&effect))
                .label("inside an expression")
                .help("bind the result on its own line and use that name here"),
            E::NestedCall {
                effect,
                nesting: Nesting::Block,
            } => Self::from(own_line(&effect))
                .label("on a line of a block inside an expression")
                .note("a block nested in an expression may be skipped on the right of `&` or `|`")
                .help("move the line out of the block, before the line the block is in"),
        }
    }
}

fn own_line(effect: &str) -> String {
    format!("effect `{effect}` must be called on its own line")
}

fn in_pure_code(effect: &str, by: EffectUse, code: &PureCode) -> Unplaced {
    match (code, by) {
        (PureCode::Function(name) | PureCode::Value(name), EffectUse::Pass) => Unplaced::from(
            format!("`{name}` is pure, so it cannot pass the effect `{effect}`"),
        )
        .help(format!(
            "rename this definition to `{name}!` and update its call sites"
        )),
        (PureCode::Function(name), EffectUse::Call) => Unplaced::from(format!(
            "`{name}` is pure, so it cannot call the effect `{effect}`"
        ))
        .help(format!(
            "a definition that calls an effect is one: name it `{name}!`, here and where it is called"
        )),
        (PureCode::Value(name), EffectUse::Call) => Unplaced::from(format!(
            "`{name}` is a value, so it cannot call the effect `{effect}`"
        ))
        .help(format!(
            "call `{effect}` in the effect that uses `{name}` and pass the result"
        )),
        (PureCode::Lambda, by) => {
            let (verb, help) = match by {
                EffectUse::Call => (
                    "call",
                    "write a recursive effect with a name ending in `!`, or pass an effect as its callback",
                ),
                EffectUse::Pass => ("pass", "pass the effect directly as an argument"),
            };
            Unplaced::from(format!("a lambda cannot {verb} the effect `{effect}`"))
                .note("a lambda is pure; an effect takes an effectful callback as a parameter named with a `!`")
                .help(help)
        }
    }
}
