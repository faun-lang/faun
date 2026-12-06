//! What can be wrong with the use of an effect, and how it is worded.

use crate::diagnostic::{Advised, Unplaced};

pub(super) enum EffectError {
    /// Another clause names the same parameter `marked`, with a `!`.
    UnmarkedCallback {
        marked: String,
    },
    EffectAsValue {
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
            E::UnmarkedCallback { marked } => Self::from("this callback needs a `!` in its name")
                .help(format!("name it `{marked}`, or `_` if it is unused")),
            E::EffectAsValue { effect } => {
                Self::from(format!("`{effect}` is an effect, not a value"))
                    .help(format!("call it on its own line: `{effect}(…)`"))
            }
            E::InPureCode { effect, by, code } => in_pure_code(&effect, by, &code),
            E::NestedCall { effect, nesting } => {
                let error = Self::from(format!("effect `{effect}` needs its own line"));
                match nesting {
                    Nesting::Expression => error
                        .label("this call is inside an expression")
                        .help("bind the result on its own line and use that name here"),
                    Nesting::Block => error
                        .label("this call is in a block inside an expression")
                        .note("an expression can skip a block, as on the right of `&` or `|`")
                        .help("move this line above the one that contains the block"),
                }
            }
        }
    }
}

fn in_pure_code(effect: &str, by: EffectUse, code: &PureCode) -> Unplaced {
    let verb = match by {
        EffectUse::Call => "call",
        EffectUse::Pass => "pass",
    };
    match code {
        PureCode::Function(name) => {
            Unplaced::from(format!("`{name}` cannot {verb} the effect `{effect}`"))
                .note(format!(
                    "`{name}` is pure, since its name does not end in `!`"
                ))
                .help(format!(
                    "rename it to `{name}!`, here and where it is called"
                ))
        }
        PureCode::Value(name) => {
            Unplaced::from(format!("`{name}` cannot {verb} the effect `{effect}`"))
                .note(format!("`{name}` is a value, and a value is pure"))
                .help(format!(
                    "{verb} `{effect}` in an effect, and pass the result to what uses `{name}`"
                ))
        }
        PureCode::Lambda => {
            let help = match by {
                EffectUse::Call => "move the call to a definition whose name ends in `!`",
                EffectUse::Pass => "pass it in a definition whose name ends in `!`",
            };
            Unplaced::from(format!("this lambda cannot {verb} the effect `{effect}`"))
                .note("a lambda is pure")
                .help(help)
        }
    }
}
