//! What can be wrong with the use of a resource, which its owner consumes once.

use std::fmt;

use crate::diagnostic::{Advised, Message, ModuleSite as Place, PassError};

#[derive(Clone, Debug)]
pub enum ResourceError {
    ConsumedInGuard,
    ConsumedCapture {
        resource: Resource,
    },
    /// A lambda consumed what the function calling it uses afterwards.
    ConsumedByLambda {
        resource: Resource,
        function: String,
        again: Place,
    },
    UnevenParameter {
        function: String,
        parameter: usize,
        resource: Resource,
        kind: Disagreement,
        consumed: bool,
        kept: Option<PathEnd>,
    },
    UnevenBranches {
        resource: Resource,
        join: Place,
        kind: JoinKind,
        by: GoneBy,
    },
    UsedAgain {
        resource: Resource,
        gone: Place,
        by: GoneBy,
        is_partly_consumed: bool,
    },
    Dropped {
        function: String,
        resource: Resource,
        /// The definition whose call created it.
        creator: Option<String>,
        end: Option<PathEnd>,
        leaving: Leaving,
    },
    NamedWhole {
        resource: Resource,
    },
}

/// Written as its type, where that has one name.
#[derive(Clone, Debug)]
pub enum Resource {
    Named(String),
    Unnamed,
}

impl fmt::Display for Resource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Named(name) => write!(f, "`{name}`"),
            Self::Unnamed => f.write_str("resource"),
        }
    }
}

/// Where a path through a function ends.
#[derive(Clone, Copy, Debug)]
pub struct PathEnd {
    pub site: Place,
    pub kind: Leaving,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leaving {
    Return,
    PropagateError,
    /// Execution stopped at a branch that cannot return, such as a call
    /// returning `[]`.
    Ending,
}

#[derive(Clone, Copy, Debug)]
pub enum Disagreement {
    PartialParameter,
    BetweenPaths,
}

#[derive(Clone, Copy, Debug)]
pub enum JoinKind {
    Branches,
    Arms,
}

impl JoinKind {
    const fn other_label(self) -> &'static str {
        match self {
            Self::Branches => "the other branch does not consume it",
            Self::Arms => "another arm does not consume it",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum GoneBy {
    Consumption,
    Pattern,
}

impl GoneBy {
    const fn label(self) -> &'static str {
        match self {
            Self::Consumption => "consumed here",
            Self::Pattern => "destructured here",
        }
    }
}

impl ResourceError {
    #[must_use]
    pub fn at(self, at: Place) -> PassError {
        let error = self.worded().at(at.module, at.span);
        match self {
            Self::UnevenParameter { function, kept, .. } => point_at_end(error, kept, &function),
            Self::UnevenBranches { join, kind, .. } => {
                error.also(join.module, join.span, kind.other_label())
            }
            Self::ConsumedByLambda {
                function, again, ..
            } => error.also(
                again.module,
                again.span,
                format!("`{function}` uses it again here"),
            ),
            Self::UsedAgain { gone, by, .. } => error.also(gone.module, gone.span, by.label()),
            Self::Dropped { function, end, .. } => point_at_end(error, end, &function),
            Self::ConsumedInGuard | Self::ConsumedCapture { .. } | Self::NamedWhole { .. } => error,
        }
    }

    fn worded(&self) -> Message {
        match self {
            Self::ConsumedInGuard => Message::from("this guard cannot consume a resource")
                .label("consumed here")
                .help("consume it in the clause's body"),
            Self::ConsumedCapture { resource } => consumed_capture(resource),
            Self::ConsumedByLambda {
                resource, function, ..
            } => consumed_by_lambda(resource, function),
            Self::UnevenParameter {
                function,
                parameter,
                resource,
                kind,
                consumed,
                ..
            } => uneven_parameter(function, resource, &ordinal(*parameter), *kind).label(
                if *consumed {
                    "consumed here"
                } else {
                    "not consumed here"
                },
            ),
            Self::UnevenBranches {
                resource, kind, by, ..
            } => uneven_branches(resource, *kind).label(by.label()),
            Self::UsedAgain {
                resource,
                by,
                is_partly_consumed,
                ..
            } => used_again(resource, *by, *is_partly_consumed).label("used again here"),
            Self::Dropped {
                function,
                resource,
                creator,
                leaving,
                ..
            } => dropped(function, resource, creator.as_deref(), *leaving),
            Self::NamedWhole { resource } => named_whole(resource),
        }
    }
}

/// Marks the package's own call that leads to `error`, in a dependency.
#[must_use]
pub fn led_to_by(call: Place, error: PassError) -> PassError {
    error.also(call.module, call.span, "this call leads there")
}

fn named_whole(resource: &Resource) -> Message {
    Message::from(format!(
        "this pattern names and destructures a value that contains a {resource}"
    ))
    .help("name the whole value, or name its parts")
}

fn point_at_end(error: PassError, end: Option<PathEnd>, function: &str) -> PassError {
    let Some(PathEnd { site, kind }) = end else {
        return error;
    };
    let label = match kind {
        Leaving::PropagateError => "not consumed before this `?` returns early".to_owned(),
        Leaving::Return => format!("not consumed before `{function}` returns"),
        Leaving::Ending => "not consumed before this call, which never returns".to_owned(),
    };
    error.also(site.module, site.span, label)
}

fn consumed_by_lambda(resource: &Resource, function: &str) -> Message {
    Message::from(format!(
        "this lambda cannot consume the {resource} that `{function}` passes it"
    ))
    .label("consumed here")
    .help(format!(
        "neither close nor return it, since `{function}` still uses it"
    ))
}

fn consumed_capture(resource: &Resource) -> Message {
    Message::from(format!(
        "this lambda cannot consume the {resource} it captures"
    ))
    .label("consumed here")
    .note("a lambda can be called any number of times")
    .help("consume it after the call that takes the lambda")
}

fn uneven_parameter(
    function: &str,
    resource: &Resource,
    ordinal: &str,
    kind: Disagreement,
) -> Message {
    match kind {
        Disagreement::PartialParameter => Message::from(format!(
            "`{function}` consumes only part of its {ordinal} parameter"
        ))
        .help(format!(
            "consume every {resource} in it, or none and let the caller consume them"
        )),
        Disagreement::BetweenPaths => Message::from(format!(
            "`{function}` consumes the {resource} in its {ordinal} parameter on only some paths"
        ))
        .help("consume it on every path, or on none and let the caller consume it"),
    }
}

fn uneven_branches(resource: &Resource, kind: JoinKind) -> Message {
    match kind {
        JoinKind::Arms => Message::from(format!(
            "only some arms of this `is` consume the {resource}"
        ))
        .help("consume it in every arm, or in none"),
        JoinKind::Branches => Message::from(format!(
            "only one branch of this `if` consumes the {resource}"
        ))
        .help("consume it in both branches, or in neither"),
    }
}

fn used_again(resource: &Resource, by: GoneBy, is_partly_consumed: bool) -> Message {
    match by {
        GoneBy::Pattern => Message::from("this value is already destructured")
            .help("use the names that the pattern binds"),
        GoneBy::Consumption if is_partly_consumed => Message::from(format!(
            "this value contains a {resource} that is already consumed"
        )),
        GoneBy::Consumption => Message::from(format!("this {resource} is already consumed")),
    }
}

fn dropped(
    function: &str,
    resource: &Resource,
    creator: Option<&str>,
    leaving: Leaving,
) -> Message {
    let creator = creator.map_or_else(
        || "it builds".to_owned(),
        |creator| format!("from `{creator}`"),
    );
    Message::from(format!(
        "`{function}` does not consume or return the {resource} {creator} on every path"
    ))
    .label(format!("this {resource} is created here"))
    .help(consume_before(leaving, resource))
}

fn consume_before(leaving: Leaving, resource: &Resource) -> String {
    match leaving {
        Leaving::PropagateError => {
            format!("bind the result, consume the {resource}, then apply `?` to the result")
        }
        Leaving::Return => "consume it, as `close!` does, or return it".to_owned(),
        Leaving::Ending => "consume it first, as `close!` does".to_owned(),
    }
}

fn ordinal(index: usize) -> String {
    const WORDS: [&str; 10] = [
        "first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth",
        "tenth",
    ];
    WORDS
        .get(index)
        .map_or_else(|| format!("{}th", index + 1), |word| (*word).to_owned())
}
