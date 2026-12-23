//! What can be wrong with the use of a resource, and how it is worded.

use super::{Leaving, PathEnd, Place};
use crate::diagnostic::{Advised, PassError, Unplaced};

/// Each `resource` is the resource type in backticks, or "resource".
pub(super) enum ResourceError {
    ConsumedInGuard,
    ConsumedCapture {
        resource: String,
    },
    /// A lambda consumed what the function calling it uses afterwards.
    ConsumedByLambda {
        resource: String,
        function: String,
        again: Place,
    },
    UnevenParameter {
        function: String,
        parameter: usize,
        resource: String,
        kind: Disagreement,
        consumed: bool,
        kept: Option<PathEnd>,
    },
    UnevenBranches {
        resource: String,
        join: Place,
        kind: JoinKind,
        by: GoneBy,
    },
    UsedAgain {
        resource: String,
        gone: Place,
        by: GoneBy,
        is_partly_consumed: bool,
    },
    Dropped {
        function: String,
        resource: String,
        /// The definition whose call created it.
        creator: Option<String>,
        end: Option<PathEnd>,
        leaving: Leaving,
    },
    NamedWhole {
        resource: String,
    },
}

#[derive(Clone, Copy)]
pub(super) enum Disagreement {
    PartialParameter,
    BetweenPaths,
}

#[derive(Clone, Copy)]
pub(super) enum JoinKind {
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

#[derive(Clone, Copy)]
pub(super) enum GoneBy {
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
    pub(super) fn at(self, at: Place) -> PassError {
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

    fn worded(&self) -> Unplaced {
        match self {
            Self::ConsumedInGuard => Unplaced::from("this guard cannot consume a resource")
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

fn named_whole(resource: &str) -> Unplaced {
    Unplaced::from(format!(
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

fn consumed_by_lambda(resource: &str, function: &str) -> Unplaced {
    Unplaced::from(format!(
        "this lambda cannot consume the {resource} that `{function}` passes it"
    ))
    .label("consumed here")
    .help(format!(
        "neither close nor return it, since `{function}` still uses it"
    ))
}

fn consumed_capture(resource: &str) -> Unplaced {
    Unplaced::from(format!(
        "this lambda cannot consume the {resource} it captures"
    ))
    .label("consumed here")
    .note("a lambda can be called any number of times")
    .help("consume it after the call that takes the lambda")
}

fn uneven_parameter(function: &str, resource: &str, ordinal: &str, kind: Disagreement) -> Unplaced {
    match kind {
        Disagreement::PartialParameter => Unplaced::from(format!(
            "`{function}` consumes only part of its {ordinal} parameter"
        ))
        .help(format!(
            "consume every {resource} in it, or none and let the caller consume them"
        )),
        Disagreement::BetweenPaths => Unplaced::from(format!(
            "`{function}` consumes the {resource} in its {ordinal} parameter on only some paths"
        ))
        .help("consume it on every path, or on none and let the caller consume it"),
    }
}

fn uneven_branches(resource: &str, kind: JoinKind) -> Unplaced {
    match kind {
        JoinKind::Arms => Unplaced::from(format!(
            "only some arms of this `is` consume the {resource}"
        ))
        .help("consume it in every arm, or in none"),
        JoinKind::Branches => Unplaced::from(format!(
            "only one branch of this `if` consumes the {resource}"
        ))
        .help("consume it in both branches, or in neither"),
    }
}

fn used_again(resource: &str, by: GoneBy, is_partly_consumed: bool) -> Unplaced {
    match by {
        GoneBy::Pattern => Unplaced::from("this value is already destructured")
            .help("use the names that the pattern binds"),
        GoneBy::Consumption if is_partly_consumed => Unplaced::from(format!(
            "this value contains a {resource} that is already consumed"
        )),
        GoneBy::Consumption => Unplaced::from(format!("this {resource} is already consumed")),
    }
}

fn dropped(function: &str, resource: &str, creator: Option<&str>, leaving: Leaving) -> Unplaced {
    let creator = creator.map_or_else(
        || "it builds".to_owned(),
        |creator| format!("from `{creator}`"),
    );
    Unplaced::from(format!(
        "`{function}` does not consume or return the {resource} {creator} on every path"
    ))
    .label(format!("this {resource} is created here"))
    .help(consume_before(leaving, resource))
}

fn consume_before(leaving: Leaving, resource: &str) -> String {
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
