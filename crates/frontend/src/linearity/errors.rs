//! What can be wrong with the use of a resource, and how it is worded.

use super::{Leaving, PathEnd, Place};
use crate::diagnostic::{Advised, PassError, Unplaced};

/// Each `resource` is the resource type in backticks, or "resource".
pub(super) enum ResourceError {
    ConsumedInGuard,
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
            Self::UsedAgain { gone, by, .. } => error.also(gone.module, gone.span, by.label()),
            Self::Dropped { function, end, .. } => point_at_end(error, end, &function),
            Self::ConsumedInGuard | Self::NamedWhole { .. } => error,
        }
    }

    fn worded(&self) -> Unplaced {
        match self {
            Self::ConsumedInGuard => Unplaced::from("a guard cannot consume a resource")
                .label("consumed here")
                .help("consume it in the clause's body"),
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
            Self::NamedWhole { resource } => Unplaced::from(format!(
                "this pattern names a value containing a {resource} and destructures it at once"
            ))
            .label("in this clause")
            .help("name the whole value, or name its parts"),
        }
    }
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

fn uneven_parameter(function: &str, resource: &str, ordinal: &str, kind: Disagreement) -> Unplaced {
    match kind {
        Disagreement::PartialParameter => Unplaced::from(format!(
            "`{function}` consumes one {resource} in its {ordinal} parameter and not another"
        ))
        .help("consume all of them, or none and leave them to the caller"),
        Disagreement::BetweenPaths => Unplaced::from(format!(
            "`{function}` consumes the {resource} in its {ordinal} parameter on some paths and not others"
        ))
        .help("consume it on every path, or on none and leave it to the caller"),
    }
}

fn uneven_branches(resource: &str, kind: JoinKind) -> Unplaced {
    match kind {
        JoinKind::Arms => Unplaced::from(format!(
            "this {resource} is consumed in one arm of an `is` and not another"
        ))
        .help("consume it in every arm, or in none"),
        JoinKind::Branches => Unplaced::from(format!(
            "this {resource} is consumed in one branch of an `if` and not the other"
        ))
        .help("consume it in both branches, or in neither"),
    }
}

fn used_again(resource: &str, by: GoneBy, is_partly_consumed: bool) -> Unplaced {
    Unplaced::from(match by {
        GoneBy::Pattern => {
            format!("this {resource} is used whole after a pattern destructured it")
        }
        GoneBy::Consumption if is_partly_consumed => {
            format!("this value is used whole after a {resource} inside it was consumed")
        }
        GoneBy::Consumption => format!("this {resource} is used after it was consumed"),
    })
}

fn dropped(function: &str, resource: &str, creator: Option<&str>, leaving: Leaving) -> Unplaced {
    let creator = creator.map_or_else(
        || "built here".to_owned(),
        |creator| format!("from `{creator}`"),
    );
    Unplaced::from(format!(
        "`{function}` does not consume or return the {resource} {creator} on every path"
    ))
    .label(format!("this {resource} is created here"))
    .help(consume_before(leaving))
}

const fn consume_before(leaving: Leaving) -> &'static str {
    match leaving {
        Leaving::PropagateError => {
            "consume it before using `?`: bind the step's result, consume the resource, \
             then apply `?` to the result"
        }
        Leaving::Return => "consume it, as `close!` does, or return it",
        Leaving::Ending => "consume it first, as `close!` does",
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
