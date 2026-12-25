//! Mistakes with a resource, which has to be closed or returned once on every
//! path.

use std::fmt;

use crate::diagnostic::{Advised, Message, ModuleSite as Place, PassError, Piece, with_article};
use crate::source::Span;

#[derive(Clone, Debug)]
pub enum ResourceError {
    /// A guard passed the resource to `callee`, which closes or returns it.
    GoneInGuard {
        resource: Resource,
        callee: Owner,
    },
    /// Tasks that run at once may wait for it in the same way.
    SharedByTasks {
        resource: Resource,
    },
    CapturedByLambda {
        resource: Resource,
        by: GoneBy,
    },
    /// A lambda closed or moved a resource that `function` passed to it, and
    /// `function` uses the resource after the lambda returns.
    GoneInLambda {
        resource: Resource,
        function: String,
        by: GoneBy,
        again: Place,
    },
    UnevenParameter {
        function: Owner,
        parameter: usize,
        resource: Resource,
        kind: Disagreement,
        by: GoneBy,
        left: Option<PathEnd>,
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
        is_in_part: bool,
        /// The second use is a `close!` too.
        is_closed_twice: bool,
    },
    NeverClosed {
        function: Owner,
        resource: Resource,
        extent: Extent,
        end: PathEnd,
        /// The call that closes it, if it has a name.
        close: Option<CloseCall>,
    },
    NamedWhole {
        resource: Resource,
    },
}

/// The way a message names a resource: by its type, or as "resource" if there
/// is no single name for the type.
#[derive(Clone, Debug)]
pub enum Resource {
    Named(String),
    StandardInput,
    Unnamed,
}

impl Resource {
    fn with_article(&self) -> String {
        match self {
            Self::Named(name) => with_article(name),
            Self::StandardInput => self.to_string(),
            Self::Unnamed => "a resource".to_owned(),
        }
    }
}

impl fmt::Display for Resource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Named(name) => write!(f, "`{name}`"),
            Self::StandardInput => f.write_str("standard input"),
            Self::Unnamed => f.write_str("resource"),
        }
    }
}

/// The code that uses a resource.
#[derive(Clone, Debug)]
pub enum Owner {
    Function(String),
    Lambda,
}

impl fmt::Display for Owner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Function(name) => write!(f, "`{name}`"),
            Self::Lambda => f.write_str("this lambda"),
        }
    }
}

/// A call of `close!` on a resource that has a name.
#[derive(Clone, Copy, Debug)]
pub struct CloseCall {
    /// Where the reader's code uses or binds the name.
    pub name: Option<Span>,
    pub result: CloseResult,
}

#[derive(Clone, Copy, Debug)]
pub enum CloseResult {
    Nothing,
    /// The function around the call can return the error with `?`.
    Propagated,
    Ignored,
}

impl CloseCall {
    /// Adds `help`, with the code of the call if the resource has a name.
    fn advise(self, error: PassError, help: &str) -> PassError {
        let Some(name) = self.name else {
            return error.help(help);
        };
        let (before, after) = match self.result {
            CloseResult::Nothing => ("", ".close!()"),
            CloseResult::Propagated => ("", ".close!()?"),
            CloseResult::Ignored => ("_ = ", ".close!()"),
        };
        let code = vec![Piece::text(before), Piece::Source(name), Piece::text(after)];
        error.rewrite(help, code)
    }
}

/// The place where a path through a function ends.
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

/// The paths, or the part of a value, for which a resource stays open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Extent {
    EveryPath,
    SomePaths,
    /// Another part of the value that contained it was closed or moved.
    PartOfValue,
}

#[derive(Clone, Copy, Debug)]
pub enum Disagreement {
    PartialParameter,
    BetweenPaths,
    /// Every path moves the parameter into a value that it drops.
    Dropped,
}

#[derive(Clone, Copy, Debug)]
pub enum JoinKind {
    Branches,
    Arms,
    /// A `&` or `|`, whose right side does not always run.
    Condition,
}

/// The way that a name lost the resource that it contained.
#[derive(Clone, Debug)]
pub enum GoneBy {
    Closing,
    Passing {
        callee: String,
    },
    /// Into another name or value.
    Moving,
    Return,
    Pattern,
}

impl GoneBy {
    fn label(&self) -> String {
        match self {
            Self::Closing => "closed here".to_owned(),
            Self::Passing { callee } => format!("`{callee}` closes or returns it"),
            Self::Moving => "moved here".to_owned(),
            Self::Return => "returned here".to_owned(),
            Self::Pattern => "destructured here".to_owned(),
        }
    }

    /// Returns the verb for a message about what a lambda cannot do.
    const fn verb(&self) -> &'static str {
        match self {
            Self::Closing => "close",
            Self::Passing { .. } => "close or return",
            Self::Moving | Self::Pattern => "move",
            Self::Return => "return",
        }
    }
}

impl ResourceError {
    #[must_use]
    pub fn at(self, at: Place) -> PassError {
        let error = self.worded().at(at.module, at.span);
        match self {
            Self::UnevenParameter { function, left, .. } => match left {
                Some(end) if end.site != at => point_at_end(error, end, &function),
                _ => error,
            },
            Self::UnevenBranches { join, kind, by, .. } => {
                error.also(join.module, join.span, other_branch(kind, &by))
            }
            Self::GoneInLambda {
                function, again, ..
            } => error.also(
                again.module,
                again.span,
                format!("`{function}` uses it again here"),
            ),
            Self::UsedAgain { gone, by, .. } => error.also(gone.module, gone.span, by.label()),
            Self::NeverClosed {
                function,
                end,
                extent,
                close,
                resource,
            } => {
                let error = if end.site == at {
                    error
                } else {
                    point_at_end(error, end, &function)
                };
                close_before(error, end.kind, extent, &resource, close)
            }
            Self::GoneInGuard { .. }
            | Self::CapturedByLambda { .. }
            | Self::NamedWhole { .. }
            | Self::SharedByTasks { .. } => error,
        }
    }

    /// Reports an error that is in a dependency's code. It marks `call`, where
    /// the reader's own package calls `callee`, which leads to that code.
    #[must_use]
    pub fn at_call(&self, call: Place, callee: &str) -> PassError {
        if let Self::SharedByTasks { resource } = self {
            return shared_by_tasks(resource).at(call.module, call.span);
        }
        let (resource, note) = match self {
            Self::UsedAgain { resource, .. } => {
                (resource, "it uses the value more than once on some path")
            }
            Self::NeverClosed { resource, .. }
            | Self::UnevenParameter { resource, .. }
            | Self::UnevenBranches { resource, .. } => {
                (resource, "it drops the value on some path")
            }
            Self::GoneInLambda { resource, .. }
            | Self::CapturedByLambda { resource, .. }
            | Self::GoneInGuard { resource, .. }
            | Self::SharedByTasks { resource }
            | Self::NamedWhole { resource } => (resource, "it copies or drops the value"),
        };
        let error = Message::new(format!(
            "`{callee}` cannot take {}",
            resource.with_article()
        ))
        .note(note)
        .note("a resource is closed or returned once");
        match callee.split_once('.') {
            Some(("List", _)) => error.help(
                "take the list apart with the pattern `[first, *rest]`, or visit it with `each!`",
            ),
            Some(("Map" | "Set", _)) => error.help(format!(
                "keep each {resource} in a record or a list, which a pattern can take apart"
            )),
            _ => error,
        }
        .at(call.module, call.span)
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each mistake")]
    fn worded(&self) -> Message {
        match self {
            Self::GoneInGuard { resource, callee } => {
                Message::new(format!("a guard cannot close or return the {resource}"))
                    .label(format!("{callee} closes or returns it"))
                    .help(format!("call {callee} in the clause's body"))
            }
            Self::CapturedByLambda { resource, by } => captured(resource, by),
            Self::SharedByTasks { resource } => shared_by_tasks(resource),
            Self::GoneInLambda {
                resource,
                function,
                by,
                ..
            } => gone_in_lambda(resource, function, by),
            Self::UnevenParameter {
                function,
                parameter,
                resource,
                kind,
                by,
                ..
            } => {
                uneven_parameter(function, resource, &ordinal(*parameter), *kind).label(by.label())
            }
            Self::UnevenBranches {
                resource, kind, by, ..
            } => uneven_branches(resource, *kind, by).label(by.label()),
            Self::UsedAgain {
                resource,
                by,
                is_in_part,
                is_closed_twice,
                ..
            } => {
                let error = if *is_in_part {
                    part_used_again(resource, by)
                } else if *is_closed_twice {
                    Message::new(format!("this {resource} is already closed"))
                        .help("remove one of the calls")
                } else {
                    used_again(resource, by)
                };
                error.label(if *is_closed_twice {
                    "closed again here"
                } else {
                    "used again here"
                })
            }
            Self::NeverClosed {
                resource, extent, ..
            } => never_closed(resource, *extent),
            Self::NamedWhole { resource } => Message::new(format!(
                "this pattern names and destructures a value that contains {}",
                resource.with_article()
            ))
            .help("name the whole value, or name its parts"),
        }
    }
}

fn point_at_end(error: PassError, end: PathEnd, function: &Owner) -> PassError {
    let label = match end.kind {
        Leaving::PropagateError => "this `?` can return while it is open".to_owned(),
        Leaving::Return => format!("{function} returns here"),
        Leaving::Ending => "this call never returns".to_owned(),
    };
    error.also(end.site.module, end.site.span, label)
}

fn gone_in_lambda(resource: &Resource, function: &str, by: &GoneBy) -> Message {
    let error = Message::new(format!(
        "this lambda cannot {} the {resource} that `{function}` passes it",
        by.verb()
    ))
    .label(by.label());
    match by {
        GoneBy::Closing => error.help(format!(
            "leave it open, since `{function}` uses it after the lambda returns"
        )),
        _ => error.help(format!(
            "return what is read from it, since `{function}` uses it after the lambda returns"
        )),
    }
}

fn shared_by_tasks(resource: &Resource) -> Message {
    let resource = match resource {
        Resource::StandardInput => resource.to_string(),
        Resource::Named(_) => format!("one {resource}"),
        Resource::Unnamed => "one resource".to_owned(),
    };
    Message::new(format!("tasks that run at once wait for {resource}"))
        .note("at most one task may read from it at a time, and at most one write to it")
        .help("let one task use it, and pass the values on through a `Shared`")
}

fn captured(resource: &Resource, by: &GoneBy) -> Message {
    let error = Message::new(format!(
        "this lambda cannot {} the {resource} it captures",
        by.verb()
    ))
    .label(by.label())
    .note("a lambda can be called any number of times");
    match by {
        GoneBy::Closing => error.help("close it after the call that takes the lambda"),
        _ => error.help("use it after the call that takes the lambda"),
    }
}

fn uneven_parameter(
    function: &Owner,
    resource: &Resource,
    ordinal: &str,
    kind: Disagreement,
) -> Message {
    match kind {
        Disagreement::PartialParameter => Message::new(format!(
            "{function} closes or returns only part of its {ordinal} parameter"
        ))
        .help(format!(
            "close or return every {resource} in it, or leave them all to the caller"
        )),
        Disagreement::BetweenPaths => Message::new(format!(
            "{function} closes or returns the {resource} in its {ordinal} parameter on only some paths"
        ))
        .help("close or return it on every path, or on none and leave it to the caller"),
        Disagreement::Dropped => Message::new(format!(
            "{function} moves the {resource} in its {ordinal} parameter and never closes it"
        ))
        .help("close it, or return the value it moves into"),
    }
}

fn uneven_branches(resource: &Resource, kind: JoinKind, by: &GoneBy) -> Message {
    let is_closed = matches!(by, GoneBy::Closing | GoneBy::Pattern);
    match (kind, is_closed) {
        (JoinKind::Condition, _) => Message::new(format!(
            "this condition {} the {resource} on only some paths",
            if is_closed { "closes" } else { "moves" }
        ))
        .help(format!(
            "use the {resource} before the condition or after it"
        )),
        (JoinKind::Arms, true) => {
            Message::new(format!("only some arms of this `is` close the {resource}"))
                .help("close it in every arm, or in none")
        }
        (JoinKind::Arms, false) => {
            Message::new(format!("only some arms of this `is` move the {resource}"))
                .help("close it in the other arms")
        }
        (JoinKind::Branches, true) => Message::new(format!(
            "only one branch of this `if` closes the {resource}"
        ))
        .help("close it in both branches, or in neither"),
        (JoinKind::Branches, false) => {
            Message::new(format!("only one branch of this `if` moves the {resource}"))
                .help("close it in the other branch")
        }
    }
}

const fn other_branch(kind: JoinKind, by: &GoneBy) -> &'static str {
    let is_closed = matches!(by, GoneBy::Closing | GoneBy::Pattern);
    match (kind, is_closed) {
        (JoinKind::Condition, _) => "the right side does not always run",
        (JoinKind::Branches, true) => "the other branch leaves it open",
        (JoinKind::Branches, false) => "the other branch does not move it",
        (JoinKind::Arms, true) => "another arm leaves it open",
        (JoinKind::Arms, false) => "another arm does not move it",
    }
}

fn used_again(resource: &Resource, by: &GoneBy) -> Message {
    match by {
        GoneBy::Closing => Message::new(format!("this {resource} is already closed"))
            .help("use it before closing it"),
        GoneBy::Passing { callee } => {
            Message::new(format!("this {resource} is already passed to `{callee}`"))
                .note("a resource is closed or returned once")
        }
        GoneBy::Moving | GoneBy::Return => {
            Message::new(format!("this {resource} is already moved"))
                .help("use the name or value it moved into")
        }
        GoneBy::Pattern => Message::new("this value is already destructured")
            .help("use the names that the pattern binds"),
    }
}

fn part_used_again(resource: &Resource, by: &GoneBy) -> Message {
    let resource = resource.with_article();
    let gone = match by {
        GoneBy::Closing => format!("this value contains {resource} that is already closed"),
        GoneBy::Passing { .. } | GoneBy::Moving | GoneBy::Return | GoneBy::Pattern => {
            format!("this value contained {resource} that is already moved")
        }
    };
    Message::new(gone).help("use its other fields one by one")
}

fn never_closed(resource: &Resource, extent: Extent) -> Message {
    Message::new(match extent {
        Extent::EveryPath => format!("this {resource} is never closed"),
        Extent::SomePaths => format!("this {resource} is not closed on every path"),
        Extent::PartOfValue => format!(
            "this value contains {} that is never closed",
            resource.with_article()
        ),
    })
}

fn close_before(
    error: PassError,
    leaving: Leaving,
    extent: Extent,
    resource: &Resource,
    close: Option<CloseCall>,
) -> PassError {
    if extent == Extent::PartOfValue {
        return error.help(format!("name the value, and close every {resource} in it"));
    }
    let Some(call) = close else {
        return error.help(match leaving {
            Leaving::Return => format!(
                "name the {resource}, or take apart the value that contains it, then close or return it"
            ),
            Leaving::PropagateError => {
                format!("name the {resource}, and close it before applying `?`")
            }
            Leaving::Ending => format!("name the {resource}, and close it first"),
        });
    };
    match leaving {
        Leaving::Return => call.advise(error, "close it or return it"),
        Leaving::PropagateError => error.help(format!(
            "name the result, close the {resource}, then apply `?` to the result"
        )),
        Leaving::Ending => call.advise(error, "close it first"),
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
