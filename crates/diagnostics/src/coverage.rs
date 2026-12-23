//! What can be wrong with the cases a definition or an `is` handles.

use std::fmt;

use crate::Span;
use crate::diagnostic::{Advised, Message, ModuleSite, PassError, Piece};

/// One of several patterns tried in order.
#[derive(Clone, Copy, Debug)]
pub enum Branch {
    Clause,
    Arm,
}

impl Branch {
    const fn with_article(self) -> &'static str {
        match self {
            Self::Clause => "a clause",
            Self::Arm => "an arm",
        }
    }
}

impl fmt::Display for Branch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Clause => "clause",
            Self::Arm => "arm",
        })
    }
}

/// What has one pattern, with no other to match what it leaves out.
#[derive(Clone, Copy, Debug)]
pub enum Alone {
    Binding {
        pattern: Span,
        value: Span,
        /// The pattern is `A | B`, without parentheses.
        is_bare: bool,
    },
    /// A lambda with one parameter.
    Lambda {
        pattern: Span,
        body: Span,
        name: ParameterName,
    },
    /// A lambda with several.
    Parameters,
}

/// What to call the value that a lambda's pattern matches.
#[derive(Clone, Copy, Debug)]
pub enum ParameterName {
    /// The pattern names it, as in `shape is Circle(r)`.
    Written(Span),
    /// No name in the lambda is this one.
    Free(&'static str),
}

impl Alone {
    /// Adds the test that replaces the pattern.
    pub(crate) fn advise(self, error: PassError) -> PassError {
        match self {
            Self::Binding {
                pattern,
                value,
                is_bare,
            } => {
                let (is, or_else) = if is_bare {
                    (" is (", ") else return …")
                } else {
                    (" is ", " else return …")
                };
                let code = vec![
                    Piece::Receiver(value),
                    Piece::text(is),
                    Piece::Source(pattern),
                    Piece::text(or_else),
                ];
                error.rewrite("test the value", code)
            }
            Self::Lambda {
                pattern,
                body,
                name,
            } => {
                let mut code = match name {
                    ParameterName::Written(name) => {
                        vec![Piece::text("|"), Piece::Source(name), Piece::text("| if ")]
                    }
                    ParameterName::Free(name) => {
                        vec![Piece::Text(format!("|{name}| if {name} is "))]
                    }
                };
                code.extend([
                    Piece::Source(pattern),
                    Piece::text(" then "),
                    Piece::Source(body),
                    Piece::text(" else …"),
                ]);
                error.rewrite("test the argument in the lambda's body", code)
            }
            Self::Parameters => error.help(
                "name the argument, and test it in the lambda's body: `if x is … then … else …`",
            ),
        }
    }
}

impl fmt::Display for Alone {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Binding { .. } => "binding",
            Self::Lambda { .. } | Self::Parameters => "lambda",
        })
    }
}

/// Every value there is to match.
#[derive(Clone, Debug)]
pub enum Whole {
    Lists,
    Numbers,
    Strings,
    /// The constructors of the type of this name.
    Constructors(String),
    Tags,
    Cases,
}

impl fmt::Display for Whole {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lists => f.write_str("every list"),
            Self::Numbers => f.write_str("every number"),
            Self::Strings => f.write_str("every string"),
            Self::Constructors(owner) => write!(f, "every constructor of `{owner}`"),
            Self::Tags => f.write_str("every tag"),
            Self::Cases => f.write_str("every case"),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Case {
    /// Whatever the other cases listed leave out.
    Others,
    Pattern(String),
    /// Lists of `least` elements or more, which `pattern` matches.
    OpenLists {
        least: usize,
        pattern: String,
    },
}

impl fmt::Display for Case {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Others => f.write_str("every other value"),
            Self::Pattern(pattern) => write!(f, "`{pattern}`"),
            Self::OpenLists { least, pattern } => {
                write!(f, "lists of {} or more, `{pattern}`", words(*least))
            }
        }
    }
}

#[derive(Clone, Debug)]
pub enum Missing {
    /// No pattern describes the cases better than `_`.
    Rest,
    One(Case),
    Several {
        shown: Vec<Case>,
        /// How many more there are, where all of them were counted.
        more: Option<usize>,
    },
}

impl Missing {
    fn note(&self) -> Option<String> {
        match self {
            Self::Rest => None,
            Self::One(case) => Some(format!("the missing case is {case}")),
            Self::Several { shown, more } => {
                let mut items: Vec<_> = shown.iter().map(Case::to_string).collect();
                match more {
                    Some(0) => {}
                    Some(more) => items.push(format!("{more} more")),
                    None => items.push("more".to_owned()),
                }
                Some(format!("the missing cases are {}", listed(&items)))
            }
        }
    }

    fn label(&self, branch: Branch) -> String {
        match self {
            Self::Rest => format!("no {branch} matches the other values"),
            Self::One(case) => format!("no {branch} matches {case}"),
            Self::Several {
                shown,
                more: Some(more),
            } => format!("no {branch} matches the {} cases below", shown.len() + more),
            Self::Several { more: None, .. } => format!("no {branch} matches the cases below"),
        }
    }

    fn help(&self, branch: Branch, catch: &str) -> String {
        match self {
            Self::Rest => format!("add a catch-all {branch}: {catch}"),
            Self::One(_) => format!(
                "add {} for it, or a catch-all: {catch}",
                branch.with_article()
            ),
            Self::Several { .. } => format!("add {branch}s for them, or a catch-all: {catch}"),
        }
    }
}

/// What a pattern that does not match every value matches.
#[derive(Clone, Debug)]
pub enum Matched {
    /// Lists of this many elements or more.
    ListsFrom(usize),
    ListsOf(usize),
    EmptyList,
    SomeLists,
    /// The number or character, as written.
    Number(String),
    Range,
    Text(String),
    SomeTuples,
    SomeRecords,
    Alternatives,
    ThisPattern,
    /// The patterns of several parameters.
    Arguments,
    /// `==` compares a parameter.
    EqualValues,
    TrueGuard,
}

impl fmt::Display for Matched {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ListsFrom(least) => write!(f, "only lists of {} or more match", words(*least)),
            Self::ListsOf(length) => write!(f, "only lists of exactly {} match", words(*length)),
            Self::EmptyList => f.write_str("only the empty list matches"),
            Self::SomeLists => f.write_str("only some lists match"),
            Self::Number(written) => write!(f, "only `{written}` matches"),
            Self::Range => f.write_str("only the numbers in this range match"),
            Self::Text(text) => write!(f, "only `{text:?}` matches"),
            Self::SomeTuples => f.write_str("only some tuples match"),
            Self::SomeRecords => f.write_str("only some records match"),
            Self::Alternatives => f.write_str("only these alternatives match"),
            Self::ThisPattern => f.write_str("only this pattern matches"),
            Self::Arguments => f.write_str("only arguments like these match"),
            Self::EqualValues => f.write_str("only equal values match"),
            Self::TrueGuard => f.write_str("this matches only when its guard is `True`"),
        }
    }
}

/// A condition that keeps a clause or an arm from covering what it matches.
#[derive(Clone, Copy, Debug)]
pub enum Condition {
    /// `==` in a clause's head.
    Comparison,
    ClauseGuard,
    ArmGuard,
}

impl Condition {
    const fn note(self) -> &'static str {
        match self {
            Self::Comparison => {
                "a comparison can fail, so a clause with one does not cover its values"
            }
            Self::ClauseGuard => "a guard can fail, so a clause with one does not cover its values",
            Self::ArmGuard => "a guard can fail, so an arm with one does not cover its values",
        }
    }
}

/// What clauses or arms leave out.
#[derive(Clone, Debug)]
pub struct Gap {
    pub whole: Whole,
    pub missing: Missing,
    pub condition: Option<Condition>,
    /// The caller may add tags to those matched.
    pub is_open_row: bool,
    /// The last clause or arm would match everything but for its guard.
    pub needs_else: bool,
}

impl Gap {
    fn advise(&self, mut error: Message, help: String) -> Message {
        if let Some(condition) = self.condition {
            error = error.note(condition.note());
        }
        if self.is_open_row {
            error = error.note("the caller chooses the tags that `*` stands for");
        }
        error.help(if self.needs_else {
            "write the result for when every condition is false: `else …`".to_owned()
        } else {
            help
        })
    }
}

/// What the error of a function with a gap marks.
#[derive(Clone, Debug)]
pub enum Marked {
    /// The patterns of its only clause.
    Patterns(Matched),
    Name,
}

#[must_use]
pub fn uncovered_function(name: &str, parameters: usize, marked: &Marked, gap: &Gap) -> Message {
    let missing = &gap.missing;
    let error = Message::from(format!("`{name}` does not handle {}", gap.whole));
    let (error, is_listed_below) = match marked {
        Marked::Patterns(matched) => (error.label(matched.to_string()), true),
        Marked::Name => (
            error.label(missing.label(Branch::Clause)),
            matches!(missing, Missing::Several { .. }),
        ),
    };
    let error = match missing.note() {
        Some(note) if is_listed_below => error.note(note),
        _ => error,
    };
    let catch = format!("`{name}({}) -> …`", vec!["_"; parameters].join(", "));
    gap.advise(error, missing.help(Branch::Clause, &catch))
}

#[must_use]
pub fn uncovered_is(gap: &Gap) -> Message {
    let missing = &gap.missing;
    let error = Message::from(format!("this `is` does not handle {}", gap.whole))
        .label(missing.label(Branch::Arm));
    let error = match missing.note() {
        Some(note) if matches!(missing, Missing::Several { .. }) => error.note(note),
        _ => error,
    };
    gap.advise(error, missing.help(Branch::Arm, "`_ then …`"))
}

#[must_use]
pub fn uncovered_alone(
    alone: Alone,
    ModuleSite { module, span }: ModuleSite,
    whole: &Whole,
    matched: &Matched,
    missing: &Missing,
) -> PassError {
    let error =
        Message::from(format!("this {alone} does not handle {whole}")).label(matched.to_string());
    let error = match missing.note() {
        Some(note) => error.note(note),
        None => error,
    };
    alone.advise(error.at(module, span))
}

/// A part of a value that a binding's pattern cannot take apart.
#[derive(Clone, Copy, Debug)]
pub enum BoundPart {
    Tag,
    List,
}

/// A pattern that always matches, but that no binding destructures.
#[must_use]
pub fn destructuring_binding(
    part: BoundPart,
    binding: Alone,
    ModuleSite { module, span }: ModuleSite,
) -> PassError {
    let error = Message::from(match part {
        BoundPart::Tag => "this binding cannot destructure a tag",
        BoundPart::List => "this binding cannot destructure a list",
    })
    .note("a binding destructures only records, tuples and a type's one constructor");
    binding.advise(error.at(module, span))
}

/// How the values that a clause or an arm matches compare to those of the
/// earlier ones, which match all of them.
#[derive(Clone, Copy, Debug)]
pub enum Overlap {
    /// One earlier clause matches the same values.
    Same,
    /// One earlier clause matches these and more.
    Narrower,
    /// It matches all that an earlier one does, which could not run after it.
    Wider,
    Partial,
}

/// The one earlier clause or arm that matches all that a later one does.
#[derive(Clone, Copy, Debug)]
pub struct Earlier {
    pub span: Span,
    /// The constructor its name was meant to be, as `True` for `true`.
    pub meant: Option<&'static str>,
}

#[must_use]
pub fn unreachable(
    branch: Branch,
    ModuleSite { module, span }: ModuleSite,
    earlier: Option<Earlier>,
    overlap: Overlap,
) -> PassError {
    let error = Message::from(format!("this {branch} cannot run"))
        .label(format!("earlier {branch}s match all of these values"))
        .at(module, span);
    let error = match earlier {
        Some(earlier) => error.also(module, earlier.span, "this matches them"),
        None => error,
    };
    match earlier.and_then(|earlier| earlier.meant) {
        Some(constructor) => error
            .note(format!(
                "a lowercase `{}` in a pattern is a name, which matches every value",
                constructor.to_lowercase()
            ))
            .help(format!("match the constructor: `{constructor}`")),
        None => error.help(match overlap {
            Overlap::Same => format!("remove one of the two {branch}s"),
            Overlap::Narrower => {
                format!("move this {branch} above the one that matches them, or remove it")
            }
            Overlap::Wider => format!("remove this {branch}"),
            Overlap::Partial => format!("remove this {branch}, or move it up"),
        }),
    }
}

fn listed(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [only] => only.clone(),
        [first, second] => format!("{first} and {second}"),
        [init @ .., last] => format!("{}, and {last}", init.join(", ")),
    }
}

fn words(count: usize) -> String {
    const WORDS: [&str; 11] = [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
    ];
    WORDS
        .get(count)
        .map_or_else(|| count.to_string(), |word| (*word).to_owned())
}
