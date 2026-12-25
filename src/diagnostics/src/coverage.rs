//! Values that no clause, arm or pattern handles, and clauses and arms that can
//! never run.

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

/// Code with only one pattern, which has to match every value.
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
    /// A lambda with several parameters.
    Parameters,
}

/// The name to give a lambda's parameter in the suggested code.
#[derive(Clone, Copy, Debug)]
pub enum ParameterName {
    /// The pattern names it, as in `shape is Circle(r)`.
    Written(Span),
    /// The pattern has no name for it. The lambda does not use this name.
    Free(&'static str),
}

impl Alone {
    /// Adds a help that tests the value in place of matching it here.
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
            } => error.rewrite(
                "test the argument in the lambda's body",
                tested_in_body(pattern, body, name),
            ),
            Self::Parameters => error.help(
                "name the argument, and test it in the lambda's body: `if x is … then … else …`",
            ),
        }
    }
}

fn tested_in_body(pattern: Span, body: Span, name: ParameterName) -> Vec<Piece> {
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
    code
}

impl fmt::Display for Alone {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Binding { .. } => "binding",
            Self::Lambda { .. } | Self::Parameters => "lambda",
        })
    }
}

/// All the values that the patterns have to match.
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
    /// Every value that the other cases in the list leave out.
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
        /// The number of cases that are not shown, or `None` if the cases were
        /// not all counted.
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

/// The values that a pattern matches, if it does not match every value.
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

/// A condition that can fail. Its clause or arm then does not run for the
/// values that the patterns match, so they still need to be handled elsewhere.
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

/// The values that the clauses of a function or the arms of an `is` leave out.
#[derive(Clone, Debug)]
pub struct Gap {
    pub whole: Whole,
    pub missing: Missing,
    pub condition: Option<Condition>,
    /// Whether the type is a row with a `*`, where the caller can add tags.
    pub is_open_row: bool,
    /// Whether the last clause or arm has a guard and patterns that match every
    /// value.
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

/// The code that the error marks in a function that leaves out values.
#[derive(Clone, Debug)]
pub enum Marked {
    /// The patterns of its only clause.
    Patterns(Matched),
    Name,
}

#[must_use]
pub fn uncovered_function(name: &str, parameters: usize, marked: &Marked, gap: &Gap) -> Message {
    let missing = &gap.missing;
    let error = Message::new(format!("`{name}` does not handle {}", gap.whole));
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
    let error = Message::new(format!("this `is` does not handle {}", gap.whole))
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
        Message::new(format!("this {alone} does not handle {whole}")).label(matched.to_string());
    let error = match missing.note() {
        Some(note) => error.note(note),
        None => error,
    };
    alone.advise(error.at(module, span))
}

/// How the values of a clause or an arm that cannot run compare to the values
/// of the earlier ones. The earlier ones together match all of its values.
#[derive(Clone, Copy, Debug)]
pub enum Overlap {
    /// One earlier clause matches the same values.
    Same(Earlier),
    /// One earlier clause matches these values and more.
    Narrower(Earlier),
    /// Several earlier clauses together match its values. It matches every value
    /// of one of them, so that one could not run if it came later.
    Wider,
    Partial,
}

impl Overlap {
    const fn earlier(self) -> Option<Earlier> {
        match self {
            Self::Same(earlier) | Self::Narrower(earlier) => Some(earlier),
            Self::Wider | Self::Partial => None,
        }
    }
}

/// The earlier clause or arm that matches every value of a later one.
#[derive(Clone, Copy, Debug)]
pub struct Earlier {
    pub span: Span,
    /// The constructor that its name was meant to be. In a pattern, `true` is a
    /// name that matches every value, and the author probably meant `True`.
    pub meant: Option<&'static str>,
}

#[must_use]
pub fn unreachable(
    branch: Branch,
    ModuleSite { module, span }: ModuleSite,
    overlap: Overlap,
) -> PassError {
    let error = Message::new(format!("this {branch} cannot run"))
        .label(format!("earlier {branch}s match all of these values"))
        .at(module, span);
    let earlier = overlap.earlier();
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
            Overlap::Same(_) => format!("remove one of the two {branch}s"),
            Overlap::Narrower(_) => {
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
