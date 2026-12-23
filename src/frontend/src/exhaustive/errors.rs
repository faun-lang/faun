//! How a gap in coverage is reported.
//!
//! [`super::covered`] finds the missing cases, and this file names them,
//! marks the code that leaves them out and says what to write.

use super::{
    Alone, Coverage, ENUMERATED, NAMED, Pattern, Unreachable, is_irrefutable, is_open,
    matches_everything, spanning, unwrapped,
};
use crate::ast::Span;
use crate::check::{Ty, View};
use crate::diagnostic::{Advised, PassError};
use crate::literal::Notation;
use crate::typed as t;
use crate::{ModuleId, Symbols};

pub(super) fn unreachable_head(
    module: ModuleId,
    what: &str,
    found: &Unreachable,
    text: &str,
) -> PassError {
    let error = PassError::at(module, found.span, format!("this {what} cannot run"))
        .label(format!("earlier {what}s match all of these values"));
    let error = match found.covered_by {
        Some(span) => error.also(module, span, "this matches them"),
        None => error,
    };
    let constructor = match found.covered_by.map(|span| span.text(text)) {
        Some("true" | "(true)") => "True",
        Some("false" | "(false)") => "False",
        _ => return error.help(format!("remove this {what}, or move it up")),
    };
    error
        .note(format!(
            "a lowercase `{}` in a pattern is a name, which matches every value",
            constructor.to_lowercase()
        ))
        .help(format!("match the constructor: `{constructor}`"))
}

/// Rejects a pattern that always matches but that lowering cannot unpack.
pub(super) fn destructured(module: ModuleId, binding: &t::Binding) -> Result<(), PassError> {
    let Some(part) = unsupported_part(&binding.pattern) else {
        return Ok(());
    };
    let message = format!("this binding cannot destructure a {part}");
    Err(PassError::at(module, binding.pattern_span, message)
        .note("a binding destructures only records, tuples and a type's one constructor")
        .help(Alone::Binding(binding).help()))
}

impl Alone<'_> {
    const fn noun(&self) -> &'static str {
        match self {
            Self::Binding(_) => "binding",
            Self::Lambda { .. } => "lambda",
        }
    }

    const fn help(&self) -> &'static str {
        match self {
            Self::Binding(_) => "test the value: `value is … else return …`",
            Self::Lambda { .. } => {
                "name the argument and test it on a line of its body: `value is P else return …`, or match it: `value is (… then …)`"
            }
        }
    }
}

impl Coverage<'_> {
    pub(super) fn uncovered_alone(
        &self,
        module: ModuleId,
        written: &Alone<'_>,
        missing: &[Vec<Pattern>],
        text: &str,
    ) -> PassError {
        let patterns = written.patterns();
        let headline = match written.columns().as_slice() {
            [Some(only)] => self.every(*only),
            _ => "every case".to_owned(),
        };
        let noun = written.noun();
        let error = PassError::at(
            module,
            written.span(text),
            format!("this {noun} does not handle {headline}"),
        );
        let error = match patterns {
            [pattern] => error.label(self.matched(pattern)),
            _ => error.label("only arguments like these match"),
        };
        let error = match self.cases(module, missing, patterns.len()).note() {
            Some(note) => error.note(note),
            None => error,
        };
        error.help(written.help())
    }

    pub(super) fn uncovered_function(
        &self,
        function: &t::Function,
        clauses: &[t::Clause],
        missing: &[Vec<Pattern>],
        text: &str,
    ) -> PassError {
        let first = &clauses[0];
        let spelled = self.symbols.spelling(function.name);
        let parameters = first.patterns.len();
        let columns = &first.signature.parameters;
        let headline = match columns.as_slice() {
            [only] => self.every(*only),
            _ => "every case".to_owned(),
        };
        let message = format!("`{spelled}` does not handle {headline}");
        let cases = self.cases(function.module, missing, parameters);
        let catch = format!("`{spelled}({}) -> …`", vec!["_"; parameters].join(", "));
        let spans = (first.pattern_spans.len() == parameters).then_some(&first.pattern_spans);
        let (span, label, named) = if let ([only], Some(spans)) = (clauses, spans) {
            let (span, label) = self.narrowest(only, spans);
            (span.unwrap_or(first.span), label, false)
        } else {
            let name = spans
                .and_then(|spans| name_span(first.span, spans, text))
                .unwrap_or(first.span);
            (name, cases.label("clause"), true)
        };
        let mut error = PassError::at(function.module, span, message).label(label);
        if (!named || matches!(cases, Missing::Several(..)))
            && let Some(note) = cases.note()
        {
            error = error.note(note);
        }
        if clauses.len() > 1
            && let Some(guarded) = clauses.iter().find(|clause| clause.guard.is_some())
        {
            error = error.note(if compares_in_head(guarded) {
                "a comparison can fail, so a clause with one does not cover its values"
            } else {
                "a guard can fail, so a clause with one does not cover its values"
            });
        }
        let error = explain_open_row(error, columns);
        let needs_else = clauses.last().is_some_and(|last| {
            last.guard.is_some()
                && !compares_in_head(last)
                && last.patterns.iter().all(is_irrefutable)
        });
        if needs_else {
            return error.help(NEEDS_ELSE);
        }
        error.help(cases.help("clause", &catch))
    }

    pub(super) fn uncovered_match(
        &self,
        module: ModuleId,
        value: &t::Expr,
        arms: &[t::Arm],
        missing: &[Vec<Pattern>],
    ) -> PassError {
        let message = format!("this `is` does not handle {}", self.every(value.ty));
        let cases = self.cases(module, missing, 1);
        let mut error = PassError::at(module, value.span, message).label(cases.label("arm"));
        if matches!(cases, Missing::Several(..))
            && let Some(note) = cases.note()
        {
            error = error.note(note);
        }
        if arms.iter().any(|arm| arm.guard.is_some()) {
            error = error.note("a guard can fail, so an arm with one does not cover its values");
        }
        let error = explain_open_row(error, &[value.ty]);
        let needs_else = arms
            .last()
            .is_some_and(|last| last.guard.is_some() && is_irrefutable(&last.pattern));
        if needs_else {
            return error.help(NEEDS_ELSE);
        }
        error.help(cases.help("arm", "`_ then …`"))
    }

    fn every(&self, ty: Ty) -> String {
        match ty.view() {
            View::Named(name, _) if name == self.prelude.list => "every list".to_owned(),
            View::Named(name, _) if name == self.prelude.nat || name == self.prelude.int => {
                "every number".to_owned()
            }
            View::Named(name, _) if name == self.prelude.str_ => "every string".to_owned(),
            View::Named(name, _)
                if self.declarations.contains_key(&name)
                    && self
                        .constructors
                        .get(&name)
                        .is_some_and(|variants| variants.len() > 1) =>
            {
                format!("every constructor of `{}`", self.symbols.spelling(name))
            }
            View::Variants(..) => "every tag".to_owned(),
            _ => "every case".to_owned(),
        }
    }

    fn cases(&self, module: ModuleId, missing: &[Vec<Pattern>], parameters: usize) -> Missing {
        let is_complete = missing.len() < ENUMERATED;
        let missing = &self.writable_rows(module, missing)[..];
        if let [only] = missing
            && only.iter().all(|pattern| matches!(pattern, Pattern::Wild))
        {
            return Missing::Rest;
        }
        let case = |row: &Vec<Pattern>| {
            if row.iter().all(|pattern| matches!(pattern, Pattern::Wild)) {
                return "every other value".to_owned();
            }
            let written = self.render_all(row, self.symbols);
            match row.as_slice() {
                [pattern] => open_length(pattern).map_or_else(
                    || format!("`{written}`"),
                    |count| format!("lists of {} or more, `{written}`", words(count)),
                ),
                _ if parameters > 1 => format!("`({written})`"),
                _ => format!("`{written}`"),
            }
        };
        if let [only] = missing {
            return Missing::One(case(only));
        }
        // Name the fourth case instead of listing it as a count of one.
        let shown = if missing.len() == NAMED + 1 {
            missing.len()
        } else {
            NAMED.min(missing.len())
        };
        let more = is_complete.then(|| missing.len() - shown);
        Missing::Several(missing[..shown].iter().map(case).collect(), more)
    }

    fn narrowest(&self, clause: &t::Clause, spans: &[Span]) -> (Option<Span>, String) {
        if clause.guard.is_some() {
            let label = if compares_in_head(clause) {
                "only equal values match"
            } else {
                "this matches only when its guard is `True`"
            };
            return (spanning(spans), label.to_owned());
        }
        let narrow: Vec<_> = clause
            .patterns
            .iter()
            .zip(spans)
            .filter(|(pattern, _)| !is_irrefutable(pattern))
            .collect();
        match narrow.as_slice() {
            [(pattern, span)] => (Some(**span), self.matched(pattern)),
            [] => (
                spanning(spans),
                "only arguments like these match".to_owned(),
            ),
            [(_, first), .., (_, last)] => (
                spanning(&[**first, **last]),
                "only arguments like these match".to_owned(),
            ),
        }
    }

    fn matched(&self, pattern: &t::Pattern) -> String {
        let pattern = unwrapped(pattern);
        match pattern {
            t::Pattern::List(..) | t::Pattern::Ending(..) if !pattern.has_alternatives() => {
                let list = self.pattern(pattern);
                match (&list, open_length(&list)) {
                    (_, Some(length)) => format!("only lists of {} or more match", words(length)),
                    (Pattern::List(elements), _) if elements.is_empty() => {
                        "only the empty list matches".to_owned()
                    }
                    (Pattern::List(elements), _) if matches_everything(elements) => {
                        format!("only lists of exactly {} match", words(elements.len()))
                    }
                    _ => "only some lists match".to_owned(),
                }
            }
            t::Pattern::List(..) | t::Pattern::Ending(..) => "only some lists match".to_owned(),
            t::Pattern::Number {
                magnitude,
                sign,
                notation,
            } => {
                let written = match u32::try_from(magnitude).ok().and_then(char::from_u32) {
                    Some(written) if *notation == Notation::Character => format!("{written:?}"),
                    _ if sign.is_negative() => format!("-{magnitude}"),
                    _ => magnitude.to_string(),
                };
                format!("only `{written}` matches")
            }
            t::Pattern::Range(..) => "only the numbers in this range match".to_owned(),
            t::Pattern::String(bytes) => {
                format!("only `{:?}` matches", String::from_utf8_lossy(bytes))
            }
            t::Pattern::Tuple(_) => "only some tuples match".to_owned(),
            t::Pattern::Record(..) => "only some records match".to_owned(),
            t::Pattern::Or(_) => "only these alternatives match".to_owned(),
            _ => "only this pattern matches".to_owned(),
        }
    }

    fn render_all(&self, patterns: &[Pattern], symbols: &Symbols) -> String {
        patterns
            .iter()
            .map(|pattern| self.render(pattern, symbols))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn render(&self, pattern: &Pattern, symbols: &Symbols) -> String {
        match pattern {
            Pattern::Wild | Pattern::Range | Pattern::Text(_) | Pattern::Number(..) => {
                "_".to_owned()
            }
            _ if let Some(number) = self.number(pattern) => number.to_string(),
            Pattern::Constructor(name, fields) | Pattern::Tag(name, fields)
                if fields.is_empty() =>
            {
                symbols.spelling(*name).to_owned()
            }
            Pattern::Constructor(name, fields) | Pattern::Tag(name, fields) => format!(
                "{}({})",
                symbols.spelling(*name),
                self.render_all(fields, symbols)
            ),
            Pattern::Tuple(members) => format!("({})", self.render_all(members, symbols)),
            Pattern::List(elements) => format!("[{}]", self.render_all(elements, symbols)),
            Pattern::Open(first, last) => {
                let elements = |patterns: &[Pattern]| -> Vec<String> {
                    patterns
                        .iter()
                        .map(|pattern| self.render(pattern, symbols))
                        .collect()
                };
                let mut written = elements(first);
                written.push("*_".to_owned());
                written.extend(elements(last));
                format!("[{}]", written.join(", "))
            }
            Pattern::Record(fields) => format!(
                "{{{}}}",
                fields
                    .iter()
                    .map(|(name, field)| format!(
                        "{}: {}",
                        symbols.spelling(*name),
                        self.render(field, symbols)
                    ))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

fn explain_open_row(error: PassError, columns: &[Ty]) -> PassError {
    match columns {
        [only] if is_open(&Some(*only)) => {
            error.note("the caller chooses the tags that `*` stands for")
        }
        _ => error,
    }
}

enum Missing {
    Rest,
    One(String),
    Several(Vec<String>, Option<usize>),
}

impl Missing {
    fn note(&self) -> Option<String> {
        match self {
            Self::Rest => None,
            Self::One(case) => Some(format!("the missing case is {case}")),
            Self::Several(cases, more) => {
                let mut items = cases.clone();
                match more {
                    Some(0) => {}
                    Some(more) => items.push(format!("{more} more")),
                    None => items.push("more".to_owned()),
                }
                Some(format!("the missing cases are {}", listed(&items)))
            }
        }
    }

    fn label(&self, what: &str) -> String {
        match self {
            Self::Rest => format!("no {what} matches the other values"),
            Self::One(case) => format!("no {what} matches {case}"),
            Self::Several(cases, Some(more)) => {
                format!("no {what} matches the {} cases below", cases.len() + more)
            }
            Self::Several(_, None) => format!("no {what} matches the cases below"),
        }
    }

    fn help(&self, what: &str, catch: &str) -> String {
        match self {
            Self::Rest => format!("add a catch-all {what}: {catch}"),
            Self::One(_) => format!("add {} for it, or a catch-all: {catch}", article(what)),
            Self::Several(..) => format!("add {what}s for them, or a catch-all: {catch}"),
        }
    }
}

fn article(noun: &str) -> String {
    if noun.starts_with(['a', 'e', 'i', 'o', 'u']) {
        format!("an {noun}")
    } else {
        format!("a {noun}")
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

const NEEDS_ELSE: &str = "write the result for when every condition is false: `else …`";

fn words(count: usize) -> String {
    const WORDS: [&str; 11] = [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
    ];
    WORDS
        .get(count)
        .map_or_else(|| count.to_string(), |word| (*word).to_owned())
}

/// A guard within the last parameter span is an equality test from the clause
/// head.
fn compares_in_head(clause: &t::Clause) -> bool {
    match (&clause.guard, clause.pattern_spans.last()) {
        (Some(guard), Some(last)) => guard.span.end <= last.end,
        _ => false,
    }
}

fn unsupported_part(pattern: &t::Pattern) -> Option<&'static str> {
    match pattern {
        t::Pattern::Tag(..) => Some("tag"),
        t::Pattern::List(..) | t::Pattern::Ending(..) => Some("list"),
        t::Pattern::Constructor(_, parts) | t::Pattern::Tuple(parts) => {
            parts.iter().find_map(unsupported_part)
        }
        t::Pattern::Record(fields, _) => {
            fields.iter().find_map(|(_, field)| unsupported_part(field))
        }
        _ => None,
    }
}

/// How long the lists are, where the pattern says no more of them.
fn open_length(pattern: &Pattern) -> Option<usize> {
    match pattern {
        Pattern::Open(first, last) if matches_everything(first) && matches_everything(last) => {
            Some(first.len() + last.len())
        }
        _ => None,
    }
}

fn name_span(clause: Span, spans: &[Span], text: &str) -> Option<Span> {
    let start = usize::try_from(clause.start).ok()?;
    let first = usize::try_from(spans.first()?.start).ok()?;
    let head = text.get(start..first)?;
    let name = head
        .strip_suffix('(')
        .or_else(|| head.trim_end().strip_suffix('('))?;
    let name = name.trim_end();
    (!name.is_empty()).then(|| Span::new(start, start + name.len()))
}
