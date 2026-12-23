//! Describes a gap in coverage for its error.
//!
//! [`super::covered`] finds the missing cases. This file renders them, and
//! finds the code that leaves them out.

use super::{
    Alone, Branch, Coverage, ENUMERATED, NAMED, Pattern, Unreachable, is_irrefutable, is_open,
    matches_everything, spanning, unwrapped,
};
use crate::ast::Span;
use crate::check::{Ty, View};
use crate::diagnostic::{ModuleSite, PassError};
use crate::literal::Notation;
use crate::spelling::lone_parameter;
use crate::typed as t;
use crate::{ModuleId, Symbols};
use faun_diagnostics::coverage::{
    self, BoundPart, Case, Condition, Earlier, Gap, Marked, Matched, Missing, Whole,
};

pub(super) fn unreachable_head(
    module: ModuleId,
    branch: Branch,
    found: &Unreachable,
    text: &str,
) -> PassError {
    let earlier = found.covered_by.map(|span| Earlier {
        span,
        meant: match span.text(text) {
            "true" | "(true)" => Some("True"),
            "false" | "(false)" => Some("False"),
            _ => None,
        },
    });
    let at = ModuleSite {
        module,
        span: found.span,
    };
    coverage::unreachable(branch, at, earlier, found.overlap)
}

/// Rejects a pattern that always matches but that lowering cannot unpack.
pub(super) fn destructured(module: ModuleId, binding: &t::Binding) -> Result<(), PassError> {
    unsupported_part(&binding.pattern).map_or(Ok(()), |part| {
        let at = ModuleSite {
            module,
            span: binding.pattern_span,
        };
        Err(coverage::destructuring_binding(part, alone(binding), at))
    })
}

const fn alone(binding: &t::Binding) -> coverage::Alone {
    coverage::Alone::Binding {
        pattern: binding.pattern_span,
        value: binding.value.span,
        is_bare: false,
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
        let whole = match written.columns().as_slice() {
            [Some(only)] => self.whole(*only),
            _ => Whole::Cases,
        };
        let matched = match patterns {
            [pattern] => self.matched(pattern),
            _ => Matched::Arguments,
        };
        let span = written.span(text);
        let kind = match written {
            Alone::Binding(binding) => alone(binding),
            Alone::Lambda { patterns, body, .. } if patterns.len() == 1 => {
                let pattern = Span {
                    start: span.start + 1,
                    end: span.end - 1,
                };
                lone_parameter(pattern, body.span, text)
            }
            Alone::Lambda { .. } => coverage::Alone::Parameters,
        };
        let missing = self.missing_cases(module, missing, patterns.len());
        let at = ModuleSite { module, span };
        coverage::uncovered_alone(kind, at, &whole, &matched, &missing)
    }

    pub(super) fn uncovered_function(
        &self,
        function: &t::Function,
        clauses: &[t::Clause],
        missing: &[Vec<Pattern>],
        text: &str,
    ) -> PassError {
        let first = &clauses[0];
        let parameters = first.patterns.len();
        let columns = &first.signature.parameters;
        let spans = (first.pattern_spans.len() == parameters).then_some(&first.pattern_spans);
        let (span, marked) = if let ([only], Some(spans)) = (clauses, spans) {
            let (span, matched) = self.narrowest(only, spans);
            (span, Marked::Patterns(matched))
        } else {
            let name = spans.and_then(|spans| name_span(first.span, spans, text));
            (name, Marked::Name)
        };
        let guarded = clauses.iter().find(|clause| clause.guard.is_some());
        let gap = Gap {
            whole: match columns.as_slice() {
                [only] => self.whole(*only),
                _ => Whole::Cases,
            },
            missing: self.missing_cases(function.module, missing, parameters),
            condition: guarded.filter(|_| clauses.len() > 1).map(|guarded| {
                if compares_in_head(guarded) {
                    Condition::Comparison
                } else {
                    Condition::ClauseGuard
                }
            }),
            is_open_row: is_one_open_row(columns),
            needs_else: clauses.last().is_some_and(|last| {
                last.guard.is_some()
                    && !compares_in_head(last)
                    && last.patterns.iter().all(is_irrefutable)
            }),
        };
        let name = self.symbols.spelling(function.name);
        coverage::uncovered_function(name, parameters, &marked, &gap)
            .at(function.module, span.unwrap_or(first.span))
    }

    pub(super) fn uncovered_match(
        &self,
        module: ModuleId,
        value: &t::Expr,
        arms: &[t::Arm],
        missing: &[Vec<Pattern>],
    ) -> PassError {
        let gap = Gap {
            whole: self.whole(value.ty),
            missing: self.missing_cases(module, missing, 1),
            condition: (arms.iter())
                .any(|arm| arm.guard.is_some())
                .then_some(Condition::ArmGuard),
            is_open_row: is_one_open_row(&[value.ty]),
            needs_else: arms
                .last()
                .is_some_and(|last| last.guard.is_some() && is_irrefutable(&last.pattern)),
        };
        coverage::uncovered_is(&gap).at(module, value.span)
    }

    fn whole(&self, ty: Ty) -> Whole {
        match ty.view() {
            View::Named(name, _) if name == self.prelude.list => Whole::Lists,
            View::Named(name, _) if name == self.prelude.nat || name == self.prelude.int => {
                Whole::Numbers
            }
            View::Named(name, _) if name == self.prelude.str_ => Whole::Strings,
            View::Named(name, _)
                if self.declarations.contains_key(&name)
                    && self
                        .constructors
                        .get(&name)
                        .is_some_and(|variants| variants.len() > 1) =>
            {
                Whole::Constructors(self.symbols.spelling(name).to_owned())
            }
            View::Variants(..) => Whole::Tags,
            _ => Whole::Cases,
        }
    }

    fn missing_cases(
        &self,
        module: ModuleId,
        missing: &[Vec<Pattern>],
        parameters: usize,
    ) -> Missing {
        let is_complete = missing.len() < ENUMERATED;
        let missing = &self.writable_rows(module, missing)[..];
        if let [only] = missing
            && matches_everything(only)
        {
            return Missing::Rest;
        }
        let case = |row: &Vec<Pattern>| {
            if matches_everything(row) {
                return Case::Others;
            }
            let pattern = self.render_all(row, self.symbols);
            match row.as_slice() {
                [only] => match open_length(only) {
                    Some(least) => Case::OpenLists { least, pattern },
                    None => Case::Pattern(pattern),
                },
                _ if parameters > 1 => Case::Pattern(format!("({pattern})")),
                _ => Case::Pattern(pattern),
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
        Missing::Several {
            shown: missing[..shown].iter().map(case).collect(),
            more: is_complete.then(|| missing.len() - shown),
        }
    }

    /// The patterns that keep a function's only clause from matching every
    /// value, and what they match.
    fn narrowest(&self, clause: &t::Clause, spans: &[Span]) -> (Option<Span>, Matched) {
        if clause.guard.is_some() {
            let matched = if compares_in_head(clause) {
                Matched::EqualValues
            } else {
                Matched::TrueGuard
            };
            return (spanning(spans), matched);
        }
        let narrow: Vec<_> = clause
            .patterns
            .iter()
            .zip(spans)
            .filter(|(pattern, _)| !is_irrefutable(pattern))
            .collect();
        match narrow.as_slice() {
            [(pattern, span)] => (Some(**span), self.matched(pattern)),
            [] => (spanning(spans), Matched::Arguments),
            [(_, first), .., (_, last)] => (spanning(&[**first, **last]), Matched::Arguments),
        }
    }

    fn matched(&self, pattern: &t::Pattern) -> Matched {
        let pattern = unwrapped(pattern);
        match pattern {
            t::Pattern::List(..) | t::Pattern::Ending(..) if !pattern.has_alternatives() => {
                let list = self.pattern(pattern);
                match (&list, open_length(&list)) {
                    (_, Some(least)) => Matched::ListsFrom(least),
                    (Pattern::List(elements), _) if elements.is_empty() => Matched::EmptyList,
                    (Pattern::List(elements), _) if matches_everything(elements) => {
                        Matched::ListsOf(elements.len())
                    }
                    _ => Matched::SomeLists,
                }
            }
            t::Pattern::List(..) | t::Pattern::Ending(..) => Matched::SomeLists,
            t::Pattern::Number {
                magnitude,
                sign,
                notation,
            } => Matched::Number(
                match u32::try_from(magnitude).ok().and_then(char::from_u32) {
                    Some(written) if *notation == Notation::Character => format!("{written:?}"),
                    _ if sign.is_negative() => format!("-{magnitude}"),
                    _ => magnitude.to_string(),
                },
            ),
            t::Pattern::Range(..) => Matched::Range,
            t::Pattern::String(bytes) => Matched::Text(String::from_utf8_lossy(bytes).into_owned()),
            t::Pattern::Tuple(_) => Matched::SomeTuples,
            t::Pattern::Record(..) => Matched::SomeRecords,
            t::Pattern::Or(_) => Matched::Alternatives,
            _ => Matched::ThisPattern,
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

fn is_one_open_row(columns: &[Ty]) -> bool {
    matches!(columns, [only] if is_open(&Some(*only)))
}

/// A guard within the last parameter span is an equality test from the clause
/// head.
fn compares_in_head(clause: &t::Clause) -> bool {
    match (&clause.guard, clause.pattern_spans.last()) {
        (Some(guard), Some(last)) => guard.span.end <= last.end,
        _ => false,
    }
}

fn unsupported_part(pattern: &t::Pattern) -> Option<BoundPart> {
    match pattern {
        t::Pattern::Tag(..) => Some(BoundPart::Tag),
        t::Pattern::List(..) | t::Pattern::Ending(..) => Some(BoundPart::List),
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
