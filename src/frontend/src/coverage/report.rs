//! Builds the errors about missing cases and about clauses that cannot run.
//!
//! [`super::search`] finds them. A [`Report`] chooses the code to mark and the
//! advice to give, and [`super::cases`] writes the missing cases.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::head::Head;
use super::pattern::{Pattern, match_everything};
use super::search::{Uncovered, cover_everything};
use super::types::{Types, is_open};
use super::within::SolePattern;
use crate::ast::Span;
use crate::check::{Ty, View};
use crate::diagnostic::{ModuleSite, PassError};
use crate::literal::Notation;
use crate::spelling::lone_parameter;
use crate::typed as t;
use crate::{ModuleId, Symbol};
use faun_diagnostics::coverage::{
    self, Branch, Condition, Earlier, Gap, Marked, Matched, Overlap, Whole,
};
use faun_syntax::ungrouped;

/// Builds the errors for one module.
pub(super) struct Report<'a> {
    pub(super) types: &'a Types<'a>,
    pub(super) visible_constructors: &'a HashMap<ModuleId, HashSet<Symbol>>,
    pub(super) module: ModuleId,
    pub(super) text: &'a str,
}

impl Report<'_> {
    pub(super) fn unreachable(&self, branch: Branch, at: Span, overlap: Overlap) -> PassError {
        coverage::unreachable(branch, self.at(at), overlap)
    }

    pub(super) fn earlier(&self, span: Span) -> Earlier {
        Earlier {
            span,
            meant: match span.text(self.text) {
                "true" | "(true)" => Some("True"),
                "false" | "(false)" => Some("False"),
                _ => None,
            },
        }
    }

    const fn at(&self, span: Span) -> ModuleSite {
        ModuleSite {
            module: self.module,
            span,
        }
    }

    pub(super) fn uncovered_sole(
        &self,
        written: &SolePattern<'_>,
        uncovered: &Uncovered,
    ) -> PassError {
        if let SolePattern::Lambda { expression, .. } = written
            && let Some(found) = ungrouped::find(self.text, |found| found.lambda == expression.span)
        {
            return found.message.at(self.module, found.at);
        }
        let patterns = written.patterns();
        let whole = match written.columns().as_slice() {
            [only] => self.whole(*only),
            _ => Whole::Cases,
        };
        let matched = match patterns {
            [pattern] => self.matched(pattern),
            _ => Matched::Arguments,
        };
        let span = written.span(self.text);
        let kind = match written {
            SolePattern::Binding(binding) => alone(binding, self.text),
            SolePattern::Lambda { patterns, body, .. } if patterns.len() == 1 => {
                let pattern = Span {
                    start: span.start + 1,
                    end: span.end - 1,
                };
                lone_parameter(pattern, body.span, self.text)
            }
            SolePattern::Lambda { .. } => coverage::Alone::Parameters,
        };
        let missing = self.missing_cases(uncovered, patterns.len());
        coverage::uncovered_alone(kind, self.at(span), &whole, &matched, &missing)
    }

    pub(super) fn uncovered_function(
        &self,
        function: &t::Function,
        clauses: &[t::Clause],
        uncovered: &Uncovered,
    ) -> PassError {
        let first = &clauses[0];
        let parameters = first.patterns.len();
        let columns = &first.signature.parameters;
        let spans = first.is_written().then_some(&first.pattern_spans);
        let (span, marked) = if let ([only], Some(spans)) = (clauses, spans) {
            let (span, matched) = self.narrowest(only, spans);
            (span, Marked::Patterns(matched))
        } else {
            let name = spans.and_then(|spans| name_span(first.span, spans, self.text));
            (name, Marked::Name)
        };
        let guarded = clauses.iter().find(|clause| clause.guard.is_some());
        let gap = Gap {
            whole: match columns.as_slice() {
                [only] => self.whole(*only),
                _ => Whole::Cases,
            },
            missing: self.missing_cases(uncovered, parameters),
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
                    && self.match_everything(&last.patterns, columns)
            }),
        };
        let name = self.types.symbols.spelling(function.name);
        coverage::uncovered_function(name, parameters, &marked, &gap)
            .at(self.module, span.unwrap_or(first.span))
    }

    pub(super) fn uncovered_match(
        &self,
        value: &t::Expr,
        arms: &[t::Arm],
        uncovered: &Uncovered,
    ) -> PassError {
        let gap = Gap {
            whole: self.whole(value.ty),
            missing: self.missing_cases(uncovered, 1),
            condition: (arms.iter())
                .any(|arm| arm.guard.is_some())
                .then_some(Condition::ArmGuard),
            is_open_row: is_one_open_row(&[value.ty]),
            needs_else: arms.last().is_some_and(|last| {
                last.guard.is_some()
                    && self.match_everything(std::slice::from_ref(&last.pattern), &[value.ty])
            }),
        };
        coverage::uncovered_is(&gap).at(self.module, value.span)
    }

    fn match_everything(&self, patterns: &[t::Pattern], columns: &[Ty]) -> bool {
        let head = Head::unguarded(patterns, self.types.prelude);
        cover_everything(&[head], columns, self.types)
    }

    fn whole(&self, ty: Ty) -> Whole {
        match ty.view() {
            View::Named(name, _) if name == self.types.prelude.list => Whole::Lists,
            View::Named(name, _)
                if name == self.types.prelude.nat || name == self.types.prelude.int =>
            {
                Whole::Numbers
            }
            View::Named(name, _) if name == self.types.prelude.str_ => Whole::Strings,
            View::Named(name, _) if self.types.data[&name].representation.sum().len() > 1 => {
                Whole::Constructors(self.types.symbols.spelling(name).to_owned())
            }
            View::Variants(..) => Whole::Tags,
            _ => Whole::Cases,
        }
    }

    /// Returns the patterns that keep a function's only clause from matching
    /// every value, with a description of what they match.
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
            .zip(&clause.signature.parameters)
            .zip(spans)
            .filter(|((pattern, ty), _)| {
                !self.match_everything(std::slice::from_ref(*pattern), &[**ty])
            })
            .map(|((pattern, _), span)| (pattern, span))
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
                let list = Pattern::read(pattern, self.types.prelude);
                match (&list, list.least_length()) {
                    (_, Some(least)) => Matched::ListsFrom(least),
                    (Pattern::List(elements), _) if elements.is_empty() => Matched::EmptyList,
                    (Pattern::List(elements), _) if match_everything(elements) => {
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
}

fn is_one_open_row(columns: &[Ty]) -> bool {
    matches!(columns, [only] if is_open(*only))
}

/// Whether the clause's guard comes from `==` in its head. Such a guard is
/// inside the span of the last parameter.
fn compares_in_head(clause: &t::Clause) -> bool {
    match (&clause.guard, clause.pattern_spans.last()) {
        (Some(guard), Some(last)) => guard.span.end <= last.end,
        _ => false,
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

fn spanning(spans: &[Span]) -> Option<Span> {
    let (first, last) = (spans.first()?, spans.last()?);
    Some(first.through(*last))
}

fn unwrapped(pattern: &t::Pattern) -> &t::Pattern {
    match pattern {
        t::Pattern::As(_, pattern) => unwrapped(pattern),
        pattern => pattern,
    }
}

fn alone(binding: &t::Binding, text: &str) -> coverage::Alone {
    let is_grouped = is_in_parentheses(binding.pattern_span.text(text));
    coverage::Alone::Binding {
        pattern: binding.pattern_span,
        value: binding.value.span,
        is_bare: matches!(binding.pattern, t::Pattern::Or(_)) && !is_grouped,
    }
}

/// Whether one pair of parentheses is around all of `code`.
fn is_in_parentheses(code: &str) -> bool {
    let mut depth = 0_usize;
    let closed = code.char_indices().find_map(|(at, letter)| {
        depth = match letter {
            '(' => depth + 1,
            ')' => depth.saturating_sub(1),
            _ => depth,
        };
        (depth == 0).then_some(at + 1)
    });
    code.starts_with('(') && closed == Some(code.len())
}
