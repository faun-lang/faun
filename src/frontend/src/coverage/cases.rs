//! Writes the missing cases of an error as patterns.
//!
//! The search describes a missing number with constructors, for example
//! `Succ(Succ(Succ(Zero)))`. The error shows `3`. If the module has not imported
//! `Succ`, it cannot match `Succ(_)`, so the error shows `_` instead.

use num_bigint::BigInt;

use super::pattern::{Pattern, match_everything};
use super::report::Report;
use super::search::Uncovered;
use faun_diagnostics::coverage::{Case, Missing};

/// An error writes this many cases and counts the rest.
const SHOWN: usize = 3;

impl Report<'_> {
    pub(super) fn missing_cases(&self, uncovered: &Uncovered, parameters: usize) -> Missing {
        let missing = &self.writable_rows(&uncovered.cases)[..];
        if let [only] = missing
            && match_everything(only)
        {
            return Missing::Rest;
        }
        let case = |row: &Vec<Pattern>| {
            if match_everything(row) {
                return Case::Others;
            }
            let pattern = self.render_all(row);
            match row.as_slice() {
                [only] => match only.least_length() {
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
        // A fourth case is written too, instead of "and 1 more".
        let shown = if missing.len() == SHOWN + 1 {
            missing.len()
        } else {
            SHOWN.min(missing.len())
        };
        Missing::Several {
            shown: missing[..shown].iter().map(case).collect(),
            more: uncovered.is_all.then(|| missing.len() - shown),
        }
    }

    fn render_all(&self, patterns: &[Pattern]) -> String {
        patterns
            .iter()
            .map(|pattern| self.render(pattern))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn render(&self, pattern: &Pattern) -> String {
        match pattern {
            Pattern::Wild | Pattern::Numbers(_) | Pattern::Text(_) => "_".to_owned(),
            _ if let Some(number) = self.number(pattern) => number.to_string(),
            Pattern::Variant(name, fields) if fields.is_empty() => {
                self.types.symbols.spelling(*name).to_owned()
            }
            Pattern::Variant(name, fields) => format!(
                "{}({})",
                self.types.symbols.spelling(*name),
                self.render_all(fields)
            ),
            Pattern::Tuple(members) => format!("({})", self.render_all(members)),
            Pattern::List(elements) => format!("[{}]", self.render_all(elements)),
            Pattern::Open(first, last) => {
                let elements = |patterns: &[Pattern]| -> Vec<String> {
                    patterns
                        .iter()
                        .map(|pattern| self.render(pattern))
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
                        self.types.symbols.spelling(*name),
                        self.render(field)
                    ))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }

    /// Replaces each number that the module has no pattern for by a wildcard.
    /// Rows that become equal are merged, and a catch-all is moved to the end.
    fn writable_rows(&self, rows: &[Vec<Pattern>]) -> Vec<Vec<Pattern>> {
        let mut writable: Vec<Vec<Pattern>> = Vec::with_capacity(rows.len());
        for row in rows {
            let row = self.writable_all(row);
            if !writable.contains(&row) {
                writable.push(row);
            }
        }
        writable.sort_by_key(|row| match_everything(row));
        writable
    }

    fn writable_all(&self, patterns: &[Pattern]) -> Vec<Pattern> {
        patterns
            .iter()
            .map(|pattern| self.writable(pattern))
            .collect()
    }

    fn writable(&self, pattern: &Pattern) -> Pattern {
        if self.number(pattern).is_some() {
            return pattern.clone();
        }
        match pattern {
            Pattern::Variant(name, _)
                if self.types.spelling(*name).is_some()
                    && !self.visible_constructors[&self.module].contains(name) =>
            {
                Pattern::Wild
            }
            Pattern::Variant(name, fields) => Pattern::Variant(*name, self.writable_all(fields)),
            Pattern::Tuple(members) => Pattern::tuple(self.writable_all(members)),
            Pattern::Record(fields) => Pattern::record(
                fields
                    .iter()
                    .map(|(name, field)| (*name, self.writable(field)))
                    .collect(),
            ),
            Pattern::List(elements) => Pattern::List(self.writable_all(elements)),
            Pattern::Open(first, last) => {
                Pattern::Open(self.writable_all(first), self.writable_all(last))
            }
            other => other.clone(),
        }
    }

    /// Returns the number that `pattern` matches, if it matches only one.
    fn number(&self, pattern: &Pattern) -> Option<BigInt> {
        let Pattern::Variant(name, fields) = pattern else {
            return None;
        };
        let field = fields.first().and_then(|field| self.number(field));
        self.types.spelling(*name)?.number(field)
    }
}
