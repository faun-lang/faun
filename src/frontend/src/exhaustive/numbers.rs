//! How a missing number is written, without the constructors that a module
//! has not imported.

use num_bigint::BigInt;

use super::{Coverage, Pattern};
use crate::{ModuleId, Symbol};

impl Coverage<'_> {
    /// Replaces the numbers that `module` has no pattern for by a wildcard,
    /// as only a catch-all matches them.
    pub(super) fn writable_rows(
        &self,
        module: ModuleId,
        rows: &[Vec<Pattern>],
    ) -> Vec<Vec<Pattern>> {
        let mut writable: Vec<Vec<Pattern>> = Vec::with_capacity(rows.len());
        for row in rows {
            let row = self.writable_all(module, row);
            if !writable.contains(&row) {
                writable.push(row);
            }
        }
        writable.sort_by_key(|row| row.iter().all(|pattern| *pattern == Pattern::Wild));
        writable
    }

    fn writable_all(&self, module: ModuleId, patterns: &[Pattern]) -> Vec<Pattern> {
        patterns
            .iter()
            .map(|pattern| self.writable(module, pattern))
            .collect()
    }

    fn writable(&self, module: ModuleId, pattern: &Pattern) -> Pattern {
        if self.number(pattern).is_some() {
            return pattern.clone();
        }
        match pattern {
            Pattern::Constructor(name, fields) => {
                let is_visible = self.visible_constructors[&module].contains(name);
                if self.is_number_constructor(*name) && !is_visible {
                    Pattern::Wild
                } else {
                    Pattern::Constructor(*name, self.writable_all(module, fields))
                }
            }
            Pattern::Tag(name, fields) => Pattern::Tag(*name, self.writable_all(module, fields)),
            Pattern::Tuple(members) => Pattern::Tuple(self.writable_all(module, members)),
            Pattern::Record(fields) => Pattern::Record(
                fields
                    .iter()
                    .map(|(name, field)| (*name, self.writable(module, field)))
                    .collect(),
            ),
            Pattern::List(elements) => Pattern::List(self.writable_all(module, elements)),
            Pattern::Open(first, last) => Pattern::Open(
                self.writable_all(module, first),
                self.writable_all(module, last),
            ),
            other => other.clone(),
        }
    }

    /// The numeral that matches what `pattern` does, if there is one.
    pub(super) fn number(&self, pattern: &Pattern) -> Option<BigInt> {
        let Pattern::Constructor(name, fields) = pattern else {
            return None;
        };
        if !self.is_number_constructor(*name) {
            return None;
        }
        match (self.symbols.spelling(*name), fields.as_slice()) {
            ("Zero", []) => Some(BigInt::ZERO),
            ("Succ", [field]) => Some(self.number(field)? + 1),
            ("Pos", [field]) => self.number(field),
            ("NegSucc", [field]) => Some(-self.number(field)? - 1),
            _ => None,
        }
    }

    fn is_number_constructor(&self, constructor: Symbol) -> bool {
        let owner = self.owners.get(&constructor);
        owner.is_some_and(|owner| [self.prelude.nat, self.prelude.int].contains(owner))
    }
}
