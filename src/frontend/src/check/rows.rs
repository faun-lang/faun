use super::unify::contains;
use super::{Checker, Coverage, CoverageRow, Mismatch, Symbol, Ty, View, h};
use crate::diagnostic::Message;

impl Checker<'_> {
    /// Returns an error if no value of `ty` can have the tag `label`.
    ///
    /// The row of a result is open only so that callers can combine it with
    /// their own tags. A test must not add its tag to that row. While a row is
    /// still being inferred, a definition or a method that isn't settled may
    /// add the tag, so there is no error yet.
    pub(super) fn impossible_tag(&self, label: Symbol, ty: Ty) -> Option<Mismatch> {
        let View::Variants(tags, Some(tail)) = self.env.infer.resolve(ty).view() else {
            return None;
        };
        let View::Var(rest) = tail.view() else {
            return None;
        };
        if tags.iter().any(|(found, _)| *found == label)
            || !self.env.infer.is_produced(rest)
            || self.is_undecided(rest)
        {
            return None;
        }
        let tags = tags
            .iter()
            .map(|(name, fields)| (*name, fields.to_vec()))
            .collect();
        Some(Mismatch::NotAmong {
            tags: vec![label],
            row: Ty::variants(tags, None),
        })
    }

    fn is_undecided(&self, rest: u32) -> bool {
        let mentions = |ty: Ty| contains(self.env.infer.resolve(ty), rest);
        self.env
            .open
            .iter()
            .any(|name| mentions(self.env.values[name].ty))
            || self.work.pending_methods.iter().any(|pending| {
                // A method called on the row only reads it, so it can't add a
                // tag.
                !pending.resolved
                    && !matches!(
                        self.env.infer.resolve(pending.receiver).view(),
                        View::Variants(..)
                    )
                    && (mentions(pending.receiver)
                        || mentions(pending.result)
                        || pending.arguments.iter().any(|argument| mentions(*argument)))
            })
            || self
                .work
                .pending_join_inputs
                .iter()
                .flatten()
                .any(|input| mentions(input.ty) || mentions(self.work.joins[input.join].result_ty))
    }

    /// Closes a row of tags if the patterns list all the tags that are
    /// accepted.
    ///
    /// If clauses for only `A` and `B` left the row open, callers could pass a
    /// `C`. A pattern with a guard may fail, so it can't cover the remaining
    /// tags. A row with a rigid tail belongs to the caller and stays open. The
    /// coverage check then looks for the catch-all that it needs.
    pub(super) fn close_rows(
        &mut self,
        ty: &Ty,
        rows: Vec<CoverageRow<h::Pattern>>,
    ) -> Result<(), Message> {
        let rows: Vec<_> = rows
            .into_iter()
            .flat_map(|CoverageRow { pattern, coverage }| {
                pattern
                    .choices()
                    .into_iter()
                    .map(move |choice| CoverageRow {
                        pattern: choice,
                        coverage,
                    })
            })
            .map(|CoverageRow { pattern, coverage }| CoverageRow {
                pattern: self.desugared(pattern),
                coverage,
            })
            .collect();
        if rows.is_empty()
            || rows.iter().any(|CoverageRow { pattern, coverage }| {
                *coverage == Coverage::Unconditional
                    && matches!(pattern, h::Pattern::Wild | h::Pattern::Bind(_))
            })
        {
            return Ok(());
        }
        match self.env.infer.resolve(ty).view() {
            View::Variants(tags, tail) => {
                let tagged = rows
                    .iter()
                    .any(|row| matches!(row.pattern, h::Pattern::Tag(..)));
                let closed = || {
                    let tags = tags
                        .iter()
                        .map(|(name, fields)| (*name, fields.to_vec()))
                        .collect();
                    Ty::variants(tags, None)
                };
                match tail.map(Ty::view) {
                    Some(View::Rigid(_)) => {}
                    // If nothing else closes this row, the caller could add
                    // tags to it.
                    Some(_) if tagged => {
                        let resolved = self.env.infer.resolve(ty);
                        self.env
                            .infer
                            .unify(resolved, closed())
                            .map_err(|reason| reason.message(&self.names))?;
                    }
                    _ => {}
                }
                for (label, fields) in tags {
                    let constructor_rows: Vec<_> = rows
                        .iter()
                        .filter_map(|CoverageRow { pattern, coverage }| match pattern {
                            h::Pattern::Tag(found, subs) if found == label => Some(CoverageRow {
                                pattern: subs.clone(),
                                coverage: *coverage,
                            }),
                            _ => None,
                        })
                        .collect();
                    self.close_fields(fields, &constructor_rows)?;
                }
            }
            View::Named(..) => {
                let mut constructors: Vec<Symbol> = Vec::new();
                for CoverageRow { pattern, .. } in &rows {
                    if let h::Pattern::Constructor(constructor, _) = pattern
                        && !constructors.contains(constructor)
                    {
                        constructors.push(*constructor);
                    }
                }
                for constructor in constructors {
                    let Some(scheme) = self.env.constructors.get(&constructor).cloned() else {
                        continue;
                    };
                    let instantiated = self.env.infer.instantiate(&scheme);
                    let (fields, result) = match instantiated.view() {
                        View::Function(fields, result) => (fields, result),
                        _ => (&[][..], instantiated),
                    };
                    self.env
                        .infer
                        .unify(ty, result)
                        .map_err(|reason| reason.message(&self.names))?;
                    let constructor_rows: Vec<_> = rows
                        .iter()
                        .filter_map(|CoverageRow { pattern, coverage }| match pattern {
                            h::Pattern::Constructor(found, subs) if *found == constructor => {
                                Some(CoverageRow {
                                    pattern: subs.clone(),
                                    coverage: *coverage,
                                })
                            }
                            _ => None,
                        })
                        .collect();
                    self.close_fields(fields, &constructor_rows)?;
                }
            }
            View::Record(fields, _) => {
                for (name, field) in fields {
                    // An omitted record field matches any value.
                    let column = rows
                        .iter()
                        .filter_map(|CoverageRow { pattern, coverage }| match pattern {
                            h::Pattern::Record(patterns, _) => Some(CoverageRow {
                                pattern: patterns
                                    .iter()
                                    .find(|(found, _)| found == name)
                                    .map_or(h::Pattern::Wild, |(_, pattern)| pattern.clone()),
                                coverage: *coverage,
                            }),
                            _ => None,
                        })
                        .collect();
                    self.close_rows(field, column)?;
                }
            }
            View::Tuple(members) => {
                for (at, member) in members.iter().enumerate() {
                    let column = rows
                        .iter()
                        .filter_map(|CoverageRow { pattern, coverage }| match pattern {
                            h::Pattern::Tuple(patterns) => {
                                patterns.get(at).map(|pattern| CoverageRow {
                                    pattern: pattern.clone(),
                                    coverage: *coverage,
                                })
                            }
                            _ => None,
                        })
                        .collect();
                    self.close_rows(member, column)?;
                }
            }
            View::Var(_) | View::Rigid(_) | View::Function(..) => {}
        }
        Ok(())
    }

    /// Apply [`Self::close_rows`] to each constructor or tag field.
    pub(super) fn close_fields(
        &mut self,
        fields: &[Ty],
        constructor_rows: &[CoverageRow<Vec<h::Pattern>>],
    ) -> Result<(), Message> {
        for (at, field) in fields.iter().enumerate() {
            let column = constructor_rows
                .iter()
                .filter_map(|row| {
                    row.pattern.get(at).map(|sub| CoverageRow {
                        pattern: sub.clone(),
                        coverage: row.coverage,
                    })
                })
                .collect();
            self.close_rows(field, column)?;
        }
        Ok(())
    }

    /// Rewrites a list pattern as the constructors it stands for, without the
    /// name that an `As` pattern gives the list.
    pub(super) fn desugared(&self, pattern: h::Pattern) -> h::Pattern {
        if let h::Pattern::As(_, pattern) = pattern {
            return self.desugared(*pattern);
        }
        let h::Pattern::List(elements, rest) = pattern else {
            return pattern;
        };
        let mut tail = rest.map_or_else(
            || h::Pattern::Constructor(self.prelude.list_nil, Vec::new()),
            |rest| *rest,
        );
        for element in elements.into_iter().rev() {
            tail = h::Pattern::Constructor(self.prelude.list_cons, vec![element, tail]);
        }
        tail
    }
}
