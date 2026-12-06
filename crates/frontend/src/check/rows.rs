use super::{Checker, Reading, Symbol, Ty, View, h, show};

impl Checker<'_> {
    /// Close every open tag row the patterns take apart without a catch-all.
    ///
    /// A tag pattern only says the scrutinee holds that tag, so an unsigned
    /// `f(A) -> 1` and `f(B) -> 2` infer a row holding at least `A` and
    /// `B`. Left open, a caller could hand `f` a `C` no clause matches. Where
    /// every row matching here names a tag, and none takes whatever else
    /// comes, the row is exactly the tags there are clauses for. A guarded
    /// catch-all takes nothing, since its guard may fail. A rigid tail is a
    /// caller's to fill, so it cannot be closed: that match needs a
    /// catch-all.
    pub(super) fn close_rows(
        &mut self,
        ty: &Ty,
        rows: Vec<(h::Pattern, bool)>,
    ) -> Result<(), String> {
        let rows: Vec<_> = rows
            .into_iter()
            .flat_map(|(pattern, guarded)| {
                pattern
                    .choices()
                    .into_iter()
                    .map(move |choice| (choice, guarded))
            })
            .map(|(pattern, guarded)| (self.desugared(pattern), guarded))
            .collect();
        if rows.is_empty()
            || rows.iter().any(|(pattern, guarded)| {
                !guarded && matches!(pattern, h::Pattern::Wild | h::Pattern::Bind(_))
            })
        {
            return Ok(());
        }
        match self.infer.resolve(ty).view() {
            View::Variants(tags, tail) => {
                let tagged = rows
                    .iter()
                    .any(|(pattern, _)| matches!(pattern, h::Pattern::Tag(..)));
                let closed = || {
                    let tags = tags
                        .iter()
                        .map(|(name, fields)| (*name, fields.to_vec()))
                        .collect();
                    Ty::variants(tags, None)
                };
                match tail.map(Ty::view) {
                    Some(View::Rigid(_)) if tagged => {
                        return Err(format!(
                            "`{}` may hold tags a caller adds, so matching it needs a catch-all",
                            show(self.infer.resolve(ty), self.symbols)
                        ));
                    }
                    Some(_) if tagged => {
                        let resolved = self.infer.resolve(ty);
                        self.infer
                            .unify(resolved, closed())
                            .map_err(|reason| reason.describe(self.symbols))?;
                    }
                    _ => {}
                }
                for (label, fields) in tags {
                    let constructor_rows: Vec<_> = rows
                        .iter()
                        .filter_map(|(pattern, guarded)| match pattern {
                            h::Pattern::Tag(found, subs) if found == label => {
                                Some((subs.clone(), *guarded))
                            }
                            _ => None,
                        })
                        .collect();
                    self.close_fields(fields, &constructor_rows)?;
                }
            }
            View::Named(..) => {
                let mut constructors: Vec<Symbol> = Vec::new();
                for (pattern, _) in &rows {
                    if let h::Pattern::Constructor(constructor, _) = pattern
                        && !constructors.contains(constructor)
                    {
                        constructors.push(*constructor);
                    }
                }
                for constructor in constructors {
                    let Some(scheme) = self.constructors.get(&constructor).cloned() else {
                        continue;
                    };
                    let instantiated = self.infer.instantiate(&scheme);
                    let (fields, result) = match instantiated.view() {
                        View::Function(fields, result) => (fields, result),
                        _ => (&[][..], instantiated),
                    };
                    self.infer
                        .unify(ty, result)
                        .map_err(|reason| reason.describe(self.symbols))?;
                    let constructor_rows: Vec<_> = rows
                        .iter()
                        .filter_map(|(pattern, guarded)| match pattern {
                            h::Pattern::Constructor(found, subs) if *found == constructor => {
                                Some((subs.clone(), *guarded))
                            }
                            _ => None,
                        })
                        .collect();
                    self.close_fields(fields, &constructor_rows)?;
                }
            }
            View::Record(fields, _) => {
                for (name, field) in fields {
                    // A record pattern not naming the field takes any.
                    let column = rows
                        .iter()
                        .filter_map(|(pattern, guarded)| match pattern {
                            h::Pattern::Record(patterns, _) => Some((
                                patterns
                                    .iter()
                                    .find(|(found, _)| found == name)
                                    .map_or(h::Pattern::Wild, |(_, pattern)| pattern.clone()),
                                *guarded,
                            )),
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
                        .filter_map(|(pattern, guarded)| match pattern {
                            h::Pattern::Tuple(patterns) => {
                                patterns.get(at).map(|pattern| (pattern.clone(), *guarded))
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

    /// [`Self::close_rows`] for each field of the rows one constructor or
    /// tag took apart.
    pub(super) fn close_fields(
        &mut self,
        fields: &[Ty],
        constructor_rows: &[(Vec<h::Pattern>, bool)],
    ) -> Result<(), String> {
        for (at, field) in fields.iter().enumerate() {
            let column = constructor_rows
                .iter()
                .filter_map(|(subs, guarded)| subs.get(at).map(|sub| (sub.clone(), *guarded)))
                .collect();
            self.close_rows(field, column)?;
        }
        Ok(())
    }

    /// A pattern as what it matches: a list as the constructors it stands
    /// for, and a claimed word as the reading it took.
    pub(super) fn desugared(&self, pattern: h::Pattern) -> h::Pattern {
        if let h::Pattern::As(_, pattern) = pattern {
            return self.desugared(*pattern);
        }
        if let h::Pattern::Dual(dual, fields) = pattern {
            return match self.checked.readings.get(&dual.site) {
                Some(Reading::Constructor(constructor)) => {
                    h::Pattern::Constructor(*constructor, fields)
                }
                Some(Reading::Tag(label)) => h::Pattern::Tag(*label, fields),
                None => h::Pattern::Dual(dual, fields),
            };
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
