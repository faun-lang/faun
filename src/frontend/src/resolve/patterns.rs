use super::labels::Label;
use super::{
    Alone, ClauseResolver, Compared, Comparison, NameError, NameKind, PassError,
    PatternAlternatives, PatternContext, Tested, UnusedBinding, WrittenBinding, capitalised, error,
    h, literal, named_whole, reject_repeated_field, s, similar,
};

impl ClauseResolver<'_> {
    /// A line's binding names the whole on a line of its own, so its pattern
    /// cannot also name it, `whole is P = value`.
    pub(super) fn binding_pattern(
        &mut self,
        pattern: s::PatternId,
    ) -> Result<h::Pattern, PassError> {
        let resolved = match named_whole(self.tree, pattern) {
            Some(span) => Err(error(self.module, span, NameError::BindingNamesWhole)),
            None => self.total_pattern(pattern),
        };
        self.or_wild(resolved)
    }

    /// `_` in place of a pattern in error, where uses are recorded.
    fn or_wild(&self, resolved: Result<h::Pattern, PassError>) -> Result<h::Pattern, PassError> {
        match resolved {
            Err(_) if self.scope.is_recorded() => Ok(h::Pattern::Wild),
            resolved => resolved,
        }
    }

    /// Bindings and lambda parameters must always match, so they cannot use
    /// alternatives. A lambda's parameter may name the whole value and
    /// destructure it, `|f is Finder(s)|`, as a clause's parameter may.
    pub(super) fn total_pattern(&mut self, pattern: s::PatternId) -> Result<h::Pattern, PassError> {
        let resolved = self.pattern(pattern)?;
        if resolved.has_alternatives() {
            return Err(error(
                self.module,
                self.tree[pattern].span(),
                NameError::BindingWithAlternatives {
                    within: self.within,
                },
            ));
        }
        // A binding's test is one of the values its pattern does not match,
        // which coverage lists.
        if !matches!(self.within, Alone::Binding { .. })
            && let Some(tested) = test_in(&resolved)
        {
            let within = self.within;
            return Err(error(
                self.module,
                self.tree[pattern].span(),
                NameError::TestInLambda { tested, within },
            ));
        }
        Ok(resolved)
    }

    pub(super) fn pattern(&mut self, pattern: s::PatternId) -> Result<h::Pattern, PassError> {
        let tree = self.tree;
        let resolved = self.pattern_written(&tree[pattern]);
        self.or_wild(resolved)
    }

    /// See [`Self::pattern`].
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each pattern, saying what it binds and matches"
    )]
    pub(super) fn pattern_written(
        &mut self,
        pattern: &s::Pattern,
    ) -> Result<h::Pattern, PassError> {
        let tree = self.tree;
        match pattern {
            s::Pattern::Wild(_) => Ok(h::Pattern::Wild),
            s::Pattern::Bind(name) => {
                if self.type_variables.contains(name.text(self.source)) {
                    return Err(error(
                        self.module,
                        name.0,
                        NameError::LocalNamesTypeVariable {
                            name: name.text(self.source).to_owned(),
                        },
                    ));
                }
                let spelling = self.symbols.intern(name.text(self.source));
                // A binding or test can shadow a name from the enclosing scope.
                if let Some(bound) = &self.shadowing
                    && !bound.contains(&spelling)
                    && self.locals.contains_key(&spelling)
                    && !self
                        .alternative
                        .as_ref()
                        .is_some_and(|first| first.contains_key(&spelling))
                {
                    if self.pattern_context == PatternContext::Match {
                        return Ok(self.rebind(*name, spelling));
                    }
                    return self.bind_again(*name, spelling);
                }
                // Reuse the bindings allocated for the first alternative.
                let alternate = self
                    .alternative
                    .as_ref()
                    .is_some_and(|first| first.contains_key(&spelling));
                let again_here = match &mut self.shadowing {
                    Some(bound) => !bound.insert(spelling) && !alternate,
                    None => self.locals.contains_key(&spelling),
                };
                let first = self.bound_at.insert(spelling, name.0).unwrap_or(name.0);
                if again_here && self.alternatives == PatternAlternatives::Outside {
                    return Err(error(
                        self.module,
                        name.0,
                        NameError::RepeatedName {
                            name: name.text(self.source).to_owned(),
                            first,
                            comparison: if self.compared.is_some() {
                                Comparison::Allowed
                            } else {
                                Comparison::Rejected
                            },
                        },
                    ));
                }
                if again_here {
                    return Err(error(
                        self.module,
                        name.0,
                        NameError::RepeatedInAlternative {
                            name: name.text(self.source).to_owned(),
                            first,
                        },
                    ));
                }
                let again = self
                    .alternative
                    .as_ref()
                    .and_then(|first| first.get(&spelling).copied());
                let local = again.unwrap_or_else(|| self.fresh_local());
                self.locals.insert(spelling, local);
                self.record_binding(WrittenBinding {
                    local,
                    span: name.0,
                    name: spelling,
                    kind: UnusedBinding::Part,
                });
                Ok(h::Pattern::Bind(local))
            }
            s::Pattern::Constructor {
                span,
                qualifier,
                name,
                fields,
            } => {
                let spelling = self.symbols.intern(name.text(self.source));
                let mut fields = tree[*fields]
                    .iter()
                    .map(|&field| self.pattern(field))
                    .collect::<Result<Vec<_>, _>>()?;
                if let Some(qualifier) = qualifier {
                    let constructor = self.qualified(*qualifier, *name)?;
                    return Ok(h::Pattern::Constructor(constructor, fields));
                }
                // A word no constructor owns is structural.
                Ok(match self.scope.use_constructors(spelling) {
                    Some(candidates) => {
                        h::Pattern::Constructor(self.owned(*name, spelling, candidates)?, fields)
                    }
                    None if capitalised(name.text(self.source)) => {
                        let label = self.scope.label(*name, spelling, self.symbols);
                        fields.extend(label.map(Label::pattern));
                        h::Pattern::Tag(spelling, fields)
                    }
                    None => {
                        return Err(error(
                            self.module,
                            *span,
                            NameError::Unknown {
                                kind: NameKind::Constructor,
                                name: name.text(self.source).to_owned(),
                                similar: similar(
                                    name.text(self.source),
                                    self.scope.names.constructors.keys(),
                                    self.symbols,
                                ),
                            },
                        ));
                    }
                })
            }
            s::Pattern::Number {
                numeral, negative, ..
            } => Ok(h::Pattern::Number {
                magnitude: literal::magnitude(*numeral, self.source)
                    .expect("literals were validated while parsing"),
                sign: (*negative).into(),
                notation: (numeral.kind == s::NumeralKind::Character).into(),
            }),
            s::Pattern::Range { start, end, .. } => {
                let bound = |bound: &Option<s::Bound>| {
                    bound.map(|bound| h::Bound {
                        magnitude: literal::magnitude(bound.numeral, self.source)
                            .expect("literals were validated while parsing"),
                        sign: bound.negative.into(),
                        notation: (bound.numeral.kind == s::NumeralKind::Character).into(),
                    })
                };
                Ok(h::Pattern::Range(bound(start), bound(end)))
            }
            s::Pattern::List { elements, rest, .. } => Ok(h::Pattern::List(
                tree[*elements]
                    .iter()
                    .map(|&element| self.pattern(element))
                    .collect::<Result<_, _>>()?,
                rest.map(|rest| self.pattern(rest).map(Box::new))
                    .transpose()?,
            )),
            s::Pattern::Ending { front, last, .. } => Ok(h::Pattern::Ending(
                Box::new(self.pattern(*front)?),
                tree[*last]
                    .iter()
                    .map(|&element| self.pattern(element))
                    .collect::<Result<_, _>>()?,
            )),
            s::Pattern::String { parts, .. } => Ok(h::Pattern::String(
                tree[*parts]
                    .iter()
                    .flat_map(|span| {
                        literal::decode_text(span.text(self.source))
                            .expect("literals were validated while parsing")
                            .into_owned()
                            .into_bytes()
                    })
                    .collect(),
            )),
            s::Pattern::Tuple { members, .. } => Ok(h::Pattern::Tuple(
                tree[*members]
                    .iter()
                    .map(|&member| self.pattern(member))
                    .collect::<Result<_, _>>()?,
            )),
            s::Pattern::Record { fields, open, .. } => {
                let mut resolved = tree[*fields]
                    .iter()
                    .map(|field| {
                        let pattern = self.pattern(field.pattern)?;
                        if let Some(binding) = self.bound.last_mut()
                            && binding.span == field.name.0
                        {
                            binding.kind = UnusedBinding::Field;
                        }
                        Ok((self.symbols.intern(field.name.text(self.source)), pattern))
                    })
                    .collect::<Result<Vec<_>, PassError>>()?;
                let names = tree[*fields].iter().map(|field| field.name);
                reject_repeated_field(self.module, names, self.source)?;
                for (field, at) in tree[*fields].iter().zip(0..) {
                    let label = self.scope.label(field.name, resolved[at].0, self.symbols);
                    resolved.extend(label.map(|label| (label.beside, label.pattern())));
                }
                resolved.sort_by_key(|(name, _)| *name);
                Ok(h::Pattern::Record(resolved, *open))
            }
            s::Pattern::Or { span, alternatives } => self.alternatives(*span, &tree[*alternatives]),
            s::Pattern::Equal { span, name } => {
                let written = span.text(self.source).to_owned();
                if self.alternatives == PatternAlternatives::Inside {
                    return Err(error(
                        self.module,
                        *span,
                        NameError::EqualityInAlternative { written },
                    ));
                }
                if self.compared.is_none() {
                    return Err(error(
                        self.module,
                        *span,
                        NameError::EqualityInBinding {
                            written,
                            within: self.within,
                        },
                    ));
                }
                let value = self.written(&s::Expr {
                    span: name.0,
                    kind: s::ExprKind::Name(*name),
                })?;
                let local = self.fresh_local();
                if let Some(compared) = self.compared.as_mut() {
                    compared.push(Compared {
                        value,
                        local,
                        span: *span,
                    });
                }
                Ok(h::Pattern::Bind(local))
            }
            s::Pattern::Paren { pattern, .. } => self.pattern(*pattern),
            s::Pattern::As { name, pattern, .. } => {
                let h::Pattern::Bind(local) = self.pattern_written(&s::Pattern::Bind(*name))?
                else {
                    unreachable!("a name binds a local")
                };
                Ok(h::Pattern::As(local, Box::new(self.pattern(*pattern)?)))
            }
        }
    }
}

/// The test a pattern makes that only a clause can, wherever in it one is.
fn test_in(pattern: &h::Pattern) -> Option<Tested> {
    match pattern {
        h::Pattern::Range(..) => Some(Tested::Range),
        h::Pattern::String(_) => Some(Tested::String),
        h::Pattern::Ending(..) => Some(Tested::ListEnd),
        _ => pattern.parts().find_map(test_in),
    }
}
