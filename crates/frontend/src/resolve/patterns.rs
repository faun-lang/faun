use super::{
    Advised, ClauseResolver, Compared, ConstructorSubstitution, PassError, PatternAlternatives,
    PatternContext, capitalised, error, h, literal, named_whole, repeated, s, standing_sum, twice,
};

impl ClauseResolver<'_> {
    /// A pattern that must match whatever it is handed, a binding's or a
    /// lambda's, which no `|` may choose within.
    pub(super) fn total_pattern(&mut self, pattern: s::PatternId) -> Result<h::Pattern, PassError> {
        if let Some(span) = named_whole(self.tree, pattern) {
            return Err(error(
                self.module,
                span,
                "this binding names the value and takes it apart at once",
            )
            .help("bind the name on its own line, then take that name apart on the next"));
        }
        let resolved = self.pattern(pattern)?;
        if resolved.has_alternatives() {
            return Err(error(
                self.module,
                self.tree[pattern].span(),
                "a binding cannot contain alternatives: use `|` in a clause parameter or a test",
            )
            .help("test the value: `value is (A(x) | B(x)) else return …`"));
        }
        Ok(resolved)
    }

    pub(super) fn pattern(&mut self, pattern: s::PatternId) -> Result<h::Pattern, PassError> {
        let tree = self.tree;
        self.pattern_written(&tree[pattern])
    }

    /// [`Self::pattern`], of the pattern itself.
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
                let spelling = self.symbols.intern(name.text(self.source));
                // A binding's pattern or a test's binds a name already in
                // scope again, where it matched; a clause's head binding
                // one twice is looked after below.
                if let Some(bound) = &self.shadowing
                    && !bound.contains(&spelling)
                    && self.locals.contains_key(&spelling)
                    && !self
                        .alternative
                        .as_ref()
                        .is_some_and(|first| first.contains_key(&spelling))
                {
                    if self.pattern_context == PatternContext::Match {
                        return self.rebind(*name, spelling);
                    }
                    return self.assign(*name, spelling);
                }
                // An alternative after the first binds the names the first did.
                let alternate = self
                    .alternative
                    .as_ref()
                    .is_some_and(|first| first.contains_key(&spelling));
                let again_here = match &mut self.shadowing {
                    Some(bound) => !bound.insert(spelling) && !alternate,
                    None => self.locals.contains_key(&spelling),
                };
                // In a clause's head or a test, a name bound again is a fresh
                // local asked equal to the first; what reads it reads the
                // first.
                if again_here
                    && (self.pattern_context == PatternContext::Match || self.shadowing.is_none())
                    && self.alternatives == PatternAlternatives::Outside
                    && self.compared.is_some()
                    && let Some(first) = self.locals.get(&spelling).copied()
                {
                    let first = self.sites.expr(name.0, h::ExprKind::Local(first));
                    let again = h::LocalId(self.next_local);
                    self.next_local = self
                        .next_local
                        .checked_add(1)
                        .expect("fewer than 2^32 locals");
                    if let Some(compared) = self.compared.as_mut() {
                        compared.push(Compared {
                            value: first,
                            local: again,
                            span: name.0,
                        });
                    }
                    return Ok(h::Pattern::Bind(again));
                }
                if again_here && self.alternatives == PatternAlternatives::Outside {
                    let shown = name.text(self.source);
                    return Err(error(
                        self.module,
                        name.0,
                        format!("`{shown}` is written twice in a pattern that cannot fail"),
                    )
                    .label("written again here")
                    .help("give each part a separate name: only clause parameters and tests can compare repeated names"));
                }
                if again_here {
                    let shown = name.text(self.source);
                    return Err(error(
                        self.module,
                        name.0,
                        format!("`{shown}` is written twice in an alternative of an `|`"),
                    )
                    .label("written again here")
                    .help("compare the parts in a guard instead of repeating a name within an alternative"));
                }
                let again = self
                    .alternative
                    .as_ref()
                    .and_then(|first| first.get(&spelling).copied());
                let local = again.unwrap_or_else(|| {
                    let local = h::LocalId(self.next_local);
                    self.next_local = self
                        .next_local
                        .checked_add(1)
                        .expect("fewer than 2^32 locals");
                    local
                });
                self.locals.insert(spelling, local);
                Ok(h::Pattern::Bind(local))
            }
            s::Pattern::Constructor {
                span,
                qualifier,
                name,
                fields,
            } => {
                let spelling = self.symbols.intern(name.text(self.source));
                let fields = tree[*fields]
                    .iter()
                    .map(|&field| self.pattern(field))
                    .collect::<Result<_, _>>()?;
                if let Some(qualifier) = qualifier {
                    let constructor = self.qualified(*qualifier, *name)?;
                    return Ok(h::Pattern::Constructor(constructor, fields));
                }
                if let Some(ConstructorSubstitution { sum, constructor }) = self.standing
                    && sum == spelling
                {
                    return Ok(h::Pattern::Constructor(constructor, fields));
                }
                // Anywhere else, a pattern must always match, and a sum's
                // name matches one constructor at a time.
                if !fields.is_empty() && standing_sum(self.scope, spelling).is_some() {
                    let shown = name.text(self.source);
                    return Err(error(
                        self.module,
                        *span,
                        format!(
                            "`{shown}(…)` can match every constructor of `{shown}` only in clause parameters"
                        ),
                    )
                    .help("take the value apart in a clause of its own"));
                }
                // A word no visible declaration claims is a structural tag;
                // one some declaration claims is its position's to decide.
                Ok(match self.scope.constructors.get(&spelling) {
                    Some(candidates) => h::Pattern::Dual(self.dual(spelling, candidates), fields),
                    None if capitalised(name.text(self.source)) => {
                        h::Pattern::Tag(spelling, fields)
                    }
                    None => {
                        return Err(error(
                            self.module,
                            *span,
                            format!("unknown constructor `{}`", name.text(self.source)),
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
                        Ok((
                            self.symbols.intern(field.name.text(self.source)),
                            self.pattern(field.pattern)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, PassError>>()?;
                if let Some(written) =
                    twice(tree[*fields].iter().map(|field| field.name), self.source)
                {
                    return Err(repeated(self.module, written.0, written.text(self.source)));
                }
                resolved.sort_by_key(|(name, _)| *name);
                Ok(h::Pattern::Record(resolved, *open))
            }
            s::Pattern::Or { span, alternatives } => self.alternatives(*span, &tree[*alternatives]),
            s::Pattern::Equal { span, name } => {
                let shown = span.text(self.source);
                if self.alternatives == PatternAlternatives::Inside {
                    return Err(error(
                        self.module,
                        *span,
                        format!("`{shown}` compares across alternatives, but another alternative may not bind it"),
                    )
                    .help("test each alternative on its own, joined by `|`: `r is Ok(==n) | r is Err(_)`"));
                }
                if self.compared.is_none() {
                    return Err(error(
                        self.module,
                        *span,
                        format!("`{shown}` compares only in a clause's head or a test"),
                    )
                    .help("a binding's pattern cannot fail: test the value with `value is pattern else return …`"));
                }
                // Within its own pattern, a name asks equality by being
                // written again.
                let spelling = self.symbols.intern(name.text(self.source));
                let own = self
                    .shadowing
                    .as_ref()
                    .is_none_or(|bound| bound.contains(&spelling));
                if own && self.locals.contains_key(&spelling) {
                    let written = name.text(self.source);
                    return Err(error(
                        self.module,
                        *span,
                        format!("`{shown}` compares with a name from outside its pattern, and this pattern binds `{written}`"),
                    )
                    .help(format!("write `{written}` again in place of `{shown}` to compare the two parts for equality")));
                }
                let value = self.written(&s::Expr {
                    span: name.0,
                    kind: s::ExprKind::Name(*name),
                })?;
                let local = h::LocalId(self.next_local);
                self.next_local = self
                    .next_local
                    .checked_add(1)
                    .expect("fewer than 2^32 locals");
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
