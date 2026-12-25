use super::{
    Arm, Body, Callable, Clause, Connective, Conversion, Expr, ExprKind, FunctionKey, HashMap,
    Instance, IntegerLiteral, LiteralExpr, LocateDefect, ModuleId, ModuleSite, Notation,
    NumeralType, ParameterRow, PassError, Pattern, PatternTests, Sign, Specializer, Split,
    StepError, Symbol, Type, TypeKind, TypeVariable, convert_pattern, defect, h, t,
};

struct ConstructorPattern<'a> {
    constructor: Symbol,
    fields: Vec<PatternField<'a>>,
}

struct PatternField<'a> {
    pattern: &'a t::Pattern,
    ty: Type,
}

impl Specializer<'_> {
    /// Expand pattern alternatives into separate clauses sharing the same guard
    /// and body.
    pub(super) fn clause(
        &mut self,
        module: ModuleId,
        clause: &t::Clause,
        substitution: &HashMap<TypeVariable, Type>,
        parameters: &[Type],
    ) -> Result<Vec<Clause>, PassError> {
        let guard = clause
            .guard
            .as_ref()
            .map(|expression| self.expr(module, expression, substitution))
            .transpose()?;
        // A body whose value has the clause's own result type needs no
        // widening to it.
        let body = if clause.body.result.ty == clause.signature.result {
            self.body(module, &clause.body, substitution)?
        } else {
            {
                let written = &clause.body;
                self.lines(
                    module,
                    &written.bindings,
                    &written.result,
                    substitution,
                    self.answer,
                )?
            }
        };
        let site = ModuleSite {
            module,
            span: clause.span,
        };
        let rows = self.rows(site, &clause.patterns, parameters, guard.as_ref())?;
        // The last row takes the body itself, and most clauses have one row.
        let bodies = std::iter::repeat_n(body, rows.len());
        let clauses =
            rows.into_iter()
                .zip(bodies)
                .map(|(ParameterRow { patterns, guard }, body)| Clause {
                    patterns,
                    parameters_span: clause.parameters_span(),
                    effects: clause.effects.clone(),
                    guard,
                    body,
                });
        Ok(clauses.collect())
    }

    /// Extract string literals and ranges into tests on fresh locals, run
    /// before the clause guard. A word numeral is the pattern of its value.
    pub(super) fn tested(
        &mut self,
        site: ModuleSite,
        pattern: &t::Pattern,
        ty: Type,
        PatternTests { next, tests }: PatternTests<'_>,
    ) -> Result<Pattern, PassError> {
        let ModuleSite { module, span } = site;
        // Use the type's `compare` to test each written endpoint.
        if let t::Pattern::Range(start, end) = pattern {
            let local = h::LocalId(*next);
            *next = next.checked_add(1).expect("fewer than 2^32 locals");
            let subject = Expr {
                module,
                span,
                ty,
                kind: ExprKind::Local(local),
            };
            if let Some(start) = start {
                let low = self.natural_numeral(
                    module,
                    span,
                    IntegerLiteral {
                        magnitude: start.magnitude.clone(),
                        sign: start.sign,
                        notation: start.notation,
                    },
                    ty,
                )?;
                tests.push(self.at_most(site, low, subject.clone(), ty)?);
            }
            if let Some(end) = end {
                let high = self.natural_numeral(
                    module,
                    span,
                    IntegerLiteral {
                        magnitude: end.magnitude.clone(),
                        sign: end.sign,
                        notation: end.notation,
                    },
                    ty,
                )?;
                tests.push(self.at_most(site, subject, high, ty)?);
            }
            return Ok(Pattern::Bind(local));
        }
        let literal = match pattern {
            t::Pattern::String(bytes) => Some((
                crate::blessed::string(bytes, self.prelude),
                self.prelude.str_equals,
            )),
            t::Pattern::Number {
                magnitude,
                sign,
                notation,
            } => {
                let word = match ty.kind() {
                    TypeKind::Named(name, _) => {
                        self.prelude.words.iter().find(|word| word.ty == *name)
                    }
                    _ => None,
                };
                match word {
                    Some(word) => {
                        let value = self.word_numeral(
                            site,
                            word,
                            IntegerLiteral {
                                magnitude: magnitude.clone(),
                                sign: *sign,
                                notation: *notation,
                            },
                            ty,
                        )?;
                        if let Some(shape) = shape_of(&value) {
                            return Ok(shape);
                        }
                        Some((value, word.equals))
                    }
                    None => None,
                }
            }
            _ => None,
        };
        if let Some((literal, equals)) = literal {
            let local = h::LocalId(*next);
            *next = next.checked_add(1).expect("fewer than 2^32 locals");
            let value = self.literal(module, span, &literal, ty)?;
            let subject = Expr {
                module,
                span,
                ty,
                kind: ExprKind::Local(local),
            };
            let bool_ty = Type::named(self.prelude.bool_, Vec::new());
            let key = self
                .method_key(equals, ty, std::slice::from_ref(&ty), bool_ty)
                .or_defect_at(site)?;
            self.work.add(key.clone());
            tests.push(Expr {
                module,
                span,
                ty: bool_ty,
                kind: ExprKind::DirectCall(key, vec![subject, value]),
            });
            return Ok(Pattern::Bind(local));
        }
        let fields = match (pattern, ty.kind()) {
            (t::Pattern::Constructor(constructor, fields), TypeKind::Named(..)) => {
                let types = self
                    .constructor_fields(*constructor, ty)
                    .or_defect_at(site)?;
                Some(ConstructorPattern {
                    constructor: *constructor,
                    fields: fields
                        .iter()
                        .zip(types)
                        .map(|(pattern, ty)| PatternField { pattern, ty })
                        .collect(),
                })
            }
            (
                t::Pattern::Tag(label, fields) | t::Pattern::Constructor(label, fields),
                TypeKind::Variants(tags),
            ) => {
                let types = tags
                    .iter()
                    .find(|(found, _)| found == label)
                    .map(|(_, types)| types.clone())
                    .unwrap_or_default();
                Some(ConstructorPattern {
                    constructor: *label,
                    fields: fields
                        .iter()
                        .zip(types)
                        .map(|(pattern, ty)| PatternField { pattern, ty })
                        .collect(),
                })
            }
            _ => None,
        };
        if let Some(ConstructorPattern {
            constructor,
            fields,
        }) = fields
        {
            let fields = fields
                .into_iter()
                .map(|PatternField { pattern, ty }| {
                    self.tested(site, pattern, ty, PatternTests { next, tests })
                })
                .collect::<Result<_, _>>()?;
            return Ok(Pattern::Constructor(constructor, fields));
        }
        Ok(match (pattern, ty.kind()) {
            (t::Pattern::List(elements, rest), TypeKind::Named(_, arguments))
                if arguments.len() == 1 =>
            {
                let element = arguments[0];
                Pattern::List(
                    elements
                        .iter()
                        .map(|item| self.tested(site, item, element, PatternTests { next, tests }))
                        .collect::<Result<_, _>>()?,
                    rest.as_deref()
                        .map(|rest| self.tested(site, rest, ty, PatternTests { next, tests }))
                        .transpose()?
                        .map(Box::new),
                )
            }
            (t::Pattern::Ending(front, last), TypeKind::Named(_, arguments))
                if arguments.len() == 1 =>
            {
                let element = arguments[0];
                let nat = Type::named(self.prelude.nat, Vec::new());
                let method = |name, arguments: &[Type], result| {
                    self.method_key(name, ty, arguments, result)
                        .or_defect_at(site)
                };
                let len = method(self.prelude.list_size, &[], nat)?;
                let take = method(self.prelude.list_keep, &[nat], ty)?;
                let drop = method(self.prelude.list_drop, &[nat], ty)?;
                for key in [&len, &take, &drop] {
                    self.work.add(key.clone());
                }
                Pattern::Split(Box::new(Split {
                    front: self.tested(site, front, ty, PatternTests { next, tests })?,
                    last: last
                        .iter()
                        .map(|item| self.tested(site, item, element, PatternTests { next, tests }))
                        .collect::<Result<_, _>>()?,
                    len,
                    take,
                    drop,
                }))
            }
            (t::Pattern::Record(fields, _), TypeKind::Record(types)) => Pattern::Record(
                fields
                    .iter()
                    .map(|(name, field)| {
                        let field_ty = types
                            .iter()
                            .find(|(found, _)| found == name)
                            .map(|(_, ty)| *ty)
                            .ok_or_else(|| {
                                defect("a record pattern names a field its type lacks").at(site)
                            })?;
                        Ok((
                            *name,
                            self.tested(site, field, field_ty, PatternTests { next, tests })?,
                        ))
                    })
                    .collect::<Result<_, PassError>>()?,
            ),
            (t::Pattern::Tuple(members), TypeKind::Tuple(types)) => Pattern::Product(
                members
                    .iter()
                    .zip(types)
                    .map(|(member, ty)| {
                        self.tested(site, member, *ty, PatternTests { next, tests })
                    })
                    .collect::<Result<_, _>>()?,
            ),
            (t::Pattern::As(local, pattern), _) => Pattern::As(
                *local,
                Box::new(self.tested(site, pattern, ty, PatternTests { next, tests })?),
            ),
            _ => convert_pattern(pattern),
        })
    }

    /// The value `from_nat` makes of a word numeral at compile time.
    fn word_numeral(
        &self,
        site: ModuleSite,
        word: &crate::blessed::Word,
        numeral: IntegerLiteral,
        ty: Type,
    ) -> Result<LiteralExpr, PassError> {
        let ModuleSite { module, span } = site;
        let kind = NumeralType::Word(word);
        if numeral.notation == Notation::Character {
            crate::blessed::character(&numeral.magnitude, kind, self.prelude)
                .map_err(|failure| failure.at(module, span))?;
        }
        let LiteralExpr::Narrowed {
            from_nat,
            written,
            notation,
        } = crate::blessed::numeral(numeral, kind, self.prelude)
            .map_err(|failure| failure.at(module, span))?
        else {
            return Err(defect("a word numeral is not narrowed").at(site));
        };
        self.narrowed(
            module,
            span,
            Conversion {
                from_nat,
                written: &written,
                notation,
            },
            ty,
        )
    }

    pub(super) fn joined(
        &self,
        module: ModuleId,
        span: crate::ast::Span,
        tests: Vec<Expr>,
        guard: Option<Expr>,
    ) -> Option<Expr> {
        let bool_ty = Type::named(self.prelude.bool_, Vec::new());
        let mut conditions = tests.into_iter().chain(guard);
        let mut joined = conditions.next()?;
        for condition in conditions {
            let both = ExprKind::Connective(Connective::And, Box::new(joined), Box::new(condition));
            joined = Expr {
                module,
                span,
                ty: bool_ty,
                kind: both,
            };
        }
        Some(joined)
    }

    pub(super) fn body(
        &mut self,
        module: ModuleId,
        body: &t::Body,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Body, PassError> {
        self.lines(module, &body.bindings, &body.result, substitution, None)
    }

    /// Collecting results grows a list as it goes and leaves room in it, which
    /// for a program's expressions adds up, so [`Self::fields`] and this one
    /// allocate what they need.
    fn exprs(
        &mut self,
        module: ModuleId,
        list: &[t::Expr],
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Vec<Expr>, PassError> {
        let mut exprs = Vec::with_capacity(list.len());
        for each in list {
            exprs.push(self.expr(module, each, substitution)?);
        }
        Ok(exprs)
    }

    fn fields(
        &mut self,
        module: ModuleId,
        list: &[(Symbol, t::Expr)],
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Vec<(Symbol, Expr)>, PassError> {
        let mut fields = Vec::with_capacity(list.len());
        for (name, value) in list {
            fields.push((*name, self.expr(module, value, substitution)?));
        }
        Ok(fields)
    }

    pub(super) fn expr(
        &mut self,
        module: ModuleId,
        expression: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Expr, PassError> {
        self.specialized(module, expression, substitution)
            .or_defect_at(ModuleSite {
                module,
                span: expression.span,
            })
    }

    fn specialized(
        &mut self,
        module: ModuleId,
        expression: &t::Expr,
        substitution: &HashMap<TypeVariable, Type>,
    ) -> Result<Expr, StepError> {
        let ty = self.site_type(&expression.ty, substitution)?;
        let span = expression.span;
        let kind = match &expression.kind {
            t::ExprKind::Block(body) => {
                ExprKind::Block(Box::new(self.body(module, body, substitution)?))
            }
            t::ExprKind::Local(local) => ExprKind::Local(*local),
            t::ExprKind::Function(name) => {
                let key = FunctionKey {
                    name: *name,
                    signature: ty.into_signature()?,
                    instance: Instance::Written,
                };
                self.request_from(key.clone(), ModuleSite { module, span })?;
                ExprKind::Function(key, Callable)
            }
            t::ExprKind::Constructor(name) => {
                if matches!(ty.kind(), TypeKind::Function(_)) {
                    ExprKind::ConstructorFunction(*name, Callable)
                } else {
                    ExprKind::Construct(*name, Vec::new())
                }
            }
            t::ExprKind::Construct(name, fields) => {
                ExprKind::Construct(*name, self.exprs(module, fields, substitution)?)
            }
            t::ExprKind::List(elements, rest) => ExprKind::List(
                self.exprs(module, elements, substitution)?,
                rest.as_deref()
                    .map(|rest| self.expr(module, rest, substitution).map(Box::new))
                    .transpose()?,
            ),
            t::ExprKind::Literal(literal) => return Ok(self.literal(module, span, literal, ty)?),
            t::ExprKind::Numeral(numeral) => return Ok(self.numeral(module, span, numeral, ty)?),
            t::ExprKind::Record(fields) => {
                ExprKind::Record(self.fields(module, fields, substitution)?)
            }
            t::ExprKind::Update(base, fields) => ExprKind::Update(
                Box::new(self.expr(module, base, substitution)?),
                self.fields(module, fields, substitution)?,
            ),
            t::ExprKind::Tuple(members) => {
                ExprKind::Tuple(self.exprs(module, members, substitution)?)
            }
            t::ExprKind::Lambda(patterns, body) => {
                self.lambda(module, expression.site, patterns, body, substitution, ty)?
            }
            t::ExprKind::Call(head, arguments) => {
                let arguments = self.exprs(module, arguments, substitution)?;
                if let t::ExprKind::Function(name) = head.kind {
                    self.direct_call(module, head.span, name, arguments, ty)?
                } else {
                    let head = self.expr(module, head, substitution)?;
                    match head.kind {
                        ExprKind::ConstructorFunction(name, _) => {
                            ExprKind::Construct(name, arguments)
                        }
                        // Allow an empty call on a nullary constructor.
                        ExprKind::Construct(name, fields) if fields.is_empty() => {
                            ExprKind::Construct(name, arguments)
                        }
                        _ => ExprKind::Invoke(Box::new(head), arguments, Callable),
                    }
                }
            }
            // Bare access through a bound can resolve to a record field.
            t::ExprKind::Method(
                t::Target::Bound {
                    owner,
                    member,
                    bare: true,
                },
                arguments,
            ) if self
                .field_type(self.site_type(owner, substitution)?, *member)?
                .is_some() =>
            {
                let [receiver] = arguments.as_slice() else {
                    return Err(
                        defect("a field access has another number of arguments than one").into(),
                    );
                };
                let receiver = self.expr(module, receiver, substitution)?;
                ExprKind::Project(Box::new(receiver), *member)
            }
            t::ExprKind::Method(target, arguments) => {
                self.exact(expression.site, ty)?;
                let name = self.target_name(target, substitution)?;
                let arguments = self.exprs(module, arguments, substitution)?;
                self.method_call(module, span, ty, name, arguments)?
            }
            // Only `Bool` gets short circuiting. Other specializations use an
            // ordinary call.
            t::ExprKind::Connective(target, left, right) => {
                let name = self.target_name(target, substitution)?;
                let left = self.expr(module, left, substitution)?;
                let right = self.expr(module, right, substitution)?;
                let connective = if name == self.prelude.bool_and {
                    Some(Connective::And)
                } else if name == self.prelude.bool_or {
                    Some(Connective::Or)
                } else {
                    None
                };
                match connective {
                    Some(connective) => {
                        ExprKind::Connective(connective, Box::new(left), Box::new(right))
                    }
                    None => self.method_call(module, span, ty, name, vec![left, right])?,
                }
            }
            // A `Str` interpolation uses the text directly. Any other's text is
            // made for the string.
            t::ExprKind::Interpolated {
                target,
                value,
                string,
            } => {
                let value = self.expr(module, value, substitution)?;
                if value.ty == Type::named(self.prelude.str_, Vec::new()) {
                    return Ok(value);
                }
                let name = self.target_name(target, substitution)?;
                return Ok(Expr {
                    module,
                    span: *string,
                    ty,
                    kind: self.method_call(module, span, ty, name, vec![value])?,
                });
            }
            t::ExprKind::Project(receiver, field) => {
                ExprKind::Project(Box::new(self.expr(module, receiver, substitution)?), *field)
            }
            t::ExprKind::Is(value, pattern) => {
                let value = self.expr(module, value, substitution)?;
                let site = ModuleSite { module, span };
                let rows = self.guarded_rows(site, pattern, value.ty, None)?;
                ExprKind::Is(Box::new(value), rows)
            }
            t::ExprKind::Match(value, arms) => {
                self.matched(module, span, value, arms, substitution, None)?
            }
            t::ExprKind::If(condition, yes, no) => ExprKind::If(
                Box::new(self.expr(module, condition, substitution)?),
                Box::new(self.expr(module, yes, substitution)?),
                Box::new(self.expr(module, no, substitution)?),
            ),
            t::ExprKind::Try(value) => {
                ExprKind::Try(Box::new(self.tried(module, value, substitution)?))
            }
            t::ExprKind::Return(value) => {
                ExprKind::Return(Box::new(self.returned(module, value, substitution)?))
            }
        };
        Ok(Expr {
            module,
            span,
            ty,
            kind,
        })
    }

    /// A match, each arm's value widened to `target` when there is one.
    pub(super) fn matched(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        value: &t::Expr,
        arms: &[t::Arm],
        substitution: &HashMap<TypeVariable, Type>,
        target: Option<Type>,
    ) -> Result<ExprKind, StepError> {
        let value = self.expr(module, value, substitution)?;
        let mut specialized = Vec::with_capacity(arms.len());
        for arm in arms {
            let guard = arm
                .guard
                .as_ref()
                .map(|guard| self.expr(module, guard, substitution))
                .transpose()?;
            let site = ModuleSite { module, span };
            let rows = self.guarded_rows(site, &arm.pattern, value.ty, guard.as_ref())?;
            let body = match target {
                Some(target) => self.widened(module, &arm.body, substitution, target)?,
                None => self.expr(module, &arm.body, substitution)?,
            };
            specialized.push(Arm { rows, body });
        }
        Ok(ExprKind::Match(Box::new(value), specialized))
    }
}

/// A word numeral as the pattern of its value, so the match compiler tests
/// it in its column's turn, as a `Nat` numeral. Each word's `equals` is
/// derived from its `compare`, and that from the natural it wraps.
fn shape_of(value: &LiteralExpr) -> Option<Pattern> {
    match value {
        LiteralExpr::Natural(magnitude) => Some(Pattern::Number {
            magnitude: magnitude.clone(),
            sign: Sign::Nonnegative,
        }),
        LiteralExpr::Construct(constructor, fields) => Some(Pattern::Constructor(
            *constructor,
            fields.iter().map(shape_of).collect::<Option<_>>()?,
        )),
        _ => None,
    }
}
