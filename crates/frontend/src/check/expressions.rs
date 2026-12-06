use super::{
    Advised, Checker, Coverage, CoverageRow, ExpressionSite, FunctionInputs, JoinConstraint,
    JoinKind, MethodCall, MethodName, ModuleId, Notation, PassError, PendingBare, PendingClosing,
    PendingNumeral, Reach, Scheme, Sign, Ty, TypedSite, View, WrittenCall, binary_member, blessed,
    collect_pattern_locals, failure, h, names_a_function, test_in, unary_member,
};

impl Checker<'_> {
    pub(super) fn expr(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let children = self.expression_types.len();
        let ty = self.infer_expr(module, expression, locals)?;
        self.record_function_inputs(module, expression, &ty, children);
        self.expression_types.push(TypedSite {
            site: expression.site,
            ty,
        });
        Ok(ty)
    }

    /// Note `expression` as a [`FunctionInputs`] where it is handed a name or a
    /// lambda, whose types are among those its children noted since
    /// `children`.
    pub(super) fn record_function_inputs(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        ty: &Ty,
        child_count: usize,
    ) {
        let children: Vec<&h::Expr> = match &expression.kind {
            h::ExprKind::List(elements, rest) => elements.iter().chain(rest.as_deref()).collect(),
            h::ExprKind::Record(fields) | h::ExprKind::Update(_, fields) => {
                fields.iter().map(|(_, value)| value).collect()
            }
            h::ExprKind::Tuple(members) => members.iter().collect(),
            h::ExprKind::Call(_, arguments) => arguments.iter().collect(),
            h::ExprKind::Method(receiver, _, _, arguments) => std::iter::once(receiver.as_ref())
                .chain(arguments)
                .collect(),
            _ => return,
        };
        let noted = &self.expression_types[child_count..];
        let mut function_types = Vec::new();
        for child in children {
            if !names_a_function(&child.kind) {
                continue;
            }
            let found = noted.iter().rev().find(|typed| typed.site == child.site);
            if let Some(typed) = found {
                function_types.push(typed.ty);
            }
        }
        if function_types.is_empty() {
            return;
        }
        self.function_inputs.push(FunctionInputs {
            module,
            span: expression.span,
            ty: *ty,
            types: function_types,
        });
    }

    pub(super) fn infer_expr(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        match &expression.kind {
            h::ExprKind::Block(body) => {
                self.bindings(module, &body.bindings, locals)?;
                self.expr(module, &body.result, locals)
            }
            h::ExprKind::Local(local) => {
                let Some(scheme) = locals[local.index()].as_ref() else {
                    return Err(failure(
                        module,
                        expression.span,
                        "local has no inferred type",
                    ));
                };
                Ok(self.infer.instantiate(scheme))
            }
            h::ExprKind::Global(global) => {
                let Some(scheme) = self.values.get(global).cloned() else {
                    return Err(failure(
                        module,
                        expression.span,
                        "global has no declared type",
                    ));
                };
                // A use owes the bounds the definition has.
                let super::unify::Instantiation { ty, replacements } =
                    self.infer.instantiated(&scheme);
                self.oblige(module, expression.span, *global, &replacements)?;
                Ok(ty)
            }
            h::ExprKind::Associated(..) => self.associated_call(
                module,
                ExpressionSite {
                    site: expression.site,
                    span: expression.span,
                },
                expression,
                None,
                locals,
            ),
            h::ExprKind::Call(head, arguments)
                if matches!(head.kind, h::ExprKind::Associated(..)) =>
            {
                self.associated_call(
                    module,
                    ExpressionSite {
                        site: expression.site,
                        span: expression.span,
                    },
                    head,
                    Some(arguments),
                    locals,
                )
            }
            h::ExprKind::Constructor(constructor) => {
                let Some(scheme) = self.constructors.get(constructor).cloned() else {
                    return Err(failure(
                        module,
                        expression.span,
                        "constructor has no declared type",
                    ));
                };
                Ok(self.infer.instantiate(&scheme))
            }
            h::ExprKind::Try(value) => self.try_(module, expression.span, value, locals),
            // What a `return` answers is its clause's or lambda's answer,
            // met as the body's last value meets it, so a closed row it
            // answers is rebuilt in the signature's row; the `return`
            // itself is worth whatever its place asks.
            h::ExprKind::Return(value) => {
                let branch_ty = self.expr(module, value, locals)?;
                let Some(Some(join)) = self.return_joins.last().copied() else {
                    return Err(failure(
                        module,
                        expression.span,
                        "a guard cannot return from its enclosing clause or lambda",
                    ));
                };
                self.add_join_input(
                    join,
                    module,
                    value,
                    &branch_ty,
                    JoinConstraint::Subsumed(value.site),
                )?;
                Ok(self.infer.fresh())
            }
            // A test answers a `Bool`; its pattern types what it binds,
            // each at one type, as a binding's names are.
            h::ExprKind::Is(value, pattern) => {
                if let h::ExprKind::Unary(crate::ast::UnaryOp::Not, _) = value.kind {
                    self.prefix_helps.insert(
                        value.site,
                        "`!` takes only the operand it touches, which `is` then tests: to negate the test, `!(x is P)`",
                    );
                }
                let tested = self.expr(module, value, locals)?;
                self.tested_pattern(module, pattern, &tested, locals, value.span)?;
                Ok(self.bool_type())
            }
            // Every arm's pattern is the value's, its guard a `Bool`, and its
            // body answers the one type the `is` does, unless it never answers.
            h::ExprKind::Match(value, arms) => {
                let tested = self.expr(module, value, locals)?;
                let join_ty = self.infer.fresh();
                let join = self.join(module, expression.span, JoinKind::Arms(value.span), join_ty);
                for arm in arms {
                    self.tested_pattern(module, &arm.pattern, &tested, locals, value.span)?;
                    if let Some(guard) = &arm.guard {
                        let condition_ty = self.expr(module, guard, locals)?;
                        let bool_ = self.bool_type();
                        self.unify_at(module, guard.span, &condition_ty, &bool_)?;
                    }
                    let branch_ty = self.expr(module, &arm.body, locals)?;
                    self.add_join_input(
                        join,
                        module,
                        &arm.body,
                        &branch_ty,
                        JoinConstraint::Unified,
                    )?;
                }
                self.close_join(join)?;
                // Arms close the row they take apart as clauses do; a test
                // alone does not, since what it does not match goes on.
                let rows = arms
                    .iter()
                    .map(|arm| CoverageRow::for_guard(arm.pattern.clone(), arm.guard.as_ref()))
                    .collect();
                self.pending_closings.push(PendingClosing {
                    module,
                    span: value.span,
                    ty: tested,
                    rows,
                });
                Ok(join_ty)
            }
            // Its branches answer one type, the one the `if` answers, unless
            // one never answers.
            h::ExprKind::If(condition, yes, no) => {
                let condition_ty = self.expr(module, condition, locals)?;
                let bool_ = self.bool_type();
                self.unify_at(module, condition.span, &condition_ty, &bool_)?;
                let join_ty = self.infer.fresh();
                let join = self.join(module, expression.span, JoinKind::Branches, join_ty);
                for branch in [yes, no] {
                    let branch_ty = self.expr(module, branch, locals)?;
                    self.add_join_input(join, module, branch, &branch_ty, JoinConstraint::Unified)?;
                }
                self.close_join(join)?;
                Ok(join_ty)
            }
            // A tag alone is a value of a row holding it with no fields, or
            // where a function is wanted, the function building it from its
            // fields: `map_err(Wrap)`.
            h::ExprKind::Tag(label) => {
                let ty = self.infer.fresh();
                self.pending_bare.push(PendingBare {
                    module,
                    span: expression.span,
                    label: *label,
                    ty,
                    resolved: false,
                });
                Ok(ty)
            }
            // A claimed word alone: a constructor as a function or a value,
            // or a tag with no fields, as its position decides.
            h::ExprKind::Dual(dual) => {
                Ok(self.defer_tag(module, expression.span, dual, None, Vec::new()))
            }
            h::ExprKind::Number(_) | h::ExprKind::Character(_) => {
                let (magnitude, notation) = match &expression.kind {
                    h::ExprKind::Number(magnitude) => (magnitude.clone(), Notation::Numeric),
                    h::ExprKind::Character(scalar) => {
                        (u32::from(*scalar).into(), Notation::Character)
                    }
                    _ => unreachable!("guarded"),
                };
                let ty = self.infer.fresh();
                self.pending_numerals.push(PendingNumeral {
                    site: Some(expression.site),
                    module,
                    span: expression.span,
                    magnitude,
                    sign: Sign::Nonnegative,
                    scale: None,
                    notation,
                    ty,
                    resolved: false,
                });
                Ok(ty)
            }
            h::ExprKind::Decimal(digits, scale) => {
                let ty = self.infer.fresh();
                self.pending_numerals.push(PendingNumeral {
                    site: Some(expression.site),
                    module,
                    span: expression.span,
                    magnitude: digits.clone(),
                    sign: Sign::Nonnegative,
                    scale: Some(*scale),
                    notation: Notation::Numeric,
                    ty,
                    resolved: false,
                });
                Ok(ty)
            }
            // Each splice is its value's `to_str`, and the pieces are joined.
            h::ExprKind::String(parts) => {
                for part in parts {
                    if let h::StringPart::Splice(splice) = part {
                        let value = self.expr(module, splice, locals)?;
                        let str_ = Ty::named(self.prelude.str_, Vec::new());
                        self.unify_at(module, splice.span, &value, &str_)?;
                    }
                }
                if parts
                    .iter()
                    .all(|part| matches!(part, h::StringPart::Text(_)))
                {
                    let bytes = parts
                        .iter()
                        .flat_map(|part| match part {
                            h::StringPart::Text(text) => text.as_slice(),
                            h::StringPart::Splice(_) => unreachable!(),
                        })
                        .copied()
                        .collect::<Vec<_>>();
                    self.checked
                        .literals
                        .insert(expression.site, blessed::string(&bytes, self.prelude));
                }
                Ok(Ty::named(self.prelude.str_, Vec::new()))
            }
            h::ExprKind::List(elements, rest) => {
                let element = self.infer.fresh();
                for expression in elements {
                    let actual = self.expr(module, expression, locals)?;
                    self.unify_at(module, expression.span, &actual, &element)?;
                }
                let list = self.list_type(element);
                if let Some(rest) = rest {
                    let actual = self.expr(module, rest, locals)?;
                    self.unify_at(module, rest.span, &actual, &list)?;
                }
                Ok(list)
            }
            h::ExprKind::Record(fields) => {
                let mut inferred = Vec::with_capacity(fields.len());
                for (name, value) in fields {
                    inferred.push((*name, self.expr(module, value, locals)?));
                }
                inferred.sort_by_key(|(name, _)| *name);
                Ok(Ty::record(inferred, None))
            }
            h::ExprKind::Tuple(members) => {
                let mut inferred = Vec::with_capacity(members.len());
                for member in members {
                    inferred.push(self.expr(module, member, locals)?);
                }
                Ok(Ty::tuple(inferred))
            }
            // An update replaces values; it adds no field and retypes none, so
            // the record must have each field named, at the value's type.
            h::ExprKind::Update(base, fields) => {
                let updated = self.expr(module, base, locals)?;
                let mut named = Vec::with_capacity(fields.len());
                for (name, value) in fields {
                    named.push((*name, self.expr(module, value, locals)?));
                }
                named.sort_by_key(|(name, _)| *name);
                let shape = Ty::record(named, Some(self.infer.fresh()));
                self.unify_at(module, expression.span, &updated, &shape)?;
                Ok(updated)
            }
            h::ExprKind::Lambda(patterns, body) => {
                // A lambda has one clause and no guard to make a test with.
                if let Some(test) = patterns.iter().find_map(test_in) {
                    let message = format!("a lambda's parameter cannot test a {test}");
                    return Err(failure(module, expression.span, message)
                        .note(format!(
                            "a {test} pattern is a test, which only a clause makes"
                        ))
                        .help("test it in a clause of a named definition"));
                }
                let parameters: Vec<_> = patterns.iter().map(|_| self.infer.fresh()).collect();
                let mut bound = Vec::new();
                for (pattern, parameter) in patterns.iter().zip(&parameters) {
                    collect_pattern_locals(pattern, &mut bound);
                    self.pattern(module, pattern, parameter, locals, expression.span)?;
                }
                let join_ty = self.infer.fresh();
                let join = self.join(module, body.span, JoinKind::Returns(None), join_ty);
                self.return_joins.push(Some(join));
                let result = self.expr(module, body, locals);
                self.return_joins.pop();
                let result = result?;
                self.add_join_input(join, module, body, &result, JoinConstraint::Unified)?;
                self.close_join(join)?;
                for (pattern, parameter) in patterns.iter().zip(&parameters) {
                    self.pending_closings.push(PendingClosing {
                        module,
                        span: expression.span,
                        ty: *parameter,
                        rows: vec![CoverageRow {
                            pattern: pattern.clone(),
                            coverage: Coverage::Unconditional,
                        }],
                    });
                }
                for local in bound {
                    locals[local.index()] = None;
                }
                Ok(Ty::function(parameters, join_ty))
            }
            h::ExprKind::Call(head, arguments) if matches!(head.kind, h::ExprKind::Dual(_)) => {
                let h::ExprKind::Dual(dual) = &head.kind else {
                    unreachable!("guarded")
                };
                let mut fields = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    fields.push(self.expr(module, argument, locals)?);
                }
                let sites = arguments
                    .iter()
                    .map(|argument| ExpressionSite {
                        site: argument.site,
                        span: argument.span,
                    })
                    .collect();
                Ok(self.defer_tag(module, expression.span, dual, Some(fields), sites))
            }
            h::ExprKind::Call(head, arguments) if matches!(head.kind, h::ExprKind::Tag(_)) => {
                let h::ExprKind::Tag(label) = head.kind else {
                    unreachable!("guarded")
                };
                let mut fields = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    fields.push(self.expr(module, argument, locals)?);
                }
                Ok(self.tag(label, fields))
            }
            h::ExprKind::Call(head, arguments) => {
                let head_type = self.expr(module, head, locals)?;
                let mut argument_types = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    argument_types.push(self.expr(module, argument, locals)?);
                }
                // A known function is held to its arguments one at a time,
                // so what does not fit is told where it is written.
                if let View::Function(parameters, result) = self.infer.resolve(head_type).view() {
                    if parameters.len() != arguments.len() {
                        let call = WrittenCall {
                            span: expression.span,
                            head,
                            arguments,
                            argument_types: &argument_types,
                        };
                        return Err(self.miscounted_call(module, call, parameters));
                    }
                    let given = arguments.iter().zip(&argument_types);
                    for ((argument, ty), parameter) in given.zip(parameters.iter()) {
                        self.unify_at(module, argument.span, ty, parameter)
                            .map_err(|error| self.annotate_argument_error(error, module, head))?;
                    }
                    return Ok(result);
                }
                let result = self.infer.fresh();
                let function = Ty::function(argument_types, result);
                self.unify_at(module, expression.span, &function, &head_type)?;
                Ok(result)
            }
            h::ExprKind::Member(receiver, member) => {
                let receiver = self.expr(module, receiver, locals)?;
                Ok(self.defer_method(
                    module,
                    ExpressionSite {
                        site: expression.site,
                        span: expression.span,
                    },
                    MethodCall {
                        receiver,
                        name: *member,
                        arguments: Vec::new(),
                        reach: Reach::Bare,
                        places: None,
                    },
                ))
            }
            h::ExprKind::Method(receiver, method, member, arguments) => self.method(
                module,
                ExpressionSite {
                    site: expression.site,
                    span: expression.span,
                },
                MethodName {
                    receiver,
                    name: *method,
                    member: Some(*member),
                },
                arguments,
                locals,
            ),
            h::ExprKind::Unary(crate::ast::UnaryOp::Negate, value)
                if matches!(
                    value.kind,
                    h::ExprKind::Number(_) | h::ExprKind::Character(_) | h::ExprKind::Decimal(..)
                ) =>
            {
                let (magnitude, scale, notation) = match &value.kind {
                    h::ExprKind::Number(magnitude) => (magnitude.clone(), None, Notation::Numeric),
                    h::ExprKind::Character(scalar) => {
                        (u32::from(*scalar).into(), None, Notation::Character)
                    }
                    h::ExprKind::Decimal(digits, scale) => {
                        (digits.clone(), Some(*scale), Notation::Numeric)
                    }
                    _ => unreachable!("guarded"),
                };
                let ty = self.infer.fresh();
                self.pending_numerals.push(PendingNumeral {
                    site: Some(expression.site),
                    module,
                    span: expression.span,
                    magnitude,
                    sign: Sign::Negative,
                    scale,
                    notation,
                    ty,
                    resolved: false,
                });
                Ok(ty)
            }
            // A prefix takes its operand's postfixes with it: `-x.abs()` is
            // `-(x.abs())`, as in most languages, which a reader may not expect.
            h::ExprKind::Unary(operator, value) => {
                let name = unary_member(*operator);
                let method = self.method_symbol(module, expression.span, name)?;
                if matches!(
                    value.kind,
                    h::ExprKind::Method(..)
                        | h::ExprKind::Call(..)
                        | h::ExprKind::Member(..)
                        | h::ExprKind::Try(..)
                ) {
                    self.prefix_helps.entry(expression.site).or_insert(
                        "a prefix takes the whole call, field or `?` after it, which binds tighter: `(-x).abs()` applies it first",
                    );
                }
                self.method(
                    module,
                    ExpressionSite {
                        site: expression.site,
                        span: expression.span,
                    },
                    MethodName {
                        receiver: value,
                        name: method,
                        member: None,
                    },
                    &[],
                    locals,
                )
            }
            h::ExprKind::Binary(operator, left, right) => {
                let name = binary_member(*operator);
                let method = self.method_symbol(module, expression.span, name)?;
                let result = self.method(
                    module,
                    ExpressionSite {
                        site: expression.site,
                        span: expression.span,
                    },
                    MethodName {
                        receiver: left,
                        name: method,
                        member: None,
                    },
                    std::slice::from_ref(right),
                    locals,
                )?;
                if matches!(
                    operator,
                    crate::ast::BinaryOp::Equal | crate::ast::BinaryOp::NotEqual
                ) {
                    let bool_ = self.bool_type();
                    self.unify_at(module, expression.span, &result, &bool_)?;
                    Ok(bool_)
                } else if matches!(
                    operator,
                    crate::ast::BinaryOp::Less
                        | crate::ast::BinaryOp::LessEqual
                        | crate::ast::BinaryOp::Greater
                        | crate::ast::BinaryOp::GreaterEqual
                ) {
                    // Each ordering operator is a fixed view of one `cmp`.
                    let order = Ty::named(self.prelude.order, Vec::new());
                    self.unify_at(module, expression.span, &result, &order)?;
                    Ok(self.bool_type())
                } else {
                    Ok(result)
                }
            }
        }
    }
}
