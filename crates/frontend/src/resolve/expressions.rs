use super::{
    Advised, ClauseResolver, ConstructorSubstitution, HashMap, HashSet, PassError, Symbol,
    capitalised, error, h, literal, repeated, s, standing_sum,
};

struct PathUpdate<'a> {
    path: &'a [s::Name],
    value: s::ExprId,
}

impl ClauseResolver<'_> {
    pub(super) fn expr(&mut self, expression: s::ExprId) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        // Keep the outer span for a parenthesized value.
        if let s::ExprKind::Paren(inner) = tree[expression].kind {
            let mut grouped = self.expr(inner)?;
            grouped.span = tree[expression].span;
            return Ok(grouped);
        }
        // A standalone test's bindings do not escape it.
        if let s::ExprKind::Is(..) = tree[expression].kind {
            let before = self.locals.clone();
            let tested = self.condition(expression);
            self.hide(&before);
            self.locals = before;
            return tested;
        }
        self.written(&tree[expression])
    }

    /// See [`Self::expr`].
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each expression, saying what it reads and binds"
    )]
    pub(super) fn written(&mut self, expression: &s::Expr) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        let kind = match expression.kind {
            s::ExprKind::Name(name) => self.name(name)?,
            s::ExprKind::Number(numeral) if numeral.kind == s::NumeralKind::Decimal => {
                let (digits, scale) = literal::decimal(numeral, self.source)
                    .expect("literals were validated while parsing");
                h::ExprKind::Decimal(digits, scale)
            }
            s::ExprKind::Number(numeral) if numeral.kind == s::NumeralKind::Character => {
                h::ExprKind::Character(
                    literal::scalar(numeral, self.source)
                        .expect("literals were validated while parsing"),
                )
            }
            s::ExprKind::Number(numeral) => h::ExprKind::Number(
                literal::magnitude(numeral, self.source)
                    .expect("literals were validated while parsing"),
            ),
            s::ExprKind::String(parts) => h::ExprKind::String(
                tree[parts]
                    .iter()
                    .map(|&part| match part {
                        s::StringPart::Text(span) => Ok(h::StringPart::Text(
                            literal::decode_text(span.text(self.source))
                                .expect("literals were validated while parsing")
                                .as_bytes()
                                .to_vec(),
                        )),
                        s::StringPart::Splice(spliced, width) => {
                            let value = self.expr(spliced)?;
                            let expression = &tree[spliced];
                            let to_str = self.symbols.intern("to_str");
                            let text = self.sites.expr(
                                expression.span,
                                h::ExprKind::Method(
                                    Box::new(value),
                                    to_str,
                                    expression.span,
                                    Vec::new(),
                                ),
                            );
                            self.sites.splice(text.site);
                            let Some(width) = width else {
                                return Ok(h::StringPart::Splice(text));
                            };
                            // Lower right-aligned splices such as `${value:>7}`
                            // through `pad_start`.
                            let pad = self.symbols.intern(match width.align {
                                s::Align::Left => "pad_end",
                                s::Align::Right => "pad_start",
                            });
                            let columns = self.sites.expr(
                                width.columns.span,
                                h::ExprKind::Number(
                                    literal::magnitude(width.columns, self.source)
                                        .expect("literals were validated while parsing"),
                                ),
                            );
                            let padded = self.sites.expr(
                                expression.span,
                                h::ExprKind::Method(
                                    Box::new(text),
                                    pad,
                                    width.columns.span,
                                    vec![columns],
                                ),
                            );
                            Ok(h::StringPart::Splice(padded))
                        }
                    })
                    .collect::<Result<_, PassError>>()?,
            ),
            s::ExprKind::List(elements, rest) => h::ExprKind::List(
                tree[elements]
                    .iter()
                    .map(|&element| self.expr(element))
                    .collect::<Result<_, _>>()?,
                rest.map(|rest| self.expr(rest).map(Box::new)).transpose()?,
            ),
            s::ExprKind::Record(fields) => {
                let fields = tree[fields]
                    .iter()
                    .map(|field| match tree[field.path] {
                        [name] => Ok((name, field.value)),
                        _ => Err(error(
                            self.module,
                            expression.span,
                            "a field of a field is replaced only in an update: \
                             `{a.b: value, *base}`",
                        )),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                h::ExprKind::Record(self.record_fields(&fields)?)
            }
            s::ExprKind::Update(fields, base) => {
                let base = self.expr(base)?;
                if tree[fields].iter().all(|field| field.path.len() == 1) {
                    let fields: Vec<_> = tree[fields]
                        .iter()
                        .map(|field| (tree.get(field.path, 0), field.value))
                        .collect();
                    h::ExprKind::Update(Box::new(base), self.record_fields(&fields)?)
                } else {
                    // Lower `{a.b: v, *base}` to `{a: {b: v, *base.a}, *base}`
                    // with one evaluation of the base.
                    let local = self.fresh_local();
                    let read = self.sites.expr(base.span, h::ExprKind::Local(local));
                    let paths: Vec<_> = tree[fields]
                        .iter()
                        .map(|field| PathUpdate {
                            path: &tree[field.path],
                            value: field.value,
                        })
                        .collect();
                    let result = self.path_update(read, &paths, expression.span)?;
                    h::ExprKind::Block(Box::new(h::Body {
                        bindings: vec![h::Binding {
                            pattern: h::Pattern::Bind(local),
                            value: base,
                        }],
                        result: self.sites.expr(expression.span, result),
                    }))
                }
            }
            s::ExprKind::Lambda(patterns, body) => self.lambda(
                |resolver| {
                    tree[patterns]
                        .iter()
                        .map(|&pattern| resolver.total_pattern(pattern))
                        .collect()
                },
                body,
            )?,
            // A section's dot supplies the lambda parameter used as its first
            // receiver.
            s::ExprKind::Section(body) => {
                let start = usize::try_from(expression.span.start).expect("u32 fits usize");
                let dot = s::Name(s::Span::new(start, start + 1));
                self.lambda(
                    |resolver| Ok(vec![resolver.pattern_written(&s::Pattern::Bind(dot))?]),
                    body,
                )?
            }
            // Restore the outer scope after resolving the block, including any
            // rebindings.
            s::ExprKind::Block(lines) => {
                let saved = self.locals.clone();
                self.nested += 1;
                let body = self.lines(&tree[lines], None);
                self.nested -= 1;
                self.locals = saved;
                h::ExprKind::Block(Box::new(body?))
            }
            s::ExprKind::Paren(_) => unreachable!("a value in parentheses is read as the value"),
            s::ExprKind::Call(head, arguments) => {
                let applied = self.applied(head)?;
                if matches!(tree[tree.bare(head)].kind, s::ExprKind::Name(_))
                    && self.is_value_reference(&applied.kind)
                {
                    return Err(self.called_value(tree[head].span));
                }
                let arguments = self.parts(tree[arguments].iter().copied())?;
                h::ExprKind::Call(Box::new(applied), arguments)
            }
            s::ExprKind::Member(head, member) => {
                self.reject_module_head(head, member, "use")?;
                if let Some(found) = self.static_member(head, member) {
                    self.value_or(expression.span, found?)
                } else if let Some(variable) = self.type_variable(head) {
                    h::ExprKind::Associated(variable, self.symbols.intern(member.text(self.source)))
                } else {
                    h::ExprKind::Member(
                        Box::new(self.expr(head)?),
                        self.symbols.intern(member.text(self.source)),
                    )
                }
            }
            s::ExprKind::Method {
                receiver: head,
                name: member,
                arguments,
            } => {
                self.reject_module_head(head, member, "call")?;
                if let Some(found) = self.static_member(head, member) {
                    let found = found?;
                    if matches!(found, h::ExprKind::Global(global) if self.values.contains(&global))
                    {
                        return Err(self.called_value(tree[head].span.through(member.0)));
                    }
                    let arguments = self.parts(tree[arguments].iter().copied())?;
                    h::ExprKind::Call(
                        Box::new(h::Expr {
                            site: self.sites.fresh(),
                            span: tree[head].span.through(member.0),
                            kind: found,
                        }),
                        arguments,
                    )
                } else if let Some(variable) = self.type_variable(head) {
                    let arguments = self.parts(tree[arguments].iter().copied())?;
                    h::ExprKind::Call(
                        Box::new(h::Expr {
                            site: self.sites.fresh(),
                            span: tree[head].span.through(member.0),
                            kind: h::ExprKind::Associated(
                                variable,
                                self.symbols.intern(member.text(self.source)),
                            ),
                        }),
                        arguments,
                    )
                } else {
                    // Resolve the receiver first to preserve evaluation order.
                    let mut parts =
                        self.parts(std::iter::once(head).chain(tree[arguments].iter().copied()))?;
                    let arguments = parts.split_off(1);
                    let receiver = parts
                        .pop()
                        .expect("a method's receiver is one of its parts");
                    h::ExprKind::Method(
                        Box::new(receiver),
                        self.symbols.intern(member.text(self.source)),
                        member.0,
                        arguments,
                    )
                }
            }
            s::ExprKind::Unary(operator, value) => {
                h::ExprKind::Unary(operator, Box::new(self.expr(value)?))
            }
            s::ExprKind::Try(value) => h::ExprKind::Try(Box::new(self.expr(value)?)),
            // Only the true branch sees the condition's bindings.
            s::ExprKind::If { condition, yes, no } => {
                let before = self.locals.clone();
                let condition = self.condition(condition);
                self.nested += 1;
                let yes = condition.and_then(|condition| Ok((condition, self.expr(yes)?)));
                self.hide(&before);
                self.locals.clone_from(&before);
                let no = yes.and_then(|yes| Ok((yes, self.expr(no)?)));
                self.nested -= 1;
                self.locals.clone_from(&before);
                let ((condition, yes), no) = no?;
                h::ExprKind::If(Box::new(condition), Box::new(yes), Box::new(no))
            }
            s::ExprKind::Return(value) => h::ExprKind::Return(Box::new(self.expr(value)?)),
            s::ExprKind::Match(value, arms) => {
                let value = self.expr(value)?;
                let resolved = tree[arms]
                    .iter()
                    .map(|&arm| self.arm(arm))
                    .collect::<Result<_, _>>()?;
                h::ExprKind::Match(Box::new(value), resolved)
            }
            s::ExprKind::Arms(_) => {
                unreachable!("match arms must be attached to an `is` expression")
            }
            s::ExprKind::Is(..) => {
                unreachable!("pattern tests must be resolved through condition handling")
            }
            s::ExprKind::Binary {
                op: s::BinaryOp::And,
                left,
                right,
            } => {
                let before = self.locals.clone();
                let both = self
                    .condition(left)
                    .and_then(|left| Ok((left, self.condition(right)?)));
                self.hide(&before);
                self.locals = before;
                let (left, right) = both?;
                h::ExprKind::Binary(s::BinaryOp::And, Box::new(left), Box::new(right))
            }
            s::ExprKind::Wild
            | s::ExprKind::Equal(_)
            | s::ExprKind::Range { .. }
            | s::ExprKind::Ending(..) => {
                unreachable!("pattern syntax must appear only in a pattern")
            }
            s::ExprKind::Tuple(members) => h::ExprKind::Tuple(
                tree[members]
                    .iter()
                    .map(|&member| self.expr(member))
                    .collect::<Result<_, _>>()?,
            ),
            s::ExprKind::Binary {
                op: operator,
                left,
                right,
            } => {
                let left = self.expr(left)?;
                let conditional = matches!(operator, s::BinaryOp::Or);
                self.conditional += u32::from(conditional);
                let right = self.expr(right);
                self.conditional -= u32::from(conditional);
                h::ExprKind::Binary(operator, Box::new(left), Box::new(right?))
            }
        };
        Ok(h::Expr {
            site: self.sites.fresh(),
            span: expression.span,
            kind,
        })
    }

    /// When a sum expands to separate clauses, its name in a call selects the
    /// constructor matched by this copy.
    pub(super) fn applied(&mut self, id: s::ExprId) -> Result<h::Expr, PassError> {
        let head = s::Expr {
            kind: self.tree[self.tree.bare(id)].kind,
            ..self.tree[id]
        };
        let s::ExprKind::Name(name) = head.kind else {
            return self.expr(id);
        };
        let Some(spelling) = self.symbols.find(name.text(self.source)) else {
            return self.expr(id);
        };
        if let Some(ConstructorSubstitution { sum, constructor }) = self.standing
            && sum == spelling
        {
            return Ok(self
                .sites
                .expr(head.span, h::ExprKind::Constructor(constructor)));
        }
        if standing_sum(self.scope, spelling).is_some() {
            let shown = name.text(self.source);
            return Err(error(
                self.module,
                head.span,
                format!(
                    "`{shown}(…)` builds the constructor its clause took apart, and this \
                     clause takes none apart as `{shown}`"
                ),
            )
            .help(format!(
                "name the constructor, or take the value apart as `{shown}(…)` among the \
                 clause's parameters"
            )));
        }
        self.expr(id)
    }

    pub(super) fn name(&mut self, name: s::Name) -> Result<h::ExprKind, PassError> {
        let spelling = self.symbols.intern(name.text(self.source));
        if let Some(&local) = self.locals.get(&spelling) {
            self.read.insert(local);
            return Ok(h::ExprKind::Local(local));
        }
        if let Some(&global) = self.scope.values.get(&spelling) {
            return Ok(self.value_or(name.0, h::ExprKind::Global(global)));
        }
        if let Some(methods) = self.methods
            && let Some(&method) = methods.methods.get(&spelling)
        {
            return Ok(self.value_or(name.0, h::ExprKind::Global(method)));
        }
        if let Some(candidates) = self.scope.constructors.get(&spelling) {
            return Ok(h::ExprKind::Dual(self.dual(spelling, candidates)));
        }
        // An undeclared capitalized name denotes a structural tag in no module.
        if capitalised(name.text(self.source)) {
            return Ok(h::ExprKind::Tag(spelling));
        }
        if self.hidden.contains(&spelling) {
            let error = error(
                self.module,
                name.0,
                format!(
                    "`{}` is in scope only where its pattern test succeeds",
                    name.text(self.source)
                ),
            )
            .label("this test might not succeed here");
            let error = if self.hidden_in_arguments.contains(&spelling) {
                error.help(
                    "a test's names go along `&`, not into a call's arguments: `r is Ok(v) & v < 100`",
                )
            } else {
                error
            };
            return Err(error.help("a test binds along its `&` chain, into `then`, into its clause from a guard, for the lines below its `else` line, and into its arm from an arm's pattern; past an `|` only what both sides bind, and nothing under `!` or in `else`"));
        }
        if self.scope.modules.contains_key(&spelling) {
            let message = format!("`{}` is a module, not a value", name.text(self.source));
            return Err(
                error(self.module, name.0, message).label("this module cannot be used as a value")
            );
        }
        let unknown = error(
            self.module,
            name.0,
            format!("unknown name `{}`", name.text(self.source)),
        );
        Err(match self.import_by_name(spelling, None) {
            Some(import) => unknown.help(format!("import it by name: `{import}`")),
            None => unknown,
        })
    }

    /// The import to write for `name`, where a module imported whole exports
    /// it: the module bound as `from`, or any.
    fn import_by_name(&self, name: Symbol, from: Option<Symbol>) -> Option<String> {
        let syntax = &self.modules[self.module.index()].syntax;
        syntax.items.iter().find_map(|item| {
            let s::Item::Import(s::ImportDecl {
                imported: s::Imported::Module,
                path,
                ..
            }) = item
            else {
                return None;
            };
            let path: Vec<_> = self.tree[*path]
                .iter()
                .map(|part| part.text(self.source))
                .collect();
            let bound = self.symbols.find(path.last()?)?;
            let module = self.scope.modules.get(&bound)?;
            let exported = &self.modules[module.index()].public.values;
            (from.is_none_or(|from| from == bound) && exported.contains_key(&name))
                .then(|| format!("import {} {{{}}}", path.join("."), self.symbols.text(name)))
        })
    }

    /// Rejects `module.member`. `verb` is what the reader does with the member
    /// once it is imported.
    fn reject_module_head(
        &mut self,
        head: s::ExprId,
        member: s::Name,
        verb: &str,
    ) -> Result<(), PassError> {
        let s::ExprKind::Name(name) = self.tree[self.tree.bare(head)].kind else {
            return Ok(());
        };
        let text = name.text(self.source);
        let spelling = self.symbols.intern(text);
        if self.locals.contains_key(&spelling) || !self.scope.modules.contains_key(&spelling) {
            return Ok(());
        }
        let error = error(
            self.module,
            name.0,
            format!("`{text}` is a module, and its functions are imported by name"),
        )
        .label("this module cannot be used as a value");
        let member = self.symbols.intern(member.text(self.source));
        Err(match self.import_by_name(member, Some(spelling)) {
            Some(import) => error.help(format!(
                "write `{import}` and {verb} `{}`",
                self.symbols.text(member)
            )),
            None => error,
        })
    }

    /// Referencing a value calls its nullary definition.
    pub(super) fn value_or(&mut self, span: s::Span, found: h::ExprKind) -> h::ExprKind {
        match found {
            h::ExprKind::Global(global) if self.values.contains(&global) => {
                let definition = self.sites.expr(span, found);
                h::ExprKind::Call(Box::new(definition), Vec::new())
            }
            found => found,
        }
    }

    pub(super) fn is_value_reference(&self, resolved: &h::ExprKind) -> bool {
        matches!(resolved, h::ExprKind::Call(definition, arguments)
            if arguments.is_empty()
                && matches!(definition.kind, h::ExprKind::Global(global) if self.values.contains(&global)))
    }

    pub(super) fn called_value(&self, span: s::Span) -> PassError {
        let shown = span.text(self.source);
        error(
            self.module,
            span,
            format!("`{shown}` is a value, not a function: write `{shown}`"),
        )
    }

    /// An otherwise unbound lowercase name can be the type variable in a
    /// `where` bound.
    pub(super) fn type_variable(&mut self, head: s::ExprId) -> Option<Symbol> {
        let s::ExprKind::Name(name) = self.tree[self.tree.bare(head)].kind else {
            return None;
        };
        let text = name.text(self.source);
        if !text.starts_with(|character: char| character.is_ascii_lowercase()) {
            return None;
        }
        let spelling = self.symbols.intern(text);
        let named = self.locals.contains_key(&spelling)
            || self.scope.values.contains_key(&spelling)
            || self
                .methods
                .is_some_and(|binding| binding.methods.contains_key(&spelling));
        (!named).then_some(spelling)
    }

    /// Coalesce updates that share a path prefix. A whole-field replacement
    /// cannot also update one of its nested fields.
    fn path_update(
        &mut self,
        base: h::Expr,
        paths: &[PathUpdate<'_>],
        span: s::Span,
    ) -> Result<h::ExprKind, PassError> {
        let spelled = |path: &[s::Name]| {
            path.iter()
                .map(|name| name.text(self.source))
                .collect::<Vec<_>>()
                .join(".")
        };
        for (at, &PathUpdate { path, .. }) in paths.iter().enumerate() {
            if paths[..at]
                .iter()
                .any(|earlier| spelled(earlier.path) == spelled(path))
                && let (Some(first), Some(last)) = (path.first(), path.last())
            {
                return Err(repeated(
                    self.module,
                    first.0.through(last.0),
                    &spelled(path),
                ));
            }
        }
        let mut heads: Vec<Symbol> = Vec::new();
        let mut groups: HashMap<Symbol, Vec<PathUpdate<'_>>> = HashMap::default();
        for &PathUpdate { path, value } in paths {
            let head = self.symbols.intern(path[0].text(self.source));
            if !groups.contains_key(&head) {
                heads.push(head);
            }
            groups.entry(head).or_default().push(PathUpdate {
                path: &path[1..],
                value,
            });
        }
        let mut fields = Vec::with_capacity(heads.len());
        for head in heads {
            let group = &groups[&head];
            let value = match group.as_slice() {
                [PathUpdate { path: [], value }] => self.expr(*value)?,
                _ if group.iter().any(|update| update.path.is_empty()) => {
                    return Err(error(
                        self.module,
                        span,
                        format!(
                            "`{}` is replaced whole and in part",
                            self.symbols.text(head)
                        ),
                    )
                    .help("replace it whole, or each part of it, not both"));
                }
                _ => {
                    let read = self.read_again(&base);
                    let inner = self
                        .sites
                        .expr(span, h::ExprKind::Member(Box::new(read), head));
                    let updated = self.path_update(inner, group, span)?;
                    self.sites.expr(span, updated)
                }
            };
            fields.push((head, value));
        }
        Ok(h::ExprKind::Update(Box::new(base), fields))
    }

    /// Give each repeated access a fresh site so type checking can distinguish
    /// its uses.
    pub(super) fn read_again(&mut self, base: &h::Expr) -> h::Expr {
        let kind = match &base.kind {
            h::ExprKind::Local(local) => h::ExprKind::Local(*local),
            h::ExprKind::Member(inner, field) => {
                h::ExprKind::Member(Box::new(self.read_again(inner)), *field)
            }
            _ => unreachable!("a path update's base is a local or a field of one"),
        };
        self.sites.expr(base.span, kind)
    }

    pub(super) fn record_fields(
        &mut self,
        fields: &[(s::Name, s::ExprId)],
    ) -> Result<Vec<(Symbol, h::Expr)>, PassError> {
        let mut seen = HashSet::default();
        let mut resolved = Vec::with_capacity(fields.len());
        for &(written, value) in fields {
            let name = self.symbols.intern(written.text(self.source));
            if !seen.insert(name) {
                return Err(repeated(self.module, written.0, written.text(self.source)));
            }
            resolved.push((name, self.expr(value)?));
        }
        Ok(resolved)
    }

    /// Give the ambiguous name a site for recording the checker decision.
    pub(super) fn dual(&mut self, spelling: Symbol, candidates: &[Symbol]) -> h::Dual {
        let site = self.sites.fresh();
        h::Dual {
            site,
            spelling,
            candidates: candidates.to_vec(),
            home: self
                .methods
                .and_then(|binding| binding.constructors.get(&spelling).copied()),
        }
    }

    pub(super) fn static_member(
        &mut self,
        head: s::ExprId,
        member: s::Name,
    ) -> Option<Result<h::ExprKind, PassError>> {
        let s::ExprKind::Name(owner) = self.tree[self.tree.bare(head)].kind else {
            return None;
        };
        let owner_spelling = self.symbols.intern(owner.text(self.source));
        let binding = self.scope.types.get(&owner_spelling)?;
        if capitalised(member.text(self.source)) {
            return Some(self.qualified(owner, member).map(h::ExprKind::Constructor));
        }
        let member_spelling = self.symbols.intern(member.text(self.source));
        Some(
            binding
                .methods
                .get(&member_spelling)
                .copied()
                .map(h::ExprKind::Global)
                .ok_or_else(|| {
                    error(
                        self.module,
                        member.0,
                        format!(
                            "type `{}` has no method `{}`",
                            owner.text(self.source),
                            member.text(self.source)
                        ),
                    )
                }),
        )
    }

    /// A qualified name always selects a declared constructor and still obeys
    /// its visibility.
    pub(super) fn qualified(
        &mut self,
        owner: s::Name,
        member: s::Name,
    ) -> Result<Symbol, PassError> {
        let owner_spelling = self.symbols.intern(owner.text(self.source));
        let member_spelling = self.symbols.intern(member.text(self.source));
        self.scope
            .types
            .get(&owner_spelling)
            .ok_or_else(|| {
                error(
                    self.module,
                    owner.0,
                    format!("unknown type `{}`", owner.text(self.source)),
                )
            })?
            .constructors
            .get(&member_spelling)
            .copied()
            .ok_or_else(|| {
                error(
                    self.module,
                    member.0,
                    format!(
                        "type `{}` has no constructor `{}` visible here",
                        owner.text(self.source),
                        member.text(self.source)
                    ),
                )
            })
    }
}
