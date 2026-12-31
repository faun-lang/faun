use super::labels::Label;
use super::suggestions::{NamedCall, unknown_type};
use super::uses::Meaning;
use super::{
    Alone, ClauseResolver, HashMap, HiddenPlace, MemberUse, NameError, Outside, PassError,
    QualifiedWord, Symbol, UnimportedMember, capitalised, error, h, literal, reject_repeated_field,
    s, similar,
};
use crate::spelling::lone_parameter;

/// One replacement in a path update such as `{a.b: v, *base}`. `value` is the
/// local that holds `v`, which is evaluated before `base`.
struct PathUpdate<'a> {
    path: &'a [s::Name],
    value: h::LocalId,
    span: s::Span,
}

impl ClauseResolver<'_> {
    pub(super) fn expr(&mut self, expression: s::ExprId) -> Result<h::Expr, PassError> {
        let resolved = self.expr_or_error(expression);
        let resolved = self.or_hole(self.tree[expression].span, resolved)?;
        let written = &self.tree[expression];
        self.scope
            .record(|recorder| recorder.expression(written, &resolved));
        Ok(resolved)
    }

    /// Replaces an expression in error with a hole if the uses of names are
    /// being recorded, so that the rest of the code is recorded too.
    pub(super) fn or_hole(
        &mut self,
        span: s::Span,
        resolved: Result<h::Expr, PassError>,
    ) -> Result<h::Expr, PassError> {
        match resolved {
            Err(_) if self.scope.is_recorded() => Ok(self.sites.expr(span, h::ExprKind::Hole)),
            resolved => resolved,
        }
    }

    fn expr_or_error(&mut self, expression: s::ExprId) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        // Keep the outer span for a parenthesized value, so that an error marks
        // the parentheses too. If a line break follows the `(`, keep the inner
        // span, since an error would mark only the `(`.
        if let s::ExprKind::Paren(inner) = tree[expression].kind {
            let mut grouped = self.expr(inner)?;
            let outer = tree[expression].span;
            let opening = s::Span {
                end: tree[inner].span.start,
                ..outer
            };
            if !opening.text(self.source).contains('\n') {
                grouped.span = outer;
            }
            return Ok(grouped);
        }
        // The names bound by a test that isn't a condition go out of scope
        // here.
        if let s::ExprKind::Is(..) = tree[expression].kind {
            let before = self.locals.clone();
            let tested = self.condition(expression);
            self.hide(&before, HiddenPlace::Test);
            self.locals = before;
            return tested;
        }
        self.written(&tree[expression])
    }

    /// Desugars `[a, *front, b, *back, c]` to
    /// `[a, *front.append(b).concat(back).append(c)]`. A single element is
    /// added with `append`. Several elements in a row become a list, which
    /// `concat` joins.
    fn list_rest(&mut self, rest: s::ExprId) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        let s::ExprKind::Ending(front, last) = tree[rest].kind else {
            return self.expr(rest);
        };
        let mut built = self.copied(front)?;
        let mut run = Vec::new();
        for &element in &tree[last] {
            match tree[element].kind {
                s::ExprKind::Spread(copied) => {
                    built = self.appended(built, std::mem::take(&mut run));
                    let copied = self.copied(copied)?;
                    built = self.joined(built, "concat", copied);
                }
                _ => run.push(self.expr(element)?),
            }
        }
        Ok(self.appended(built, run))
    }

    /// `[*list]`. This makes the checker require a list before it chooses a
    /// method by the type of `list`.
    fn copied(&mut self, list: s::ExprId) -> Result<h::Expr, PassError> {
        let span = self.tree[list].span;
        let list = self.expr(list)?;
        Ok(self
            .sites
            .expr(span, h::ExprKind::List(Vec::new(), Some(Box::new(list)))))
    }

    fn appended(&mut self, built: h::Expr, mut run: Vec<h::Expr>) -> h::Expr {
        match run.len() {
            0 => built,
            1 => {
                let element = run.remove(0);
                self.joined(built, "append", element)
            }
            _ => {
                let span = run[0].span.through(run[run.len() - 1].span);
                let list = self.sites.expr(span, h::ExprKind::List(run, None));
                self.joined(built, "concat", list)
            }
        }
    }

    fn joined(&mut self, built: h::Expr, method: &str, argument: h::Expr) -> h::Expr {
        let span = built.span.through(argument.span);
        let method = self.symbols.intern(method);
        self.sites.expr(
            span,
            h::ExprKind::Method(Box::new(built), method, argument.span, vec![argument]),
        )
    }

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
                        s::StringPart::Interpolation(interpolated) => {
                            let expression = &tree[interpolated];
                            let outer = self.interpolation.replace(expression.span);
                            let value = self.expr(interpolated);
                            self.interpolation = outer;
                            let value = value?;
                            let inspect = self.symbols.intern("inspect");
                            let text = self.sites.expr(
                                expression.span,
                                h::ExprKind::Method(
                                    Box::new(value),
                                    inspect,
                                    expression.span,
                                    Vec::new(),
                                ),
                            );
                            self.sites.interpolate(text.site);
                            Ok(h::StringPart::Interpolation(text))
                        }
                    })
                    .collect::<Result<_, PassError>>()?,
            ),
            s::ExprKind::List(elements, rest) => h::ExprKind::List(
                tree[elements]
                    .iter()
                    .map(|&element| self.expr(element))
                    .collect::<Result<_, _>>()?,
                rest.map(|rest| self.list_rest(rest).map(Box::new))
                    .transpose()?,
            ),
            s::ExprKind::Record(fields) => {
                self.reject_wild_fields(&tree[fields])?;
                let fields = tree[fields]
                    .iter()
                    .map(|field| Ok((self.lone_field(field, expression.span)?, field.value)))
                    .collect::<Result<Vec<_>, _>>()?;
                h::ExprKind::Record(self.record_fields(&fields)?)
            }
            s::ExprKind::Update(fields, base) => {
                self.reject_wild_fields(&tree[fields])?;
                let is_plain = |field: &s::Field| field.path.len() == 1 && !field.reads_old;
                if tree[fields].iter().all(is_plain) {
                    let fields: Vec<_> = tree[fields]
                        .iter()
                        .map(|field| (tree.get(field.path, 0), field.value))
                        .collect();
                    let fields = self.record_fields(&fields)?;
                    h::ExprKind::Update(Box::new(self.expr(base)?), fields)
                } else {
                    self.long_update(&tree[fields], base, expression.span)?
                }
            }
            s::ExprKind::Lambda(patterns, body) => self.lambda(
                |resolver| {
                    resolver.within = match tree[patterns] {
                        [only] => {
                            lone_parameter(tree[only].span(), tree[body].span, resolver.source)
                        }
                        _ => Alone::Parameters,
                    };
                    tree[patterns]
                        .iter()
                        .map(|&pattern| resolver.pattern(pattern))
                        .collect()
                },
                body,
            )?,
            // A section is a lambda whose parameter is the receiver of its
            // first dot. The parameter is bound to the name `.`, so a section
            // inside a section binds that name again.
            s::ExprKind::Section(body) => self.lambda(
                |resolver| {
                    let start = usize::try_from(expression.span.start).expect("u32 fits usize");
                    let dot = resolver.symbols.intern(".");
                    let local = resolver.fresh_local();
                    resolver.locals.insert(dot, local);
                    resolver
                        .scope
                        .record(|recorder| recorder.bind(local, s::Span::new(start, start + 1)));
                    Ok(vec![h::Pattern::Bind(local)])
                },
                body,
            )?,
            s::ExprKind::Block(lines) => h::ExprKind::Block(Box::new(self.block(&tree[lines])?)),
            s::ExprKind::Paren(_) => unreachable!("a value in parentheses is read as the value"),
            s::ExprKind::Call(head, arguments) => {
                let name = tree[tree.bare(head)].span;
                self.named_call = NamedCall::of(tree, expression, name, arguments);
                let applied = self.expr(head)?;
                let is_empty_tag =
                    tree[arguments].is_empty() && matches!(applied.kind, h::ExprKind::Tag(_));
                if is_empty_tag
                    || matches!(tree[tree.bare(head)].kind, s::ExprKind::Name(_))
                        && self.is_value_reference(&applied.kind)
                {
                    return Err(self.called_value(tree[head].span, tree[arguments].len()));
                }
                let mut arguments = self.parts(tree[arguments].iter().copied())?;
                // The identity of the tag's label comes after the tag's values.
                if let h::ExprKind::Tag(_) = applied.kind {
                    let label = self.scope.label_at(applied.site);
                    arguments.extend(label.map(|label| label.value(applied.span, self.sites)));
                }
                h::ExprKind::Call(Box::new(applied), arguments)
            }
            s::ExprKind::Build { function, record } => {
                self.built(expression.span, function, record)?
            }
            s::ExprKind::Member(head, member) => {
                self.reject_module_head(head, member, MemberUse::Read)?;
                if let Some(unknown) = self.unknown_owner(head, None) {
                    return Err(unknown);
                }
                if let Some(found) = self.static_member(head, member) {
                    self.value_or(expression.span, found?)
                } else if let Some(variable) = self.type_variable(head) {
                    if self.is_no_variable(variable) {
                        let unknown = self.unknown_head(variable, member, MemberUse::Read);
                        self.report_unknown(variable, unknown)
                    } else {
                        self.associated(variable, member)
                    }
                } else {
                    let head = self.expr(head)?;
                    let spelling = self.symbols.intern(member.text(self.source));
                    self.scope.label(member, spelling, self.symbols);
                    h::ExprKind::Member(Box::new(head), spelling)
                }
            }
            s::ExprKind::Method {
                receiver: head,
                name: member,
                arguments,
            } => {
                self.reject_module_head(head, member, MemberUse::Called)?;
                self.named_call = NamedCall::of(tree, expression, member.0, arguments);
                if let Some(unknown) = self.unknown_owner(head, Some(member)) {
                    return Err(unknown);
                }
                if let Some(found) = self.static_member(head, member) {
                    let found = found?;
                    if matches!(found, h::ExprKind::Global(global) if self.values.contains(&global))
                    {
                        return Err(self.called_value(tree[head].span.through(member.0), 0));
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
                    if self.is_no_variable(variable) {
                        let unknown = self.unknown_head(variable, member, MemberUse::Called);
                        self.report_unknown(variable, unknown)
                    } else {
                        h::ExprKind::Call(
                            Box::new(h::Expr {
                                site: self.sites.fresh(),
                                span: tree[head].span.through(member.0),
                                kind: self.associated(variable, member),
                            }),
                            arguments,
                        )
                    }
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
            s::ExprKind::If { condition, yes, no } => {
                self.apart(|resolver| resolver.choice(condition, yes, no))?
            }
            s::ExprKind::Return(value) => h::ExprKind::Return(Box::new(self.expr(value)?)),
            s::ExprKind::Match(value, arms) => {
                let value = self.expr(value)?;
                let resolved = tree[arms]
                    .iter()
                    .map(|&arm| self.arm(arm))
                    .collect::<Result<Vec<_>, _>>()?;
                h::ExprKind::Match(Box::new(value), resolved.concat())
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
                self.hide(&before, HiddenPlace::Test);
                self.locals = before;
                let (left, right) = both?;
                h::ExprKind::Binary(s::BinaryOp::And, Box::new(left), Box::new(right))
            }
            s::ExprKind::Wild | s::ExprKind::Equal(_) | s::ExprKind::Range { .. } => {
                unreachable!("pattern syntax must appear only in a pattern")
            }
            s::ExprKind::Ending(..) | s::ExprKind::Spread(_) => {
                unreachable!("a list's end appears only as the list's rest")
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
                h::ExprKind::Binary(operator, Box::new(left), Box::new(self.expr(right)?))
            }
        };
        let site = self.sites.fresh();
        if matches!(
            (&expression.kind, &kind),
            (s::ExprKind::Name(_), h::ExprKind::Constructor(_))
        ) {
            self.sites.word(site);
        }
        Ok(h::Expr {
            site,
            span: expression.span,
            kind,
        })
    }

    /// Only the true branch sees the condition's bindings.
    fn choice(
        &mut self,
        condition: s::ExprId,
        yes: s::ExprId,
        no: s::ExprId,
    ) -> Result<h::ExprKind, PassError> {
        let before = self.locals.clone();
        let condition = self.condition(condition);
        let yes = condition.and_then(|condition| {
            let yes =
                self.apart(|resolver| resolver.branch(|resolver| resolver.body(yes, &before)))?;
            Ok((condition, yes))
        });
        self.hide(&before, HiddenPlace::If);
        self.locals.clone_from(&before);
        let no = yes.and_then(|yes| Ok((yes, self.branch(|resolver| resolver.expr(no))?)));
        self.locals = before;
        let ((condition, yes), no) = no?;
        Ok(h::ExprKind::If(
            Box::new(condition),
            Box::new(yes),
            Box::new(no),
        ))
    }

    pub(super) fn name(&mut self, name: s::Name) -> Result<h::ExprKind, PassError> {
        let spelling = self.symbols.intern(name.text(self.source));
        if self.is_untested(spelling)
            && let Some(&place) = self.hidden.get(&spelling)
        {
            return Err(self.untested_name(name, spelling, place));
        }
        if let Some(&local) = self.locals.get(&spelling) {
            self.read_local(local, name.0);
            return Ok(h::ExprKind::Local(local));
        }
        if let Some(global) = self.scope.use_value(name, spelling) {
            if let Some(methods) = self.methods
                && methods.methods.contains_key(&spelling)
            {
                return Err(self.sibling_and_global(name, methods.canonical, global));
            }
            return Ok(self.value_or(name.0, h::ExprKind::Global(global)));
        }
        if let Some(methods) = self.methods
            && let Some(&method) = methods.methods.get(&spelling)
        {
            self.scope
                .record(|recorder| recorder.name(name, Meaning::Value(method)));
            return Ok(self.value_or(name.0, h::ExprKind::Global(method)));
        }
        if let Some(candidates) = self.scope.use_constructors(spelling) {
            return Ok(h::ExprKind::Constructor(
                self.owned(name, spelling, candidates)?,
            ));
        }
        if let Some(binding) = self.scope.use_data(name, spelling) {
            let mut constructors: Vec<_> = binding
                .constructors
                .keys()
                .map(|constructor| self.symbols.text(*constructor).to_owned())
                .collect();
            constructors.sort_unstable();
            let constructor = constructors.into_iter().next();
            return Err(self.type_as_value(name, constructor));
        }
        // An undeclared capitalized name is a tag, which belongs to no module.
        if capitalised(name.text(self.source)) {
            self.scope.label(name, spelling, self.symbols);
            return Ok(h::ExprKind::Tag(spelling));
        }
        if let Some(&place) = self.hidden.get(&spelling) {
            return Err(self.untested_name(name, spelling, place));
        }
        let shown = name.text(self.source).to_owned();
        let problem = if self.scope.names.modules.contains_key(&spelling) {
            error(
                self.module,
                name.0,
                NameError::ModuleAsValue { module: shown },
            )
        } else if let Some(import) = self.import_by_name(spelling, None) {
            let unimported = NameError::UnimportedName {
                name: shown,
                import,
            };
            error(self.module, name.0, unimported)
        } else {
            self.unknown_name(name)
        };
        Ok(self.report_unknown(name, problem))
    }

    /// `place` is the construct in which the name was last in scope.
    fn untested_name(&self, name: s::Name, spelling: Symbol, place: HiddenPlace) -> PassError {
        let place = if self.hidden_in_arguments.contains(&spelling) {
            HiddenPlace::Arguments
        } else {
            place
        };
        let has_outer = self.locals.contains_key(&spelling)
            || self.scope.names.values.contains_key(&spelling)
            || self
                .methods
                .is_some_and(|own| own.methods.contains_key(&spelling));
        error(
            self.module,
            name.0,
            NameError::UntestedName {
                name: name.text(self.source).to_owned(),
                place,
                has_outer,
            },
        )
    }

    fn report_unknown(&mut self, name: s::Name, problem: PassError) -> h::ExprKind {
        if self.scope.is_recorded() {
            self.scope
                .record(|recorder| recorder.unknown(name, &self.locals));
            return h::ExprKind::Hole;
        }
        let spelling = self.symbols.intern(name.text(self.source));
        // The clause is rejected, so nothing uses this empty tuple.
        if self.unknown.insert(spelling) {
            self.errors.add(problem);
        }
        h::ExprKind::Tuple(Vec::new())
    }

    /// Returns whether `name`, which names no value, can't be a type variable
    /// either. A single letter may be meant as one.
    fn is_no_variable(&self, name: s::Name) -> bool {
        let text = name.text(self.source);
        text.len() > 1 && !self.type_variables.contains(text)
    }

    /// The error for a bare name in a type's block that is both a member of the
    /// type and a definition outside the block.
    fn sibling_and_global(&self, name: s::Name, owner: Symbol, global: Symbol) -> PassError {
        let prefix = |symbol| {
            let text = self.symbols.text(symbol);
            &text[..text.len() - self.symbols.spelling(symbol).len()]
        };
        let outside = if prefix(owner) == prefix(global) {
            Outside::TopLevel
        } else {
            Outside::Imported
        };
        error(
            self.module,
            name.0,
            NameError::SiblingAndGlobal {
                name: name.text(self.source).to_owned(),
                called: !self.values.contains(&global),
                owner: self.symbols.spelling(owner).to_owned(),
                outside,
            },
        )
    }

    /// The import to suggest for `name`, if a module that is imported whole
    /// exports it. If `from` is given, only the module bound to that name is
    /// considered.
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
            let module = self.scope.names.modules.get(&bound)?;
            let exported = &self.modules[module.index()].public.values;
            (from.is_none_or(|from| from == bound) && exported.contains_key(&name))
                .then(|| format!("import {} {{{}}}", path.join("."), self.symbols.text(name)))
        })
    }

    fn reject_module_head(
        &mut self,
        head: s::ExprId,
        member: s::Name,
        used: MemberUse,
    ) -> Result<(), PassError> {
        let s::ExprKind::Name(name) = self.tree[self.tree.bare(head)].kind else {
            return Ok(());
        };
        let text = name.text(self.source);
        let spelling = self.symbols.intern(text);
        if self.locals.contains_key(&spelling)
            || self.type_variables.contains(text)
            || !self.scope.names.modules.contains_key(&spelling)
        {
            return Ok(());
        }
        let member = self.symbols.intern(member.text(self.source));
        Err(error(
            self.module,
            name.0,
            NameError::ModuleMember {
                module: text.to_owned(),
                member: self.symbols.text(member).to_owned(),
                used,
                import: self.import_by_name(member, Some(spelling)),
            },
        ))
    }

    /// Turns a reference to a value into a call, since a value is a definition
    /// without parameters.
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

    pub(super) fn called_value(&self, span: s::Span, arguments: usize) -> PassError {
        error(
            self.module,
            span,
            NameError::CalledValue {
                written: span.text(self.source).to_owned(),
                arguments,
            },
        )
    }

    /// The name `a` in `a.zero`, if it is a type variable of the signature or
    /// names nothing else.
    pub(super) fn type_variable(&self, head: s::ExprId) -> Option<s::Name> {
        let s::ExprKind::Name(name) = self.tree[self.tree.bare(head)].kind else {
            return None;
        };
        let text = name.text(self.source);
        if !text.starts_with(|character: char| character.is_ascii_lowercase()) {
            return None;
        }
        if self.type_variables.contains(text) {
            return Some(name);
        }
        let Some(spelling) = self.symbols.find(text) else {
            return Some(name);
        };
        let is_hidden = self.hidden.contains_key(&spelling) && !self.type_variables.contains(text);
        let named = is_hidden
            || self.locals.contains_key(&spelling)
            || self.scope.names.values.contains_key(&spelling)
            || self
                .methods
                .is_some_and(|binding| binding.methods.contains_key(&spelling));
        (!named).then_some(name)
    }

    fn associated(&mut self, variable: s::Name, member: s::Name) -> h::ExprKind {
        let text = variable.text(self.source);
        let candidates = self.values_in_scope().chain(self.scope.names.types.keys());
        let similar = similar(text, candidates, self.symbols);
        h::ExprKind::Associated(Box::new(h::AssociatedMember {
            variable: self.symbols.intern(text),
            variable_span: variable.0,
            member: self.symbols.intern(member.text(self.source)),
            similar,
        }))
    }

    pub(super) fn values_in_scope(&self) -> impl Iterator<Item = &Symbol> {
        let methods = self.methods.into_iter().flat_map(|own| own.methods.keys());
        self.locals
            .keys()
            .chain(self.scope.names.values.keys())
            .chain(methods)
    }

    /// The name of a field in a record without a base, where a path or a section
    /// has nothing to read.
    pub(super) fn lone_field(
        &self,
        field: &s::Field,
        record: s::Span,
    ) -> Result<s::Name, PassError> {
        let [name] = self.tree[field.path] else {
            let problem = NameError::NestedFieldOutsideUpdate;
            return Err(error(self.module, record, problem));
        };
        if field.reads_old {
            let problem = NameError::SectionOutsideUpdate {
                field: name.text(self.source).to_owned(),
            };
            return Err(error(self.module, self.tree[field.value].span, problem));
        }
        Ok(name)
    }

    /// Desugars `{a.b: v, c: .f(), *base}` to
    /// `{a: {b: v, *base.a}, c: base.c.f(), *base}`. Each value is evaluated once
    /// in the order written, and the base after them or before the first section.
    fn long_update(
        &mut self,
        fields: &[s::Field],
        base: s::ExprId,
        span: s::Span,
    ) -> Result<h::ExprKind, PassError> {
        let tree = self.tree;
        let mut bindings = Vec::new();
        let mut paths = Vec::new();
        let mut read = None;
        let mut names = Vec::new();
        for field in fields {
            let path = &tree[field.path];
            let value = if field.reads_old {
                let base = match &read {
                    Some(base) => base,
                    None => &*read.insert(self.bound_base(base, &mut bindings)?),
                };
                let old = self.old_value(base, path, &mut names);
                let dot = s::Span {
                    end: tree[field.value].span.start + 1,
                    ..tree[field.value].span
                };
                let local = self.bind(old, &mut bindings);
                self.scope.record(|recorder| recorder.bind(local, dot));
                let name = self.symbols.intern(".");
                let outer = self.locals.insert(name, local);
                let value = self.expr(field.value);
                match outer {
                    Some(outer) => self.locals.insert(name, outer),
                    None => self.locals.remove(&name),
                };
                value?
            } else {
                self.expr(field.value)?
            };
            let span = value.span;
            paths.push(PathUpdate {
                path,
                value: self.bind(value, &mut bindings),
                span,
            });
        }
        let read = match read {
            Some(read) => read,
            None => self.bound_base(base, &mut bindings)?,
        };
        let result = self.path_update(read, &paths, span)?;
        for (site, name) in names {
            self.scope.label_site(site, self.scope.label_of(name));
        }
        Ok(h::ExprKind::Block(Box::new(h::Body {
            bindings,
            result: self.sites.expr(span, result),
        })))
    }

    fn bind(&mut self, value: h::Expr, bindings: &mut Vec<h::Binding>) -> h::LocalId {
        let local = self.fresh_local();
        bindings.push(h::Binding {
            pattern: h::Pattern::Bind(local),
            pattern_span: value.span,
            value,
        });
        local
    }

    /// Binds the base of an update and returns a read of it. A name or a field of
    /// one is read in place, because a binding would move all of a record whose
    /// replaced fields may contain a resource that is already closed.
    fn bound_base(
        &mut self,
        base: s::ExprId,
        bindings: &mut Vec<h::Binding>,
    ) -> Result<h::Expr, PassError> {
        let base = self.expr(base)?;
        if reads_local(&base) {
            return Ok(base);
        }
        let span = base.span;
        let local = self.bind(base, bindings);
        Ok(self.sites.expr(span, h::ExprKind::Local(local)))
    }

    /// `base.a.b` for the path `a.b`. Adds the site of each field to `names`,
    /// because [`Self::path_update`] creates their labels later.
    fn old_value(
        &mut self,
        base: &h::Expr,
        path: &[s::Name],
        names: &mut Vec<(h::SiteId, s::Name)>,
    ) -> h::Expr {
        let mut old = self.read_again(base);
        for &name in path {
            let field = self.symbols.intern(name.text(self.source));
            old = self
                .sites
                .expr(name.0, h::ExprKind::Member(Box::new(old), field));
            names.push((old.site, name));
        }
        old
    }

    /// Builds the update from `paths`, with one nested update for all the paths
    /// that start with the same field. It is an error to replace a field and
    /// also update one of its nested fields.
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
            if let Some(earlier) = paths[..at]
                .iter()
                .find(|earlier| spelled(earlier.path) == spelled(path))
                && let (Some(first), Some(last)) = (path.first(), path.last())
            {
                let again = first.0.through(last.0);
                let problem = NameError::RepeatedField {
                    field: spelled(path),
                    first: earlier.path[0]
                        .0
                        .through(earlier.path[earlier.path.len() - 1].0),
                };
                return Err(error(self.module, again, problem));
            }
        }
        let mut heads: Vec<(Symbol, Option<Label>)> = Vec::new();
        let mut groups: HashMap<Symbol, Vec<PathUpdate<'_>>> = HashMap::default();
        for &PathUpdate { path, value, span } in paths {
            let head = self.symbols.intern(path[0].text(self.source));
            match heads.iter().find(|(earlier, _)| *earlier == head) {
                Some((_, Some(label))) => self.scope.label_again(path[0], *label),
                Some((_, None)) => {}
                None => heads.push((head, self.scope.label(path[0], head, self.symbols))),
            }
            groups.entry(head).or_default().push(PathUpdate {
                path: &path[1..],
                value,
                span,
            });
        }
        let mut fields = Vec::with_capacity(heads.len());
        for (head, label) in heads {
            let group = &groups[&head];
            let value = match group.as_slice() {
                &[
                    PathUpdate {
                        path: [],
                        value,
                        span,
                    },
                ] => self.sites.expr(span, h::ExprKind::Local(value)),
                _ if group.iter().any(|update| update.path.is_empty()) => {
                    return Err(error(
                        self.module,
                        span,
                        NameError::OverlappingUpdate {
                            field: self.symbols.text(head).to_owned(),
                        },
                    ));
                }
                _ => {
                    let read = self.read_again(&base);
                    let inner = self
                        .sites
                        .expr(span, h::ExprKind::Member(Box::new(read), head));
                    self.scope.label_site(inner.site, label);
                    let updated = self.path_update(inner, group, span)?;
                    self.sites.expr(span, updated)
                }
            };
            fields.push((head, value));
            fields.extend(label.map(|label| (label.beside, label.value(span, self.sites))));
        }
        Ok(h::ExprKind::Update(Box::new(base), fields))
    }

    /// Copies a read of the base. Each copy gets a new site, so that type
    /// checking can tell the uses apart.
    pub(super) fn read_again(&mut self, base: &h::Expr) -> h::Expr {
        let kind = match &base.kind {
            h::ExprKind::Local(local) => h::ExprKind::Local(*local),
            h::ExprKind::Member(inner, field) => {
                h::ExprKind::Member(Box::new(self.read_again(inner)), *field)
            }
            _ => unreachable!("a path update's base is a local or a field of one"),
        };
        let read = self.sites.expr(base.span, kind);
        self.scope
            .label_site(read.site, self.scope.label_at(base.site));
        read
    }

    /// Rejects a field named `_`. Only the record of a builder can have one,
    /// whose value is passed to the builder's function and left out of the
    /// result.
    fn reject_wild_fields(&self, fields: &[s::Field]) -> Result<(), PassError> {
        let wild = fields
            .iter()
            .map(|field| self.tree.get(field.path, 0))
            .find(|name| name.text(self.source) == "_");
        wild.map_or(Ok(()), |name| {
            Err(error(self.module, name.0, NameError::WildField))
        })
    }

    pub(super) fn record_fields(
        &mut self,
        fields: &[(s::Name, s::ExprId)],
    ) -> Result<Vec<(Symbol, h::Expr)>, PassError> {
        reject_repeated_field(
            self.module,
            fields.iter().map(|(name, _)| *name),
            self.source,
        )?;
        let mut resolved = Vec::with_capacity(fields.len());
        for &(written, value) in fields {
            let name = self.symbols.intern(written.text(self.source));
            resolved.push((name, self.expr(value)?));
            let label = self.scope.label(written, name, self.symbols);
            resolved.extend(label.map(|label| (label.beside, label.value(written.0, self.sites))));
        }
        Ok(resolved)
    }

    /// The constructor that a bare word names. In a type's block, this is the
    /// type's own constructor if it has one with that name. Otherwise only one
    /// constructor in scope can have the name.
    pub(super) fn owned(
        &self,
        name: s::Name,
        spelling: Symbol,
        candidates: &[Symbol],
    ) -> Result<Symbol, PassError> {
        let home = self
            .methods
            .and_then(|binding| binding.constructors.get(&spelling));
        let only = match candidates {
            [constructor] => Some(constructor),
            _ => None,
        };
        if let Some(&constructor) = home.or(only) {
            self.scope
                .record(|recorder| recorder.name(name, Meaning::Constructor(constructor)));
            return Ok(constructor);
        }
        let mut owners: Vec<_> = self
            .scope
            .names
            .types
            .iter()
            .filter(|(_, binding)| {
                binding
                    .constructors
                    .get(&spelling)
                    .is_some_and(|constructor| candidates.contains(constructor))
            })
            .map(|(name, _)| self.symbols.text(*name).to_owned())
            .collect();
        owners.sort_unstable();
        Err(error(
            self.module,
            name.0,
            NameError::SharedWord {
                word: self.symbols.text(spelling).to_owned(),
                owners,
            },
        ))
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
        let binding = self.scope.use_type(owner, owner_spelling)?;
        if capitalised(member.text(self.source)) {
            return Some(self.qualified(owner, member).map(h::ExprKind::Constructor));
        }
        let member_spelling = self.symbols.intern(member.text(self.source));
        let method = binding.methods.get(&member_spelling).copied();
        if let Some(method) = method {
            self.scope
                .record(|recorder| recorder.name(member, Meaning::Value(method)));
        }
        Some(
            method
                .map(h::ExprKind::Global)
                .ok_or_else(|| self.missing_method(owner, member, binding)),
        )
    }

    /// Resolves a constructor written as `Owner.Member`. It must be declared
    /// and visible here.
    pub(super) fn qualified(
        &mut self,
        owner: s::Name,
        member: s::Name,
    ) -> Result<Symbol, PassError> {
        let owner_spelling = self.symbols.intern(owner.text(self.source));
        let member_spelling = self.symbols.intern(member.text(self.source));
        let binding = self.scope.use_type(owner, owner_spelling).ok_or_else(|| {
            unknown_type(self.module, owner, 0, self.source, self.scope, self.symbols)
        })?;
        let constructor = binding.constructors.get(&member_spelling).copied();
        if let Some(constructor) = constructor {
            self.scope
                .record(|recorder| recorder.name(member, Meaning::Constructor(constructor)));
        }
        constructor.ok_or_else(|| {
            let unimported = UnimportedMember::find(
                QualifiedWord {
                    ty: binding.canonical,
                    owner: owner_spelling,
                    member: member_spelling,
                },
                &self.modules[self.module.index()],
                self.modules,
                self.symbols,
            );
            if let Some(unimported) = unimported {
                let problem = NameError::UnimportedConstructor {
                    owner: owner.text(self.source).to_owned(),
                    constructor: member.text(self.source).to_owned(),
                };
                return unimported.advise(error(self.module, member.0, problem));
            }
            self.private_constructor(owner, member, binding)
                .unwrap_or_else(|| self.missing_constructor(owner, member, binding))
        })
    }
}

/// Whether `expr` is a local or a field of one.
fn reads_local(expr: &h::Expr) -> bool {
    match &expr.kind {
        h::ExprKind::Local(_) => true,
        h::ExprKind::Member(inner, _) => reads_local(inner),
        _ => false,
    }
}
