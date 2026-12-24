use crate::diagnostic::ModuleSite;

use super::{
    Alone, Alternatives, BindingContext, BoundLambda, ClauseResolver, HashMap, HashSet,
    HiddenPlace, ModuleSyntax, NameError, Nesting, PassError, PassedOver, PatternAlternatives,
    PatternContext, Symbol, UnusedBinding, Warning, WrittenBinding, equalities, error, h,
    names_bound, prepend_equalities, s,
};

impl ClauseResolver<'_> {
    /// The names bound since `before` go out of scope with `place`.
    pub(super) fn hide(&mut self, before: &HashMap<Symbol, h::LocalId>, place: HiddenPlace) {
        for (name, local) in &self.locals {
            if before.get(name) != Some(local) {
                self.hidden.insert(*name, place);
                self.tested.push(*name);
            }
        }
    }

    /// A condition exposes all bindings along an `&` chain and those shared by
    /// both sides of an `|`.
    pub(super) fn condition(&mut self, expression: s::ExprId) -> Result<h::Expr, PassError> {
        self.conditional += 1;
        let resolved = self.resolve_condition(expression);
        self.conditional -= 1;
        self.or_hole(self.tree[expression].span, resolved)
    }

    /// See [`Self::condition`].
    pub(super) fn resolve_condition(&mut self, id: s::ExprId) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        let expression = &tree[id];
        let kind = match expression.kind {
            s::ExprKind::Paren(inner) => {
                let mut resolved = self.resolve_condition(inner)?;
                resolved.span = expression.span;
                return Ok(resolved);
            }
            // Run explicit pattern equalities only after the shape matches.
            s::ExprKind::Is(tested, pattern) => {
                self.part_compared(pattern, tree[tested].span.text(self.source))?;
                let value = self.expr(tested)?;
                let outer = std::mem::replace(&mut self.pattern_context, PatternContext::Match);
                let comparing = self.compared.replace(Vec::new());
                self.shadowing = Some(HashSet::default());
                let pattern_span = tree[pattern].span();
                let pattern = self.pattern(pattern);
                self.shadowing = None;
                self.pattern_context = outer;
                let compared = std::mem::replace(&mut self.compared, comparing);
                let tested = h::ExprKind::Is(Box::new(h::Test {
                    value,
                    pattern: pattern?,
                    pattern_span,
                }));
                let tested = self.sites.expr(expression.span, tested);
                let compared = compared.unwrap_or_default();
                let Some(comparisons) = equalities(compared, self.sites) else {
                    return Ok(tested);
                };
                h::ExprKind::Binary(s::BinaryOp::And, Box::new(tested), Box::new(comparisons))
            }
            s::ExprKind::Binary {
                op: s::BinaryOp::And,
                left,
                right,
            } => h::ExprKind::Binary(
                s::BinaryOp::And,
                Box::new(self.condition(left)?),
                Box::new(self.condition(right)?),
            ),
            s::ExprKind::Binary {
                op: s::BinaryOp::Or,
                left,
                right,
            } => {
                let Alternatives { left, right } = self.either(left, right)?;
                h::ExprKind::Binary(s::BinaryOp::Or, Box::new(left), Box::new(right))
            }
            _ => return self.expr(id),
        };
        Ok(self.sites.expr(expression.span, kind))
    }

    /// An arm's guard and body share its pattern bindings.
    /// Each branch of an arm becomes an arm of its own.
    pub(super) fn arm(&mut self, arm: s::Arm) -> Result<Vec<h::Arm>, PassError> {
        self.tree
            .branches(arm.results)
            .map(|branch| self.arm_branch(arm.pattern, branch))
            .collect()
    }

    fn arm_branch(
        &mut self,
        written: s::PatternId,
        branch: s::Branch,
    ) -> Result<h::Arm, PassError> {
        self.part_compared(written, "value")?;
        let before = self.locals.clone();
        let outer = std::mem::replace(&mut self.pattern_context, PatternContext::Match);
        let comparing = self.compared.replace(Vec::new());
        self.shadowing = Some(HashSet::default());
        let pattern = self.pattern(written);
        self.shadowing = None;
        self.pattern_context = outer;
        let compared = std::mem::replace(&mut self.compared, comparing).unwrap_or_default();
        let resolved = pattern.and_then(|pattern| {
            let condition = branch
                .guard
                .map(|guard| self.condition(guard))
                .transpose()?;
            let guard = prepend_equalities(compared, condition, self.sites);
            let outer = std::mem::replace(&mut self.nesting, Nesting::Branch);
            let body = self.expr(branch.result);
            self.nesting = outer;
            let body = body?;
            Ok(h::Arm {
                pattern,
                pattern_span: self.tree[written].span(),
                guard,
                body,
            })
        });
        self.hide(&before, HiddenPlace::Arm);
        self.locals = before;
        resolved
    }

    /// Reserve pattern equality for a part of a value. Comparing the whole
    /// value uses expression `==`.
    pub(super) fn part_compared(
        &self,
        pattern: s::PatternId,
        value: &str,
    ) -> Result<(), PassError> {
        let s::Pattern::Equal { span, name } = self.tree[self.tree.bare_pattern(pattern)] else {
            return Ok(());
        };
        Err(error(
            self.module,
            span,
            NameError::EqualityWithWhole {
                name: name.text(self.source).to_owned(),
                value: value.to_owned(),
            },
        ))
    }

    /// A line that binds a name again shadows the old local with a fresh one
    /// for the rest of the block.
    pub(super) fn bind_again(
        &mut self,
        name: s::Name,
        spelling: Symbol,
    ) -> Result<h::Pattern, PassError> {
        if self.conditional > 0 {
            return Err(error(
                self.module,
                name.0,
                NameError::BoundAgainInCondition {
                    name: name.text(self.source).to_owned(),
                },
            ));
        }
        Ok(self.rebind(name, spelling))
    }

    /// The caller has checked that this pattern does not bind the name yet.
    pub(super) fn rebind(&mut self, name: s::Name, spelling: Symbol) -> h::Pattern {
        if let Some(bound) = self.shadowing.as_mut() {
            bound.insert(spelling);
        }
        let local = self.fresh_local();
        self.locals.insert(spelling, local);
        self.bound_at.insert(spelling, name.0);
        let kind = match self.nesting {
            Nesting::Clause => UnusedBinding::Again,
            Nesting::Branch => UnusedBinding::AgainInBranch,
            Nesting::Block => UnusedBinding::AgainInBlock,
            Nesting::Lambda => UnusedBinding::AgainInLambda { list: None },
        };
        self.record_binding(WrittenBinding {
            local,
            span: name.0,
            name: spelling,
            kind,
        });
        h::Pattern::Bind(local)
    }

    /// A name in a test or a lambda's parameter documents a shape, so only the
    /// names of a line's `=` and of a clause's parameters are recorded. A
    /// leading `_` marks a name as unused.
    pub(super) fn record_binding(&mut self, binding: WrittenBinding) {
        self.scope
            .record(|recorder| recorder.bind(binding.local, binding.span));
        if self.binding_context == BindingContext::Outside
            || self.symbols.text(binding.name).starts_with('_')
        {
            return;
        }
        let first = (self.alternative.as_ref())
            .and_then(|_| self.bound.iter_mut().find(|it| it.local == binding.local));
        match first {
            Some(first) => first.kind = UnusedBinding::InAlternatives,
            None => self.bound.push(binding),
        }
    }

    pub(super) fn read_local(&mut self, local: h::LocalId, span: s::Span) {
        self.read.insert(local);
        self.scope.record(|recorder| recorder.read(local, span));
    }

    fn bound_whole(&mut self, local: h::LocalId, value: s::ExprId) {
        if let Some(binding) = self.bound.last_mut()
            && binding.local == local
            && binding.kind == UnusedBinding::Part
            && !self.tree.is_effect_call(value, self.source)
        {
            binding.kind = UnusedBinding::Whole;
        }
    }

    /// The binding just made is reported once, so not as unused too.
    fn warn_of_self_binding(&mut self, local: h::LocalId, value: s::ExprId) {
        let s::ExprKind::Name(read) = self.tree[self.tree.bare(value)].kind else {
            return;
        };
        let name = read.text(self.source);
        let itself = |binding: &mut WrittenBinding| {
            binding.local == local && self.symbols.text(binding.name) == name
        };
        if let Some(binding) = self.bound.pop_if(itself) {
            let at = ModuleSite {
                module: self.module,
                span: binding.span.through(read.0),
            };
            let name = name.to_owned();
            self.warnings.add(at, Warning::SelfBinding { name });
        }
    }

    pub(super) fn warn_of_unused(&mut self, body: s::ExprId) {
        for binding in std::mem::take(&mut self.bound) {
            if self.read.contains(&binding.local) {
                continue;
            }
            let at = ModuleSite {
                module: self.module,
                span: binding.span,
            };
            let name = self.symbols.text(binding.name).to_owned();
            let kind = if self.is_in_braces(&name, body) {
                UnusedBinding::InBraces
            } else if let UnusedBinding::AgainInLambda { .. } = binding.kind {
                UnusedBinding::AgainInLambda {
                    list: self.list_around(binding.span, body),
                }
            } else {
                binding.kind
            };
            self.warnings.add(at, Warning::UnusedBinding { name, kind });
        }
    }

    /// The clause's parameters that neither its guard nor its body reads.
    pub(super) fn unread_parameters(
        &self,
        parameters: Vec<WrittenBinding>,
        body: s::ExprId,
    ) -> Vec<WrittenBinding> {
        let mut unread = parameters;
        unread.retain_mut(|parameter| {
            let is_unread = !self.read.contains(&parameter.local);
            if is_unread && self.is_in_braces(self.symbols.text(parameter.name), body) {
                parameter.kind = UnusedBinding::InBraces;
            }
            is_unread
        });
        unread
    }

    /// Whether a string in `body` contains `{name}`, which is only text.
    fn is_in_braces(&self, name: &str, body: s::ExprId) -> bool {
        let written = format!("{{{name}}}");
        let has_name = |expression: s::ExprId| {
            let s::ExprKind::String(parts) = self.tree[expression].kind else {
                return false;
            };
            self.tree[parts].iter().any(|part| match part {
                s::StringPart::Text(span) => span.text(self.source).contains(&written),
                s::StringPart::Splice(_) => false,
            })
        };
        self.find(body, |expression| has_name(expression).then_some(()))
            .is_some()
    }

    /// `xs` and `x` of `xs.each(|x| …)`, where that lambda is the innermost
    /// one around `line`.
    fn list_around(&self, line: s::Span, body: s::ExprId) -> Option<PassedOver> {
        let tree = self.tree;
        let mut innermost = None;
        let mut elements = None;
        self.find(body, |expression| {
            match tree[expression].kind {
                s::ExprKind::Method {
                    receiver,
                    arguments,
                    ..
                } => {
                    let passed = tree[arguments]
                        .iter()
                        .map(|&argument| (argument, receiver))
                        .find(|(argument, _)| tree[*argument].span.contains(line));
                    elements = passed.or(elements);
                }
                s::ExprKind::Lambda(parameters, _) if tree[expression].span.contains(line) => {
                    innermost = Some((expression, parameters));
                }
                _ => {}
            }
            None::<()>
        });
        let (lambda, parameters) = innermost?;
        let (_, list) = elements.filter(|(argument, _)| *argument == lambda)?;
        let [element] = tree[parameters] else {
            return None;
        };
        let [list, element] = [tree[list].span, tree[element].span()]
            .map(|written| written.text(self.source).to_owned());
        Some(PassedOver { list, element })
    }

    pub(super) const fn fresh_local(&mut self) -> h::LocalId {
        let local = h::LocalId(self.next_local);
        self.next_local = self
            .next_local
            .checked_add(1)
            .expect("fewer than 2^32 locals");
        local
    }

    /// Each argument has its own test scope. Resolve a receiver before the
    /// remaining arguments.
    pub(super) fn parts(
        &mut self,
        parts: impl IntoIterator<Item = s::ExprId>,
    ) -> Result<Vec<h::Expr>, PassError> {
        let outer = self.hidden_in_arguments.len();
        let mut resolved = Vec::new();
        let mut read = Ok(());
        for part in parts {
            let mark = self.tested.len();
            match self.argument(part) {
                Ok(part) => resolved.push(part),
                Err(error) => {
                    read = Err(error);
                    break;
                }
            }
            self.hidden_in_arguments
                .extend_from_slice(&self.tested[mark..]);
        }
        self.hidden_in_arguments.truncate(outer);
        read.map(|()| resolved)
    }

    /// Reuse local IDs for names bound on both sides of `|`. Hide bindings that
    /// appear on only one side.
    pub(super) fn either(
        &mut self,
        left: s::ExprId,
        right: s::ExprId,
    ) -> Result<Alternatives, PassError> {
        let before = self.locals.clone();
        let left = self.condition(left)?;
        let after_left = std::mem::replace(&mut self.locals, before.clone());
        let first = after_left
            .iter()
            .filter(|(name, local)| before.get(*name) != Some(*local))
            .map(|(&name, &local)| (name, local))
            .collect();
        let outer = self.alternative.replace(first);
        let right = self.condition(right);
        let first = std::mem::replace(&mut self.alternative, outer).unwrap_or_default();
        let right = right?;
        let after_right = std::mem::replace(&mut self.locals, before.clone());
        for (name, local) in after_left.iter().chain(&after_right) {
            if before.get(name) == Some(local) {
                continue;
            }
            if first.get(name) == Some(local) && after_right.get(name) == Some(local) {
                self.locals.insert(*name, *local);
            } else {
                self.hidden.insert(*name, HiddenPlace::Alternative);
                self.tested.push(*name);
            }
        }
        Ok(Alternatives { left, right })
    }

    pub(super) fn clause_body(&mut self, body: s::ExprId) -> Result<h::Body, PassError> {
        let tree = self.tree;
        match tree[body].kind {
            s::ExprKind::Block(lines) => self.lines(&tree[lines], None),
            _ => Ok(h::Body {
                bindings: Vec::new(),
                result: self.expr(body)?,
            }),
        }
    }

    /// Resolve lines after an early return inside its continuation. Earlier
    /// bindings see the old scopes, while later lines see their rebindings. A
    /// block without a final value returns an empty record.
    pub(super) fn lines(
        &mut self,
        lines: &[s::Statement],
        nothing: Option<s::Span>,
    ) -> Result<h::Body, PassError> {
        let tree = self.tree;
        let early_return_index = lines.iter().position(|line| line.is_early_return());
        let (bound, tail) = match (early_return_index, lines.split_last()) {
            (Some(early_return_index), _) => (&lines[..early_return_index], None),
            (None, Some((&s::Statement::Value(tail), before))) => (before, Some(tail)),
            (None, _) => (lines, None),
        };
        let mut bindings = Vec::with_capacity(bound.len());
        for &line in bound {
            let (pattern, value) = match line {
                s::Statement::Binding { pattern, value } => (Some(pattern), value),
                s::Statement::Value(value) => (None, value),
                s::Statement::Else { .. } | s::Statement::If { .. } => {
                    unreachable!("the lines before the first leaving one")
                }
            };
            let scope = self.locals.clone();
            let resolved = self.expr(value)?;
            let lambda = matches!(tree[value].kind, s::ExprKind::Lambda(..));
            if lambda && let Some(pattern) = pattern {
                self.no_effects(pattern, value)?;
            }
            let pattern_span = pattern.map_or(tree[value].span, |pattern| tree[pattern].span());
            self.shadowing = Some(HashSet::default());
            self.binding_context = BindingContext::Binding;
            let pattern = match pattern {
                Some(pattern) => {
                    self.within = Alone::Binding {
                        pattern: pattern_span,
                        value: tree[value].span,
                        is_bare: matches!(tree[pattern], s::Pattern::Or { .. }),
                    };
                    self.binding_pattern(pattern)
                }
                // A discarded value may have any type here. It is reported
                // once the types are right.
                None if tree.is_effect_call(value, self.source)
                    || !tree.may_stand_alone(value, self.source) =>
                {
                    self.pattern_written(&s::Pattern::Wild(tree[value].span))
                }
                None => self.pattern_written(&s::Pattern::Record {
                    span: tree[value].span,
                    fields: s::Run::empty(),
                    open: false,
                }),
            };
            self.binding_context = BindingContext::Outside;
            self.shadowing = None;
            if let Ok(h::Pattern::Bind(local)) = pattern {
                if lambda {
                    let lambda = BoundLambda {
                        lambda: value,
                        scope,
                    };
                    self.lambdas.insert(local, lambda);
                    continue;
                }
                self.bound_whole(local, value);
                self.warn_of_self_binding(local, value);
            }
            bindings.push(h::Binding {
                pattern: pattern?,
                pattern_span,
                value: resolved,
            });
        }
        let result = match (early_return_index, tail) {
            (Some(early_return_index), _) => self.resolve_early_return(
                lines[early_return_index],
                &lines[early_return_index + 1..],
            )?,
            (None, Some(tail)) => self.expr(tail)?,
            (None, None) => {
                let span = match lines.last() {
                    Some(&s::Statement::Binding { pattern, value }) => {
                        tree[pattern].span().through(tree[value].span)
                    }
                    _ => nothing.unwrap_or_default(),
                };
                self.sites.empty_ending(span)
            }
        };
        Ok(h::Body { bindings, result })
    }

    /// Lower an early return to a branch. Its condition's bindings are visible
    /// on the true branch, whether that branch continues or returns.
    pub(super) fn resolve_early_return(
        &mut self,
        line: s::Statement,
        rest: &[s::Statement],
    ) -> Result<h::Expr, PassError> {
        let (s::Statement::Else {
            span,
            condition,
            early_return,
        }
        | s::Statement::If {
            span,
            condition,
            early_return,
        }) = line
        else {
            unreachable!("a leaving line")
        };
        let before = self.locals.clone();
        let condition = self.condition(condition);
        let (kind, whole) = if let s::Statement::Else { .. } = line {
            let yes = condition.and_then(|condition| {
                let body = self.lines(rest, Some(span))?;
                let whole = span.through(body.result.span);
                let block = self.sites.expr(whole, h::ExprKind::Block(Box::new(body)));
                Ok((condition, block, whole))
            });
            self.hide(&before, HiddenPlace::ElseLine);
            self.locals.clone_from(&before);
            let (condition, yes, whole) = yes?;
            let otherwise = self.expr(early_return)?;
            let kind = h::ExprKind::If(Box::new(condition), Box::new(yes), Box::new(otherwise));
            (kind, whole)
        } else {
            let returned =
                condition.and_then(|condition| Ok((condition, self.expr(early_return)?)));
            self.hide(&before, HiddenPlace::IfLine);
            self.locals.clone_from(&before);
            let (condition, returned) = returned?;
            let body = self.lines(rest, Some(span))?;
            let whole = span.through(body.result.span);
            let rest = self.sites.expr(whole, h::ExprKind::Block(Box::new(body)));
            let kind = h::ExprKind::If(Box::new(condition), Box::new(returned), Box::new(rest));
            (kind, whole)
        };
        self.locals.clone_from(&before);
        Ok(h::Expr {
            site: self.sites.fresh(),
            span: whole,
            kind,
        })
    }

    /// Lambda parameters can shadow outer locals.
    pub(super) fn lambda(
        &mut self,
        parameters: impl FnOnce(&mut Self) -> Result<Vec<h::Pattern>, PassError>,
        body: s::ExprId,
    ) -> Result<h::ExprKind, PassError> {
        let saved = std::mem::take(&mut self.locals);
        let patterns = parameters(self);
        let bound = std::mem::replace(&mut self.locals, saved.clone());
        self.mark_effects(&bound);
        self.locals.extend(bound);
        let outer = std::mem::replace(&mut self.nesting, Nesting::Lambda);
        let body = patterns.and_then(|patterns| Ok((patterns, self.expr(body)?)));
        self.nesting = outer;
        self.locals = saved;
        let (patterns, body) = body?;
        Ok(h::ExprKind::Lambda(patterns, Box::new(body)))
    }

    /// Every alternative must bind the same names to the same local IDs.
    pub(super) fn alternatives(
        &mut self,
        span: s::Span,
        alternatives: &[s::PatternId],
    ) -> Result<h::Pattern, PassError> {
        let before = self.locals.clone();
        let newly = |locals: &HashMap<Symbol, h::LocalId>| -> HashMap<Symbol, h::LocalId> {
            locals
                .iter()
                .filter(|(name, local)| before.get(*name) != Some(*local))
                .map(|(&name, &local)| (name, local))
                .collect()
        };
        // An equality test must be present in every alternative because it
        // guards the whole clause.
        let choosing = std::mem::replace(&mut self.alternatives, PatternAlternatives::Inside);
        let first = self.pattern(alternatives[0])?;
        let bound = newly(&self.locals);
        let outer = self.alternative.replace(bound.clone());
        let mut resolved = vec![first];
        for &alternative in &alternatives[1..] {
            let after_first = std::mem::replace(&mut self.locals, before.clone());
            let pattern = self.pattern(alternative)?;
            let these = newly(&self.locals);
            if let Some(name) = bound
                .keys()
                .chain(these.keys())
                .find(|name| bound.get(name) != these.get(name))
            {
                let name = self.symbols.text(*name);
                return Err(self.ungrouped(alternatives, name).unwrap_or_else(|| {
                    error(
                        self.module,
                        span,
                        NameError::UnevenAlternatives {
                            name: name.to_owned(),
                        },
                    )
                }));
            }
            self.locals = after_first;
            resolved.push(pattern);
        }
        self.alternative = outer;
        self.alternatives = choosing;
        Ok(h::Pattern::Or(resolved))
    }

    /// Suggest parentheses when `turn is 'L' | 'R'` was parsed as `(turn is
    /// 'L') | 'R'`.
    fn ungrouped(&self, alternatives: &[s::PatternId], name: &str) -> Option<PassError> {
        let tree = self.tree;
        let (at, span, inner) =
            alternatives
                .iter()
                .enumerate()
                .find_map(|(at, &alternative)| match tree[alternative] {
                    s::Pattern::As {
                        span,
                        name: bound,
                        pattern,
                    } if bound.text(self.source) == name => Some((at, span, pattern)),
                    _ => None,
                })?;
        let written = ModuleSyntax {
            source: self.source,
            tree,
        };
        let inside = names_bound(written, inner);
        let others = alternatives
            .iter()
            .enumerate()
            .filter(|&(other, _)| other != at);
        if others
            .clone()
            .any(|(_, &other)| names_bound(written, other) != inside)
        {
            return None;
        }
        let shown = |pattern: s::PatternId| tree[pattern].span().text(self.source).to_owned();
        let alternatives = alternatives
            .iter()
            .enumerate()
            .map(|(other, &pattern)| {
                if other == at {
                    shown(inner)
                } else {
                    shown(pattern)
                }
            })
            .collect();
        Some(error(
            self.module,
            span,
            NameError::UngroupedAlternatives {
                name: name.to_owned(),
                bound: shown(inner),
                alternatives,
            },
        ))
    }

    /// The lambda bound to the name `part` is, resolved where it was bound.
    fn argument(&mut self, part: s::ExprId) -> Result<h::Expr, PassError> {
        let Some(local) = self.bound_lambda(part) else {
            return self.expr(part);
        };
        self.read_local(local, self.tree[self.tree.bare(part)].span);
        let lambda = &self.lambdas[&local];
        let (written, scope) = (lambda.lambda, lambda.scope.clone());
        let outer = std::mem::replace(&mut self.locals, scope);
        let mut resolved = self.expr(written);
        self.locals = outer;
        if let Ok(resolved) = &mut resolved {
            resolved.span = self.tree[part].span;
        }
        resolved
    }

    /// `f(a, b)`, where `f` is bound to `|x, y| body`, is the block
    /// `(x = a; y = b; body)`, its body resolved where `f` was bound. A body
    /// that may return early is passed as a lambda instead, `_call(f, a, b)`,
    /// since its `return` would leave the whole clause from a block.
    pub(super) fn bound_lambda_call(
        &mut self,
        local: h::LocalId,
        head: s::ExprId,
        arguments: s::Run<s::ExprId>,
    ) -> Result<h::ExprKind, PassError> {
        let tree = self.tree;
        self.read_local(local, tree[tree.bare(head)].span);
        let lambda = &self.lambdas[&local];
        let (written, scope) = (lambda.lambda, lambda.scope.clone());
        let s::ExprKind::Lambda(parameters, body) = tree[written].kind else {
            unreachable!("a bound lambda is a lambda")
        };
        if parameters.len() != arguments.len() {
            return Err(error(
                self.module,
                tree[head].span,
                NameError::LambdaArity {
                    name: tree[head].span.text(self.source).to_owned(),
                    parameters: parameters.len(),
                    arguments: arguments.len(),
                },
            ));
        }
        if self.returns_early(body) {
            let mut passed = vec![self.argument(head)?];
            passed.extend(self.parts(tree[arguments].iter().copied())?);
            let caller = self.caller(arguments.len());
            let caller = self
                .sites
                .expr(tree[head].span, h::ExprKind::Global(caller));
            return Ok(h::ExprKind::Call(Box::new(caller), passed));
        }
        let values = self.parts(tree[arguments].iter().copied())?;
        let outer = std::mem::replace(&mut self.locals, scope);
        let resolved = tree[parameters]
            .iter()
            .map(|&parameter| self.total_pattern(parameter))
            .collect::<Result<Vec<_>, _>>()
            .and_then(|patterns| Ok((patterns, self.expr(body)?)));
        self.locals = outer;
        let (patterns, result) = resolved?;
        let mut bindings = Vec::with_capacity(patterns.len());
        for ((pattern, &parameter), value) in
            patterns.into_iter().zip(&tree[parameters]).zip(values)
        {
            let pattern_span = tree[parameter].span();
            let mut wholes = Vec::new();
            bindings.push(h::Binding {
                pattern: named_wholes(pattern, &mut wholes),
                pattern_span,
                value,
            });
            // A line's pattern cannot name its whole, so a parameter's
            // `whole is P` binds the whole, then unpacks it on a line of its
            // own, as a clause's parameter does.
            while let Some((whole, inner)) = wholes.pop() {
                let read = self.sites.expr(pattern_span, h::ExprKind::Local(whole));
                bindings.push(h::Binding {
                    pattern: named_wholes(inner, &mut wholes),
                    pattern_span,
                    value: read,
                });
            }
        }
        Ok(h::ExprKind::Block(Box::new(h::Body { bindings, result })))
    }

    /// Whether a `return` or a `?` leaves `body` itself, not a lambda in it.
    fn returns_early(&self, body: s::ExprId) -> bool {
        let tree = self.tree;
        let mut pending = vec![body];
        while let Some(expression) = pending.pop() {
            match tree[expression].kind {
                s::ExprKind::Return(_) | s::ExprKind::Try(_) => return true,
                s::ExprKind::Lambda(..) | s::ExprKind::Section(_) => continue,
                _ => {}
            }
            let _ = tree.try_for_each_child(expression, |child| {
                pending.push(child);
                Ok::<(), ()>(())
            });
        }
        false
    }

    /// The module's function that calls its first argument with the others.
    fn caller(&mut self, arguments: usize) -> Symbol {
        let namespace = self.modules[self.module.index()].namespace;
        let symbols = &mut *self.symbols;
        *self.callers.entry(arguments).or_insert_with(|| {
            // The space keeps the name apart from any a program can write.
            let name = format!("{}$$_call {arguments}", symbols.text(namespace));
            symbols.intern(&name)
        })
    }

    /// The local a bare name reads, where a lambda is bound to it.
    pub(super) fn bound_lambda(&self, expression: s::ExprId) -> Option<h::LocalId> {
        let s::ExprKind::Name(name) = self.tree[self.tree.bare(expression)].kind else {
            return None;
        };
        let spelling = self.symbols.find(name.text(self.source))?;
        let local = *self.locals.get(&spelling)?;
        self.lambdas.contains_key(&local).then_some(local)
    }

    /// A call of a name without `!` runs no effect, so neither may the lambda
    /// bound to it.
    fn no_effects(&self, pattern: s::PatternId, lambda: s::ExprId) -> Result<(), PassError> {
        if self.scope.is_recorded() {
            return Ok(());
        }
        let tree = self.tree;
        if self.effect_in(lambda).is_none() {
            return Ok(());
        }
        let name = tree[pattern].span().text(self.source).to_owned();
        Err(error(
            self.module,
            tree[pattern].span(),
            NameError::EffectfulBoundLambda { name },
        ))
    }
}

/// `pattern` with each `whole is P` in it binding only the whole, and each
/// `P` left to unpack that whole on a line of its own.
fn named_wholes(pattern: h::Pattern, wholes: &mut Vec<(h::LocalId, h::Pattern)>) -> h::Pattern {
    let mut each = |patterns: Vec<h::Pattern>| -> Vec<h::Pattern> {
        patterns
            .into_iter()
            .map(|pattern| named_wholes(pattern, wholes))
            .collect()
    };
    match pattern {
        h::Pattern::As(whole, inner) => {
            wholes.push((whole, *inner));
            h::Pattern::Bind(whole)
        }
        h::Pattern::Constructor(name, parts) => h::Pattern::Constructor(name, each(parts)),
        h::Pattern::Tag(name, parts) => h::Pattern::Tag(name, each(parts)),
        h::Pattern::Tuple(parts) => h::Pattern::Tuple(each(parts)),
        h::Pattern::Record(fields, open) => h::Pattern::Record(
            fields
                .into_iter()
                .map(|(name, part)| (name, named_wholes(part, wholes)))
                .collect(),
            open,
        ),
        other => other,
    }
}
