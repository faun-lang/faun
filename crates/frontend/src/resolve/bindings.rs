use super::{
    Advised, Alternatives, BindingContext, ClauseResolver, HashMap, HashSet, ModuleSyntax,
    PassError, PatternAlternatives, PatternContext, Rebinding, RebindingScope, Symbol, equalities,
    error, h, names_bound, prepend_equalities, s,
};

impl ClauseResolver<'_> {
    /// Mark what was bound since `before`, by a test, as out of sight from
    /// here on.
    pub(super) fn hide(&mut self, before: &HashMap<Symbol, h::LocalId>) {
        for (name, local) in &self.locals {
            if before.get(name) != Some(local) {
                self.hidden.insert(*name);
                self.tested.push(*name);
            }
        }
    }

    /// A condition whose tests bind into the current scope: those of a
    /// test, along a chain of `&` those of each part, and of an `|` the
    /// names both sides bind. Anything else binds for nothing outside it.
    pub(super) fn condition(&mut self, expression: s::ExprId) -> Result<h::Expr, PassError> {
        self.conditional += 1;
        let resolved = self.resolve_condition(expression);
        self.conditional -= 1;
        resolved
    }

    /// [`Self::condition`], within it.
    pub(super) fn resolve_condition(&mut self, id: s::ExprId) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        let expression = &tree[id];
        let kind = match expression.kind {
            // In parentheses, a condition binds as it would without them.
            s::ExprKind::Paren(inner) => {
                let mut resolved = self.resolve_condition(inner)?;
                resolved.span = expression.span;
                return Ok(resolved);
            }
            // A test, each `==name` in its pattern asked after it matches.
            s::ExprKind::Is(tested, pattern) => {
                self.part_compared(pattern, tree[tested].span.text(self.source))?;
                let value = self.expr(tested)?;
                let outer = std::mem::replace(&mut self.pattern_context, PatternContext::Match);
                let comparing = self.compared.replace(Vec::new());
                self.shadowing = Some(HashSet::default());
                let pattern = self.pattern(pattern);
                self.shadowing = None;
                self.pattern_context = outer;
                let compared = std::mem::replace(&mut self.compared, comparing);
                let tested = h::ExprKind::Is(Box::new(value), pattern?);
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

    /// One arm: what its pattern binds, as a test's does, seen by its guard
    /// and its body, and nowhere after the arm.
    pub(super) fn arm(&mut self, arm: s::Arm) -> Result<h::Arm, PassError> {
        self.part_compared(arm.pattern, "value")?;
        let before = self.locals.clone();
        let outer = std::mem::replace(&mut self.pattern_context, PatternContext::Match);
        let comparing = self.compared.replace(Vec::new());
        self.shadowing = Some(HashSet::default());
        let pattern = self.pattern(arm.pattern);
        self.shadowing = None;
        self.pattern_context = outer;
        let compared = std::mem::replace(&mut self.compared, comparing).unwrap_or_default();
        let resolved = pattern.and_then(|pattern| {
            let written = arm.guard.map(|guard| self.condition(guard)).transpose()?;
            let guard = prepend_equalities(compared, written, self.sites);
            self.nested += 1;
            let body = self.expr(arm.body);
            self.nested -= 1;
            let body = body?;
            Ok(h::Arm {
                pattern,
                guard,
                body,
            })
        });
        self.hide(&before);
        self.locals = before;
        resolved
    }

    /// Refuse `==name` as a test's or an arm's whole pattern: it compares a
    /// part, and the whole value is compared with `==` between values.
    pub(super) fn part_compared(
        &self,
        pattern: s::PatternId,
        value: &str,
    ) -> Result<(), PassError> {
        let s::Pattern::Equal { span, name } = self.tree[self.tree.bare_pattern(pattern)] else {
            return Ok(());
        };
        let shown = name.text(self.source);
        Err(error(
            self.module,
            span,
            format!("`=={shown}` compares a part of a pattern, not the whole value"),
        )
        .help(format!(
            "to compare the whole value, write `==` between values: `{value} == {shown}`"
        )))
    }

    /// `name = …` where `name` is in scope: a new local the name is on the
    /// lines below, to the end of its block, at whatever type it is given.
    pub(super) fn assign(
        &mut self,
        name: s::Name,
        spelling: Symbol,
    ) -> Result<h::Pattern, PassError> {
        let shown = name.text(self.source);
        if self.conditional > 0 {
            return Err(error(
                self.module,
                name.0,
                format!("this assignment to `{shown}` might not execute"),
            )
            .label("in a condition, or the right of `&` or `|`")
            .help("assign it on a line of its own, before or after"));
        }
        self.rebind(name, spelling)
    }

    /// `name` in a pattern where it is in scope, a binding's or a test's: a
    /// new local the name is from here on, where the pattern matched, to the
    /// end of its block.
    pub(super) fn rebind(
        &mut self,
        name: s::Name,
        spelling: Symbol,
    ) -> Result<h::Pattern, PassError> {
        let shown = name.text(self.source);
        if let Some(bound) = self.shadowing.as_mut()
            && !bound.insert(spelling)
        {
            return Err(error(
                self.module,
                name.0,
                format!("local `{shown}` is bound more than once"),
            ));
        }
        let local = self.fresh_local();
        self.locals.insert(spelling, local);
        if self.binding_context == BindingContext::Binding {
            self.rebound.push(Rebinding {
                local,
                span: name.0,
                name: spelling,
                scope: if self.nested > 0 {
                    RebindingScope::Nested
                } else {
                    RebindingScope::Clause
                },
            });
        }
        Ok(h::Pattern::Bind(local))
    }

    /// Refuse a binding that bound a name again and that nothing read: the
    /// name is seen only to the end of its block, so a branch's binding of
    /// one is gone after the branch.
    pub(super) fn all_read(&self) -> Result<(), PassError> {
        let Some(&Rebinding {
            span, name, scope, ..
        }) = self
            .rebound
            .iter()
            .find(|binding| !self.read.contains(&binding.local))
        else {
            return Ok(());
        };
        let shown = self.symbols.text(name);
        let help = if scope == RebindingScope::Nested {
            format!(
                "bind the branch result to keep the updated value: `{shown} = if … then … else {shown}`"
            )
        } else {
            "read what it binds, or leave the binding out".to_owned()
        };
        Err(error(
            self.module,
            span,
            format!("`{shown}` is bound again here and nothing reads it"),
        )
        .label("bound for nothing")
        .help(help))
    }

    pub(super) const fn fresh_local(&mut self) -> h::LocalId {
        let local = h::LocalId(self.next_local);
        self.next_local = self
            .next_local
            .checked_add(1)
            .expect("fewer than 2^32 locals");
        local
    }

    /// A call's parts in order, a method's receiver first. What a test in
    /// one binds is seen by none of the others, and a use there of a name
    /// it hid is told that a call's arguments are no `&`.
    pub(super) fn parts(
        &mut self,
        parts: impl IntoIterator<Item = s::ExprId>,
    ) -> Result<Vec<h::Expr>, PassError> {
        let outer = self.hidden_in_arguments.len();
        let mut resolved = Vec::new();
        let mut read = Ok(());
        for part in parts {
            let mark = self.tested.len();
            match self.expr(part) {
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

    /// The two sides of an `|`, the right binding as the same locals the
    /// names the left bound. A name both bind is seen past the `|`, where
    /// one side or the other held; one only a side binds is hidden.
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
                self.hidden.insert(*name);
                self.tested.push(*name);
            }
        }
        Ok(Alternatives { left, right })
    }

    /// A clause's body: a block's lines, or one expression, its answer.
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

    /// A block's lines: those before its first leaving line bindings in
    /// order, then that line holding the lines after it, or else the last
    /// line, its answer where it is a value. Each binding's value reads the
    /// names as they were, and what follows reads the ones it binds, a name
    /// it rebinds shadowing the one before to the block's end. A value on
    /// a line of its own binds `_`, or `{}` where it goes on with nothing;
    /// lines ending in no value answer `{}`, written at the last line, or
    /// at `nothing`'s span where there are no lines at all.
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
            let resolved = self.expr(value)?;
            self.shadowing = Some(HashSet::default());
            self.binding_context = BindingContext::Binding;
            let pattern = match pattern {
                Some(pattern) => self.total_pattern(pattern),
                None if tree.is_unit_valued(value) => self.pattern_written(&s::Pattern::Record {
                    span: tree[value].span,
                    fields: s::Run::empty(),
                    open: false,
                }),
                None => self.pattern_written(&s::Pattern::Wild(tree[value].span)),
            };
            self.binding_context = BindingContext::Outside;
            self.shadowing = None;
            bindings.push(h::Binding {
                pattern: pattern?,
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
                // The whole of the line it answers after, a binding's
                // pattern too, where a mismatch is told.
                let span = match lines.last() {
                    Some(&s::Statement::Binding { pattern, value }) => {
                        tree[pattern].span().through(tree[value].span)
                    }
                    _ => nothing.unwrap_or_default(),
                };
                h::Expr {
                    site: self.sites.fresh(),
                    span,
                    kind: h::ExprKind::Record(Vec::new()),
                }
            }
        };
        Ok(h::Body { bindings, result })
    }

    /// A leaving line, holding `rest`, the lines after it: an `if`. An
    /// `else` line's lines go on where its condition holds, seeing what it
    /// bound, and its leave where it fails; an `if` line's leave, seeing
    /// what its condition bound, where it holds, and its lines where it
    /// fails. It is written from the line to the answer of the lines after
    /// it, or the line alone where none come after.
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
            self.hide(&before);
            self.locals.clone_from(&before);
            let (condition, yes, whole) = yes?;
            let otherwise = self.expr(early_return)?;
            let kind = h::ExprKind::If(Box::new(condition), Box::new(yes), Box::new(otherwise));
            (kind, whole)
        } else {
            let returned =
                condition.and_then(|condition| Ok((condition, self.expr(early_return)?)));
            self.hide(&before);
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

    /// A lambda of the parameters `parameters` resolves, which are its own
    /// names, shadowing any around it of the same spelling, and `body`.
    pub(super) fn lambda(
        &mut self,
        parameters: impl FnOnce(&mut Self) -> Result<Vec<h::Pattern>, PassError>,
        body: s::ExprId,
    ) -> Result<h::ExprKind, PassError> {
        let saved = std::mem::take(&mut self.locals);
        let patterns = parameters(self);
        let bound = std::mem::replace(&mut self.locals, saved.clone());
        self.locals.extend(bound);
        self.nested += 1;
        let body = patterns.and_then(|patterns| Ok((patterns, self.expr(body)?)));
        self.nested -= 1;
        self.locals = saved;
        let (patterns, body) = body?;
        Ok(h::ExprKind::Lambda(patterns, Box::new(body)))
    }

    /// Either alternative, each binding the same names, which are the same
    /// locals in every one of them.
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
        // A name bound twice, or `==name`, asks an equality of the whole
        // clause, which an alternative not holding it could not answer.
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
                let message =
                    format!("`{name}` is bound by some alternatives of this `|` and not others");
                if let Some(error) = self.unbracketed(alternatives, name, &message) {
                    return Err(error);
                }
                return Err(error(self.module, span, message));
            }
            self.locals = after_first;
            resolved.push(pattern);
        }
        self.alternative = outer;
        self.alternatives = choosing;
        Ok(h::Pattern::Or(resolved))
    }

    /// Where one of `alternatives` binds `name` to a pattern, `name is P`,
    /// and the others bind just what `P` does, they were meant inside it:
    /// `turn is 'L' | 'R'` is `(turn is 'L') | 'R'`, as `is` binds tighter
    /// than `|`. The refusal points there, and shows the brackets.
    pub(super) fn unbracketed(
        &self,
        alternatives: &[s::PatternId],
        name: &str,
        message: &str,
    ) -> Option<PassError> {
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
        let bracketed: Vec<String> = alternatives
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
        Some(
            error(self.module, span, message)
                .label(format!("this binds `{name}` to `{}` alone", shown(inner)))
                .help(format!(
                    "to bind `{name}` to any of them, bracket the alternatives: `{name} is ({})`",
                    bracketed.join(" | ")
                )),
        )
    }
}
