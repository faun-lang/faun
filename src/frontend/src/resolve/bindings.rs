use crate::diagnostic::ModuleSite;

use super::{
    Again, Alone, Alternatives, BlockNumber, ClauseResolver, HashMap, HashSet, HiddenPlace, Line,
    ModuleSyntax, NameError, PassError, PatternAlternatives, Symbol, UnusedBinding, Warning,
    WrittenBinding, equalities, error, h, names_bound, prepend_equalities, s,
};

impl ClauseResolver<'_> {
    /// Records that the names bound since `before` go out of scope, and that
    /// `place` bound them.
    ///
    /// If a test may have failed, its names are also marked as untested. Using
    /// one is then an error, even if a definition has the same name.
    pub(super) fn hide(&mut self, before: &HashMap<Symbol, h::LocalId>, place: HiddenPlace) {
        for name in self.bound_since(before).into_keys() {
            self.hidden.insert(name, place);
            self.tested.push(name);
            if matches!(place, HiddenPlace::Test | HiddenPlace::Alternative) {
                self.untested.insert(name);
            }
        }
    }

    /// Records that a line only tests `pattern` and does nothing with the
    /// result. The names that it bound start at `first` in `tested`.
    fn tested_on_line(&mut self, pattern: s::PatternId, first: usize) {
        let place = match self.tree[self.tree.bare_pattern(pattern)] {
            s::Pattern::Bind(_) => HiddenPlace::LineOfName,
            _ => HiddenPlace::Line,
        };
        for name in &self.tested[first..] {
            self.hidden.insert(*name, place);
        }
    }

    /// Returns whether `name` was bound by a test that may have failed, and
    /// hasn't been bound again since.
    pub(super) fn is_untested(&self, name: Symbol) -> bool {
        self.untested.contains(&name) && !self.locals.contains_key(&name)
    }

    /// Resolves `part` without letting its tests affect the code after it. That
    /// code can use a name even if a test in `part` bound the same one.
    pub(super) fn apart<T>(&mut self, part: impl FnOnce(&mut Self) -> T) -> T {
        let untested = self.untested.clone();
        let resolved = part(self);
        self.untested = untested;
        resolved
    }

    fn bound_since(&self, before: &HashMap<Symbol, h::LocalId>) -> HashMap<Symbol, h::LocalId> {
        self.locals
            .iter()
            .filter(|(name, local)| before.get(*name) != Some(*local))
            .map(|(&name, &local)| (name, local))
            .collect()
    }

    /// Resolves a condition. The names bound along an `&` chain stay in scope.
    /// Of the names bound in an `|`, only those that both sides bind do.
    pub(super) fn condition(&mut self, expression: s::ExprId) -> Result<h::Expr, PassError> {
        let resolved = self.resolve_condition(expression);
        self.or_hole(self.tree[expression].span, resolved)
    }

    fn resolve_condition(&mut self, id: s::ExprId) -> Result<h::Expr, PassError> {
        let tree = self.tree;
        let expression = &tree[id];
        let kind = match expression.kind {
            s::ExprKind::Paren(inner) => {
                let mut resolved = self.condition(inner)?;
                resolved.span = expression.span;
                return Ok(resolved);
            }
            // The `==name` tests of a pattern run after `&`, so only once its
            // shape matches.
            s::ExprKind::Is(tested, pattern) => {
                self.part_compared(pattern, tree[tested].span.text(self.source))?;
                let value = self.own_names(tested)?;
                let comparing = self.compared.replace(Vec::new());
                let pattern_span = tree[pattern].span();
                let pattern = self.pattern(pattern);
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
            _ => return self.own_names(id),
        };
        Ok(self.sites.expr(expression.span, kind))
    }

    /// Resolves a value inside a condition. Tests on the two sides of `|` share
    /// locals, but a name bound inside the value gets a local of its own.
    fn own_names(&mut self, value: s::ExprId) -> Result<h::Expr, PassError> {
        let shared = self.alternative.take();
        let resolved = self.expr(value);
        self.alternative = shared;
        resolved
    }

    /// Makes an arm of each branch of `arm`. The names that the pattern binds
    /// are in scope in both the guard and the body.
    pub(super) fn arm(&mut self, arm: s::Arm) -> Result<Vec<h::Arm>, PassError> {
        self.tree
            .branches(arm.results)
            .map(|branch| self.apart(|resolver| resolver.arm_branch(arm.pattern, branch)))
            .collect()
    }

    fn arm_branch(
        &mut self,
        written: s::PatternId,
        branch: s::Branch,
    ) -> Result<h::Arm, PassError> {
        self.part_compared(written, "value")?;
        let before = self.locals.clone();
        let comparing = self.compared.replace(Vec::new());
        let pattern = self.pattern(written);
        let compared = std::mem::replace(&mut self.compared, comparing).unwrap_or_default();
        let resolved = pattern.and_then(|pattern| {
            let condition = branch
                .guard
                .map(|guard| self.condition(guard))
                .transpose()?;
            let guard = prepend_equalities(compared, condition, self.sites);
            let body = self.body(branch.result, &before)?;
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

    /// Rejects a pattern that is only `==name`. In a pattern, `==` compares a
    /// part of a value. The whole value is compared with the operator `==`.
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

    /// Records a binding for the editor and for the warning about unused names.
    ///
    /// The warning covers names bound by a clause's parameters or by a line's
    /// `=`. In a test or a lambda's parameter, a name may be there only to
    /// describe the shape. A leading `_` marks a name as unused.
    pub(super) fn record_binding(&mut self, binding: WrittenBinding) {
        self.scope
            .record(|recorder| recorder.bind(binding.local, binding.span));
        let is_recorded = self.in_parameters || self.line.is_some();
        if !is_recorded || self.symbols.text(binding.name).starts_with('_') {
            return;
        }
        let first_of_line = self.line.as_ref().map_or(h::LocalId(0), |line| line.first);
        let earlier = (self.bound.iter_mut().rev())
            .take_while(|other| other.local >= first_of_line)
            .find(|other| other.local == binding.local);
        match earlier {
            Some(earlier) => earlier.kind = UnusedBinding::InAlternatives,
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

    /// Warns of a line such as `x = x`. The binding is then removed, so that it
    /// isn't reported as unused as well.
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
        let mut unused = std::mem::take(&mut self.bound);
        unused.retain(|binding| !self.read.contains(&binding.local));
        if unused.is_empty() {
            return;
        }
        let in_braces = self.names_in_braces(body);
        for binding in unused {
            let at = ModuleSite {
                module: self.module,
                span: binding.span,
            };
            let name = self.symbols.text(binding.name).to_owned();
            let kind = if in_braces.contains(&binding.name) {
                UnusedBinding::InBraces
            } else {
                binding.kind
            };
            self.warnings.add(at, Warning::UnusedBinding { name, kind });
        }
    }

    /// Returns the clause's parameters that neither its guard nor its body
    /// reads.
    pub(super) fn unread_parameters(
        &self,
        mut parameters: Vec<WrittenBinding>,
        body: s::ExprId,
    ) -> Vec<WrittenBinding> {
        parameters.retain(|parameter| !self.read.contains(&parameter.local));
        if parameters.is_empty() {
            return parameters;
        }
        let in_braces = self.names_in_braces(body);
        for parameter in &mut parameters {
            if in_braces.contains(&parameter.name) {
                parameter.kind = UnusedBinding::InBraces;
            }
        }
        parameters
    }

    /// Returns each `name` that a string in `body` contains as `{name}`.
    /// Without a `$` in front, that is only text.
    fn names_in_braces(&self, body: s::ExprId) -> HashSet<Symbol> {
        let mut names = HashSet::default();
        self.find(body, |expression| {
            if let s::ExprKind::String(parts) = self.tree[expression].kind {
                for part in &self.tree[parts] {
                    if let s::StringPart::Text(span) = part {
                        let opened = span.text(self.source).split('{').skip(1);
                        names.extend(
                            opened.filter_map(|text| self.symbols.find(text.split_once('}')?.0)),
                        );
                    }
                }
            }
            None::<()>
        });
        names
    }

    pub(super) const fn fresh_local(&mut self) -> h::LocalId {
        let local = h::LocalId(self.next_local);
        self.next_local = self
            .next_local
            .checked_add(1)
            .expect("fewer than 2^32 locals");
        local
    }

    /// Resolves the parts of an expression in order, such as the arguments of a
    /// call. A name that a test in one part binds isn't in scope in the others.
    /// A method's receiver has to come first.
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

    /// Resolves both sides of `|`. A name that both sides bind gets the same
    /// local in each. A name that only one side binds goes out of scope.
    pub(super) fn either(
        &mut self,
        left: s::ExprId,
        right: s::ExprId,
    ) -> Result<Alternatives, PassError> {
        let before = self.locals.clone();
        let untested = self.untested.clone();
        let left = self.condition(left)?;
        let first = self.bound_since(&before);
        self.hide(&before, HiddenPlace::Alternative);
        self.locals.clone_from(&before);
        let outer = self.alternative.replace(first.clone());
        let right = self.condition(right);
        self.alternative = outer;
        let right = right?;
        let second = self.bound_since(&before);
        self.hide(&before, HiddenPlace::Alternative);
        self.locals = before;
        for (name, local) in first {
            if second.get(&name) == Some(&local) {
                self.locals.insert(name, local);
                if !untested.contains(&name) {
                    self.untested.remove(&name);
                }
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

    /// Resolves the lines of a block. The lines after an early return become a
    /// branch of the `if` that replaces it.
    ///
    /// A line sees the names as they were bound above it, so binding a name
    /// again changes only the lines below. A block without a final value
    /// returns an empty record.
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
            let read_before = std::mem::take(&mut self.read);
            let tests = self.tested.len();
            let resolved = self.apart(|resolver| resolver.expr(value));
            let read = std::mem::replace(&mut self.read, read_before);
            if let (None, s::ExprKind::Is(_, tested)) = (pattern, tree[value].kind) {
                self.tested_on_line(tested, tests);
            }
            self.read.extend(read.iter().copied());
            let resolved = resolved?;
            let pattern_span = pattern.map_or(tree[value].span, |pattern| tree[pattern].span());
            let first = h::LocalId(self.next_local);
            let binds_whole =
                pattern.is_some_and(|pattern| matches!(tree[pattern], s::Pattern::Bind(_)));
            self.line = Some(Line {
                read,
                first,
                binds_whole,
            });
            let pattern = match pattern {
                Some(pattern) => {
                    self.within = Alone::Binding {
                        pattern: pattern_span,
                        value: tree[value].span,
                        is_bare: false,
                    };
                    self.binding_pattern(pattern)
                }
                // The discarded value may have any type here. It is reported
                // after the types have been checked.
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
            self.line = None;
            if let Ok(h::Pattern::Bind(local)) = pattern {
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

    /// Resolves an early return as an `if`.
    ///
    /// The names that its condition binds are in scope where the condition
    /// holds. That is the rest of the lines after `condition else return …`,
    /// and the returned value in `if condition return …`.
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
                let body = self.apart(|resolver| resolver.lines(rest, Some(span)))?;
                let whole = span.through(body.result.span);
                let block = self.sites.expr(whole, h::ExprKind::Block(Box::new(body)));
                Ok((condition, block, whole))
            });
            self.hide(&before, HiddenPlace::ElseLine);
            self.locals.clone_from(&before);
            let (condition, yes, whole) = yes?;
            let otherwise = self.apart(|resolver| resolver.expr(early_return))?;
            let kind = h::ExprKind::If(Box::new(condition), Box::new(yes), Box::new(otherwise));
            (kind, whole)
        } else {
            let returned = condition.and_then(|condition| {
                let returned = self.apart(|resolver| resolver.body(early_return, &before))?;
                Ok((condition, returned))
            });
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

    /// Resolves the body of a branch, an arm or a lambda. The names bound since
    /// `before`, by its test, pattern or parameters, belong to the body's
    /// block.
    pub(super) fn body(
        &mut self,
        body: s::ExprId,
        before: &HashMap<Symbol, h::LocalId>,
    ) -> Result<h::Expr, PassError> {
        for local in self.bound_since(before).into_values() {
            if let Some(bound) = self.bound_at.get_mut(&local) {
                bound.block = BlockNumber(self.blocks);
            }
        }
        // A body without lines still uses up a block number. Its names then
        // belong to a block without lines, where they can't be bound again.
        if !matches!(self.tree[self.tree.bare(body)].kind, s::ExprKind::Block(_)) {
            self.blocks += 1;
        }
        self.expr(body)
    }

    fn lambda_body(
        &mut self,
        body: s::ExprId,
        before: &HashMap<Symbol, h::LocalId>,
    ) -> Result<h::Expr, PassError> {
        let outer = std::mem::replace(&mut self.lambda, BlockNumber(self.blocks));
        let resolved = self.apart(|resolver| resolver.body(body, before));
        self.lambda = outer;
        resolved
    }

    /// Calls `resolve` for a branch of an `if`.
    pub(super) fn branch<T>(&mut self, resolve: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.branch.replace(BlockNumber(self.blocks));
        let resolved = resolve(self);
        self.branch = outer;
        resolved
    }

    /// A block written inside an expression.
    pub(super) fn block(&mut self, lines: &[s::Statement]) -> Result<h::Body, PassError> {
        let outer = std::mem::replace(&mut self.block, BlockNumber(self.blocks));
        self.blocks += 1;
        let locals = self.locals.clone();
        let body = self.apart(|resolver| resolver.lines(lines, None));
        for name in self.bound_since(&locals).into_keys() {
            self.bound_in_block.insert(name);
        }
        self.locals = locals;
        self.block = outer;
        body
    }

    /// Returns why the pattern can't bind the name of `earlier` again, or
    /// `None` if it can.
    ///
    /// A line such as `n = n + 1` can. It has to be in the block that `n`
    /// belongs to, and its value has to read the earlier `n`.
    pub(super) fn refused_again(&self, earlier: h::LocalId) -> Option<Again> {
        let line = self.line.as_ref();
        let Some(line) = line.filter(|line| earlier < line.first) else {
            let can_compare =
                self.compared.is_some() && self.alternatives == PatternAlternatives::Outside;
            return Some(Again::InPattern { can_compare });
        };
        let block = self.bound_at[&earlier].block;
        if block < self.lambda {
            Some(Again::InLambda)
        } else if block != self.block {
            Some(if line.binds_whole && self.branch == Some(self.block) {
                Again::InBranch
            } else {
                Again::InBlock
            })
        } else if !line.read.contains(&earlier) {
            Some(Again::Unread)
        } else {
            None
        }
    }

    pub(super) fn lambda(
        &mut self,
        parameters: impl FnOnce(&mut Self) -> Result<Vec<h::Pattern>, PassError>,
        body: s::ExprId,
    ) -> Result<h::ExprKind, PassError> {
        let before = self.locals.clone();
        let patterns = parameters(self);
        let bound = self.bound_since(&before);
        self.mark_effects(&bound);
        let body = patterns.and_then(|patterns| Ok((patterns, self.lambda_body(body, &before)?)));
        self.locals = before;
        let (patterns, body) = body?;
        Ok(h::ExprKind::Lambda(patterns, Box::new(body)))
    }

    /// Resolves the alternatives of a pattern. All of them must bind the same
    /// names, and a name has the same local in each.
    pub(super) fn alternatives(
        &mut self,
        span: s::Span,
        alternatives: &[s::PatternId],
    ) -> Result<h::Pattern, PassError> {
        let before = self.locals.clone();
        // A `==name` test guards the whole clause, so it can't belong to only
        // one alternative.
        let choosing = std::mem::replace(&mut self.alternatives, PatternAlternatives::Inside);
        let first = self.pattern(alternatives[0])?;
        let bound = self.bound_since(&before);
        let outer = self.alternative.replace(bound.clone());
        let mut resolved = vec![first];
        for &alternative in &alternatives[1..] {
            let after_first = std::mem::replace(&mut self.locals, before.clone());
            let pattern = self.pattern(alternative)?;
            let these = self.bound_since(&before);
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

    /// Suggests parentheses for `turn is 'L' | 'R'`, which is parsed as
    /// `(turn is 'L') | 'R'`.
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
}
