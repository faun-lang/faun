//! Parses `if`, the guards of a clause, and the arms after an `is`.

use super::{Parsed, Parser, finish};
use crate::ast::{Arm, ExprId, ExprKind, Guarded, Name, Pattern, Results, Span, Statement};
use crate::error::SyntaxError;
use crate::lex::{Kind, Token};
use crate::nearby::is_short;
use crate::placement;
use faun_diagnostics::syntax::conditions::{self, Case, NestedIf, OnlyBranch};

impl Parser<'_> {
    pub(super) fn if_(&mut self) -> Parsed<ExprId> {
        let keyword = self.bump();
        let condition = self.condition()?;
        self.if_after(keyword, condition)
    }

    pub(super) fn if_after(&mut self, keyword: Token, condition: ExprId) -> Parsed<ExprId> {
        self.choice_from(keyword, keyword, condition)
    }

    /// Parses an `if` from its `then`. For the second condition of
    /// `if a then 1 if b then 2 else 3`, `first` is the `if` before `a` and
    /// `keyword` is the one before `b`. The second `if` is stored as the `else` of
    /// the first.
    fn choice_from(&mut self, first: Token, keyword: Token, condition: ExprId) -> Parsed<ExprId> {
        // In `if a then 1 if b return c`, the second `if` is a new line of the
        // block, and the first has no `else`.
        if first != keyword && self.peek() == Kind::KwReturn {
            return Err(SyntaxError::new(
                first.span(),
                conditions::if_needs_else_before_return(OnlyBranch::Value, None),
            ));
        }
        let is_body = self
            .token_before(first)
            .is_some_and(|before| before.kind == Kind::Arrow);
        let case = if is_body { Case::Body } else { Case::Value };
        let yes = self.guarded_result(case)?;
        if let Some(next) = self.eat(Kind::KwIf) {
            let next_condition = self.condition()?;
            let no = self.nested(|parser| parser.choice_from(first, next, next_condition))?;
            return Ok(self.choice(keyword, condition, yes, no));
        }
        let next = self.peek();
        if next != Kind::KwElse
            && (next.is_closing() || matches!(next, Kind::Eof | Kind::Comma) || self.breaks_line())
        {
            self.note("`else`");
            let foreign = self.unexpected().known_mistake();
            return Err(foreign.unwrap_or_else(|| self.if_without_else(first, condition, yes)));
        }
        if next == Kind::Eq
            && let Some(error) = self.binding_in_branch(first, condition, yes)
        {
            return Err(error);
        }
        let otherwise = self.expect(Kind::KwElse, "`else`")?;
        let no = self.last_result(otherwise, case)?;
        Ok(self.choice(keyword, condition, yes, no))
    }

    fn choice(&mut self, keyword: Token, condition: ExprId, yes: ExprId, no: ExprId) -> ExprId {
        let span = keyword.span().through(self.tree[no].span);
        self.add(span, ExprKind::If { condition, yes, no })
    }

    /// Returns the error for `if a then name = b`.
    fn binding_in_branch(
        &self,
        first: Token,
        condition: ExprId,
        yes: ExprId,
    ) -> Option<SyntaxError> {
        let ExprKind::Name(name) = self.tree[yes].kind else {
            return None;
        };
        let value = self.unexpected().value_after(self.at);
        Some(self.name_bound_in_branch(first, condition, name, value.as_deref()))
    }

    /// Returns the name and value of a block with one line, `(name = value)`.
    fn only_binding(&self, block: ExprId) -> Option<(Name, Span)> {
        let ExprKind::Block(lines) = self.tree[block].kind else {
            return None;
        };
        let [Statement::Binding { pattern, value }] = self.tree[lines] else {
            return None;
        };
        match self.tree[pattern] {
            Pattern::Bind(name) => Some((name, self.tree[value].span)),
            _ => None,
        }
    }

    fn name_bound_in_branch(
        &self,
        first: Token,
        condition: ExprId,
        name: Name,
        value: Option<&str>,
    ) -> SyntaxError {
        let name = name.text(self.source);
        let written = self
            .short(self.tree[condition].span)
            .zip(value)
            .map(|(condition, value)| format!("{name} = if {condition} then {value} else {name}"))
            .filter(|written| is_short(written));
        SyntaxError::new(
            first.span(),
            conditions::if_binds_name(name, written.as_deref()),
        )
    }

    /// Returns the error for `if a then 1` with no `else`. `yes` is the result
    /// after the last `then`.
    fn if_without_else(&self, first: Token, condition: ExprId, yes: ExprId) -> SyntaxError {
        if let Some((name, value)) = self.only_binding(yes) {
            return self.name_bound_in_branch(first, condition, name, self.short(value));
        }
        let is_bound = self
            .token_before(first)
            .is_some_and(|before| before.kind == Kind::Eq);
        let branch = if !is_bound && self.tree.is_unit_branch(yes, self.source) {
            OnlyBranch::Effect
        } else {
            OnlyBranch::Value
        };
        let written = self.short(first.span().through(self.tree[yes].span));
        let has_line_below =
            self.breaks_line() && !self.peek().is_closing() && self.peek() != Kind::Eof;
        if branch == OnlyBranch::Value && first.begins_line(self.source) && has_line_below {
            let early = self
                .short(self.tree[condition].span)
                .zip(self.short(self.tree[yes].span))
                .map(|(condition, value)| format!("if {condition} return {value}"));
            return SyntaxError::new(
                first.span(),
                conditions::if_needs_else_or_return(written, early.as_deref()),
            );
        }
        SyntaxError::new(first.span(), conditions::if_needs_else(branch, written))
    }

    fn token_before(&self, token: Token) -> Option<Token> {
        let at = self
            .tokens
            .partition_point(|other| other.start < token.start);
        Some(self.tokens[at.checked_sub(1)?])
    }

    /// Parses the guards of `f(x) if a then 1 if b then 2 else 3`, or of an arm.
    pub(super) fn guards(&mut self, case: Case) -> Parsed<Results> {
        let mark = self.stacks.guarded.len();
        while self.eat(Kind::KwIf).is_some() {
            let condition = self.condition()?;
            let result = self.guarded_result(case)?;
            self.stacks.guarded.push(Guarded { condition, result });
        }
        let otherwise = if let Some(keyword) = self.eat(Kind::KwElse) {
            Some(self.last_result(keyword, case)?)
        } else {
            self.note("`else`");
            None
        };
        Ok(Results {
            guarded: finish(&mut self.tree, &mut self.stacks.guarded, mark),
            otherwise,
        })
    }

    pub(super) fn condition(&mut self) -> Parsed<ExprId> {
        self.not_if(NestedIf::Operand)?;
        self.expr()
    }

    fn guarded_result(&mut self, case: Case) -> Parsed<ExprId> {
        match self.peek() {
            Kind::KwReturn => {
                let written = self.unexpected().early_return_here();
                Err(self.here(conditions::condition_with_return(case, written)))
            }
            Kind::Arrow => {
                let written = self.unexpected().condition_with_then();
                Err(self.here(conditions::condition_with_arrow(written.as_deref())))
            }
            _ => {
                self.expect(Kind::KwThen, "`then`")?;
                self.not_if(NestedIf::AfterThen)?;
                self.expr()
            }
        }
    }

    fn last_result(&mut self, otherwise: Token, case: Case) -> Parsed<ExprId> {
        match self.peek() {
            Kind::KwReturn => {
                let written = self.unexpected().early_return_of_else();
                Err(self.here(conditions::else_with_return(case, written.as_deref())))
            }
            Kind::KwIf => Err(SyntaxError::new(
                otherwise.span().through(self.current.span()),
                conditions::if_after_else(),
            )),
            _ => self.expr(),
        }
    }

    /// Rejects an `if` that needs parentheses. After `if a then if b then 1`, an
    /// `if c then 2` could continue either one.
    pub(super) fn not_if(&mut self, place: NestedIf) -> Parsed<()> {
        if self.peek() != Kind::KwIf {
            return Ok(());
        }
        Err(self.misplaced_if(place))
    }

    /// Returns the error for an `if` that needs parentheses. Parses all of it, to
    /// show it in the error.
    pub(super) fn misplaced_if(&mut self, place: NestedIf) -> SyntaxError {
        let keyword = self.current.span();
        let whole = self.nested(Self::if_).ok();
        let place = match whole.map(|whole| self.tree[whole].kind) {
            Some(ExprKind::If { condition, .. })
                if place == NestedIf::AfterArmThen
                    && placement::takes_step(&self.tree, condition, self.source) =>
            {
                NestedIf::AfterArmThenWithStep
            }
            _ => place,
        };
        let written = whole
            .map(|whole| self.tree[whole].span.text(self.source))
            .filter(|written| is_short(written));
        SyntaxError::new(keyword, conditions::if_needs_parentheses(place, written))
    }

    pub(super) fn arms(&mut self, open: Token, first: ExprId) -> Parsed<ExprId> {
        let mark = self.stacks.arms.len();
        let arm = self.arm(first)?;
        self.stacks.arms.push(arm);
        while self.begins_next_line() {
            if self.peek() == Kind::KwIf {
                return Err(self.here(conditions::arm_needs_pattern()));
            }
            if self.peek() == Kind::KwElse {
                let result = self.unexpected().value_after(self.at);
                return Err(self.here(conditions::else_as_arm(result.as_deref())));
            }
            let pattern = self.expr()?;
            let arm = self.arm(pattern)?;
            self.stacks.arms.push(arm);
        }
        self.note("a new line");
        let close = self.expect(Kind::RParen, "`)`")?;
        let arms = finish(&mut self.tree, &mut self.stacks.arms, mark);
        Ok(self.add(open.span().through(close.span()), ExprKind::Arms(arms)))
    }

    fn arm(&mut self, written: ExprId) -> Parsed<Arm> {
        let results = match self.peek() {
            Kind::KwIf => self.guards(Case::Arm)?,
            Kind::KwReturn => Results::unguarded(self.return_expr()?),
            Kind::Arrow => return Err(self.unexpected().arm_without_then()),
            Kind::KwThen if self.tokens[self.at + 1].kind == Kind::KwIf => {
                self.bump();
                return Err(self.misplaced_if(NestedIf::AfterArmThen));
            }
            _ => {
                self.note("`if`");
                Results::unguarded(self.guarded_result(Case::Arm)?)
            }
        };
        let pattern = self.patterns().pattern(written)?;
        Ok(Arm { pattern, results })
    }
}
