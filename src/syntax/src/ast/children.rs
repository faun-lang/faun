//! Finds what is directly inside an expression or a pattern.

use super::{Branch, ExprId, ExprKind, Pattern, PatternId, Results, StringPart, Tree};

impl Tree {
    /// The branches in the order they are tried.
    pub fn branches(&self, results: Results) -> impl Iterator<Item = Branch> {
        let guarded = self[results.guarded].iter().map(|guarded| Branch {
            guard: Some(guarded.condition),
            result: guarded.result,
        });
        let otherwise = results.otherwise.map(|result| Branch {
            guard: None,
            result,
        });
        guarded.chain(otherwise)
    }

    /// Visits each expression directly inside `id`, in the order written.
    ///
    /// A walk matches the forms it cares about and passes the rest to this.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per expression form, so a new form must say what is inside it"
    )]
    ///
    /// # Errors
    ///
    /// Returns the first error `visit` returns.
    pub fn try_for_each_child<E>(
        &self,
        id: ExprId,
        mut visit: impl FnMut(ExprId) -> Result<(), E>,
    ) -> Result<(), E> {
        match self[id].kind {
            ExprKind::Name(_)
            | ExprKind::Number(_)
            | ExprKind::Wild
            | ExprKind::Equal(_)
            | ExprKind::Range { .. } => Ok(()),
            ExprKind::String(parts) => self[parts].iter().try_for_each(|part| match *part {
                StringPart::Text(_) => Ok(()),
                StringPart::Interpolation(inner) => visit(inner),
            }),
            ExprKind::List(elements, rest) => self[elements]
                .iter()
                .copied()
                .chain(rest)
                .try_for_each(visit),
            ExprKind::Ending(front, last) => {
                visit(front)?;
                self[last].iter().copied().try_for_each(visit)
            }
            ExprKind::Record(fields) => {
                self[fields].iter().try_for_each(|field| visit(field.value))
            }
            ExprKind::Update(fields, base) => {
                self[fields]
                    .iter()
                    .try_for_each(|field| visit(field.value))?;
                visit(base)
            }
            ExprKind::Tuple(members) => self[members].iter().copied().try_for_each(visit),
            ExprKind::Lambda(_, inner)
            | ExprKind::Paren(inner)
            | ExprKind::Section(inner)
            | ExprKind::Member(inner, _)
            | ExprKind::Unary(_, inner)
            | ExprKind::Try(inner)
            | ExprKind::Return(inner)
            | ExprKind::Is(inner, _)
            | ExprKind::Spread(inner) => visit(inner),
            ExprKind::Call(head, arguments)
            | ExprKind::Method {
                receiver: head,
                arguments,
                ..
            } => {
                visit(head)?;
                self[arguments].iter().copied().try_for_each(visit)
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Build {
                function: left,
                record: right,
            } => {
                visit(left)?;
                visit(right)
            }
            ExprKind::If { condition, yes, no } => {
                visit(condition)?;
                visit(yes)?;
                visit(no)
            }
            ExprKind::Match(value, arms) => {
                visit(value)?;
                self[arms]
                    .iter()
                    .flat_map(|arm| self.branches(arm.results))
                    .flat_map(Branch::exprs)
                    .try_for_each(visit)
            }
            ExprKind::Arms(arms) => self[arms]
                .iter()
                .flat_map(|arm| self.branches(arm.results))
                .flat_map(Branch::exprs)
                .try_for_each(visit),
            ExprKind::Block(lines) => self[lines]
                .iter()
                .flat_map(|line| line.exprs())
                .try_for_each(visit),
        }
    }

    pub fn for_each_child(&self, id: ExprId, mut visit: impl FnMut(ExprId)) {
        let _: Result<(), std::convert::Infallible> = self.try_for_each_child(id, |child| {
            visit(child);
            Ok(())
        });
    }

    /// Visits each pattern directly inside `id`, in the order written.
    ///
    /// # Errors
    ///
    /// Returns the first error `visit` returns.
    pub fn try_for_each_subpattern<E>(
        &self,
        id: PatternId,
        mut visit: impl FnMut(PatternId) -> Result<(), E>,
    ) -> Result<(), E> {
        match self[id] {
            Pattern::Constructor { fields: parts, .. }
            | Pattern::Tuple { members: parts, .. }
            | Pattern::Or {
                alternatives: parts,
                ..
            } => self[parts].iter().copied().try_for_each(visit),
            Pattern::List { elements, rest, .. } => self[elements]
                .iter()
                .copied()
                .chain(rest)
                .try_for_each(visit),
            Pattern::Ending { front, last, .. } => {
                visit(front)?;
                self[last].iter().copied().try_for_each(visit)
            }
            Pattern::Record { fields, .. } => self[fields]
                .iter()
                .try_for_each(|field| visit(field.pattern)),
            Pattern::As { pattern, .. } | Pattern::Paren { pattern, .. } => visit(pattern),
            Pattern::Wild(_)
            | Pattern::Equal { .. }
            | Pattern::Bind(_)
            | Pattern::Number { .. }
            | Pattern::Range { .. }
            | Pattern::String { .. } => Ok(()),
        }
    }

    pub fn for_each_subpattern(&self, id: PatternId, mut visit: impl FnMut(PatternId)) {
        let _: Result<(), std::convert::Infallible> = self.try_for_each_subpattern(id, |part| {
            visit(part);
            Ok(())
        });
    }
}
