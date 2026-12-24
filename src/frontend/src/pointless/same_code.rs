//! Whether two expressions are the same code: the same definitions, applied
//! alike to the same values. Names bound inside may be spelled differently.

use crate::hir::LocalId;
use crate::typed as t;
use crate::{Symbol, Symbols};

pub(super) fn is_same(left: &t::Expr, right: &t::Expr) -> bool {
    Comparison::default().exprs(left, right)
}

/// Whether `expression` calls or passes an effect, whose result may differ
/// each time.
pub(super) fn has_effect(expression: &t::Expr, clause: &t::Clause, symbols: &Symbols) -> bool {
    let is_effect = |name: Symbol| symbols.text(name).ends_with('!');
    let mut found = false;
    expression.for_each_within(&mut |inner| {
        found |= match &inner.kind {
            t::ExprKind::Function(name)
            | t::ExprKind::Method(
                t::Target::Direct(name) | t::Target::Bound { member: name, .. },
                _,
            ) => is_effect(*name),
            t::ExprKind::Local(local) => clause.effects.iter().any(|effect| effect.local == *local),
            _ => false,
        };
    });
    found
}

/// What a local is that neither side binds.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Free {
    /// Both sides are in one clause, where it is one value.
    #[default]
    Same,
    /// The sides are in clauses of their own, which number their locals alike.
    None,
}

#[derive(Default)]
pub(super) struct Comparison {
    /// The locals bound at the same place of each side. A clause binds a
    /// local once, so none goes out of scope.
    bound: Vec<(LocalId, LocalId)>,
    free: Free,
}

impl Comparison {
    /// Compares the code after patterns that are written once.
    pub(super) fn of_branches(left: &[t::Pattern], right: &[t::Pattern], free: Free) -> Self {
        let mut comparison = Self {
            free,
            ..Self::default()
        };
        let is_same = comparison.all_patterns(left, right);
        debug_assert!(is_same, "branches have the same patterns");
        comparison
    }

    fn locals(&self, left: LocalId, right: LocalId) -> bool {
        let mut bound = self.bound.iter();
        let paired = bound.find(|(one, other)| *one == left || *other == right);
        paired.map_or(self.free == Free::Same && left == right, |pair| {
            *pair == (left, right)
        })
    }

    fn all(&mut self, left: &[t::Expr], right: &[t::Expr]) -> bool {
        left.len() == right.len()
            && (left.iter().zip(right)).all(|(left, right)| self.exprs(left, right))
    }

    fn fields(&mut self, left: &[(Symbol, t::Expr)], right: &[(Symbol, t::Expr)]) -> bool {
        left.len() == right.len()
            && (left.iter().zip(right))
                .all(|(left, right)| left.0 == right.0 && self.exprs(&left.1, &right.1))
    }

    fn optional(&mut self, left: Option<&t::Expr>, right: Option<&t::Expr>) -> bool {
        match (left, right) {
            (None, None) => true,
            (Some(left), Some(right)) => self.exprs(left, right),
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm per expression form, so a new form must say when it is the same"
    )]
    pub(super) fn exprs(&mut self, left: &t::Expr, right: &t::Expr) -> bool {
        use t::ExprKind as Kind;
        match (&unwrapped(left).kind, &unwrapped(right).kind) {
            (Kind::Local(left), Kind::Local(right)) => self.locals(*left, *right),
            // Its result's type can select what a generic definition does.
            (Kind::Function(name), Kind::Function(other)) => name == other && left.ty == right.ty,
            (Kind::Constructor(left), Kind::Constructor(right)) => left == right,
            (Kind::Literal(left), Kind::Literal(right)) => left == right,
            (Kind::Numeral(number), Kind::Numeral(other)) => number == other && left.ty == right.ty,
            (Kind::Construct(left, fields), Kind::Construct(right, others)) => {
                left == right && self.all(fields, others)
            }
            (Kind::Tuple(left), Kind::Tuple(right)) => self.all(left, right),
            (Kind::Method(target, arguments), Kind::Method(other, others)) => {
                left.ty == right.ty && is_same_target(target, other) && self.all(arguments, others)
            }
            (Kind::List(left, rest), Kind::List(right, other_rest)) => {
                self.all(left, right) && self.optional(rest.as_deref(), other_rest.as_deref())
            }
            (Kind::Record(left), Kind::Record(right)) => self.fields(left, right),
            (Kind::Update(left, fields), Kind::Update(right, others)) => {
                self.exprs(left, right) && self.fields(fields, others)
            }
            (Kind::Lambda(patterns, body), Kind::Lambda(others, other_body)) => {
                self.all_patterns(patterns, others) && self.exprs(body, other_body)
            }
            (Kind::Call(head, arguments), Kind::Call(other, others)) => {
                self.exprs(head, other) && self.all(arguments, others)
            }
            (Kind::Connective(target, a, b), Kind::Connective(other, c, d)) => {
                is_same_target(target, other) && self.exprs(a, c) && self.exprs(b, d)
            }
            (
                Kind::Interpolated { target, value, .. },
                Kind::Interpolated {
                    target: other,
                    value: other_value,
                    ..
                },
            ) => is_same_target(target, other) && self.exprs(value, other_value),
            (Kind::Project(left, field), Kind::Project(right, other)) => {
                field == other && self.exprs(left, right)
            }
            (Kind::Try(left), Kind::Try(right)) | (Kind::Return(left), Kind::Return(right)) => {
                self.exprs(left, right)
            }
            (Kind::If(left, yes, no), Kind::If(right, other_yes, other_no)) => {
                self.exprs(left, right) && self.exprs(yes, other_yes) && self.exprs(no, other_no)
            }
            (Kind::Is(left, pattern), Kind::Is(right, other)) => {
                self.exprs(left, right) && self.patterns(pattern, other)
            }
            (Kind::Match(left, arms), Kind::Match(right, others)) => {
                arms.len() == others.len()
                    && self.exprs(left, right)
                    && arms.iter().zip(others).all(|(arm, other)| {
                        self.patterns(&arm.pattern, &other.pattern)
                            && self.optional(arm.guard.as_ref(), other.guard.as_ref())
                            && self.exprs(&arm.body, &other.body)
                    })
            }
            (Kind::Block(left), Kind::Block(right)) => self.bodies(left, right),
            _ => false,
        }
    }

    pub(super) fn bodies(&mut self, left: &t::Body, right: &t::Body) -> bool {
        left.bindings.len() == right.bindings.len()
            && left
                .bindings
                .iter()
                .zip(&right.bindings)
                .all(|(line, other)| {
                    self.exprs(&line.value, &other.value)
                        && self.patterns(&line.pattern, &other.pattern)
                })
            && self.exprs(&left.result, &right.result)
    }

    fn all_patterns(&mut self, left: &[t::Pattern], right: &[t::Pattern]) -> bool {
        left.len() == right.len()
            && (left.iter().zip(right)).all(|(left, right)| self.patterns(left, right))
    }

    /// Whether two patterns match the same values, and pairs what they bind.
    fn patterns(&mut self, left: &t::Pattern, right: &t::Pattern) -> bool {
        use t::Pattern;
        match (left, right) {
            (Pattern::Bind(left), Pattern::Bind(right)) => {
                self.bound.push((*left, *right));
                true
            }
            (Pattern::As(left, inner), Pattern::As(right, other)) => {
                self.bound.push((*left, *right));
                self.patterns(inner, other)
            }
            (Pattern::Constructor(left, parts), Pattern::Constructor(right, others))
            | (Pattern::Tag(left, parts), Pattern::Tag(right, others)) => {
                left == right && self.all_patterns(parts, others)
            }
            (Pattern::Tuple(left), Pattern::Tuple(right))
            | (Pattern::Or(left), Pattern::Or(right)) => self.all_patterns(left, right),
            (Pattern::List(left, rest), Pattern::List(right, other)) => {
                self.all_patterns(left, right)
                    && match (rest, other) {
                        (None, None) => true,
                        (Some(rest), Some(other)) => self.patterns(rest, other),
                        _ => false,
                    }
            }
            (Pattern::Ending(front, last), Pattern::Ending(other, others)) => {
                self.patterns(front, other) && self.all_patterns(last, others)
            }
            (Pattern::Record(left, open), Pattern::Record(right, other_open)) => {
                open == other_open
                    && left.len() == right.len()
                    && (left.iter().zip(right))
                        .all(|(left, right)| left.0 == right.0 && self.patterns(&left.1, &right.1))
            }
            (Pattern::Wild, Pattern::Wild)
            | (Pattern::Number { .. }, Pattern::Number { .. })
            | (Pattern::Range(..), Pattern::Range(..))
            | (Pattern::String(_), Pattern::String(_)) => left == right,
            _ => false,
        }
    }
}

/// The value of a block that is nothing else.
fn unwrapped(mut expression: &t::Expr) -> &t::Expr {
    while let t::ExprKind::Block(body) = &expression.kind
        && body.bindings.is_empty()
    {
        expression = &body.result;
    }
    expression
}

fn is_same_target(left: &t::Target, right: &t::Target) -> bool {
    match (left, right) {
        (t::Target::Direct(left), t::Target::Direct(right)) => left == right,
        (
            t::Target::Bound {
                owner,
                member,
                bare,
            },
            t::Target::Bound {
                owner: other_owner,
                member: other_member,
                bare: other_bare,
            },
        ) => owner == other_owner && member == other_member && bare == other_bare,
        _ => false,
    }
}
