use std::ops::Index;

use super::{Body, Bound, Decision, Expr, HashMap, LocalId, Type, Unpack, Value};

/// A body in a program's [`Bodies`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct BodyId(usize);

/// The bodies decisions select. A decision can select one body on many paths.
/// Each body follows those within it.
#[derive(Clone, Debug, Default)]
pub(crate) struct Bodies(Vec<Selected>);

/// A body that never returns can have the type `[]` in place of `result`.
#[derive(Clone, Debug)]
struct Selected {
    body: Body,
    result: Type,
}

impl BodyId {
    pub(super) const fn index(self) -> usize {
        self.0
    }
}

impl Bodies {
    pub(super) fn add(&mut self, body: Body, result: Type) -> BodyId {
        self.0.push(Selected { body, result });
        BodyId(self.0.len() - 1)
    }

    pub(super) fn ids(&self) -> impl Iterator<Item = BodyId> + use<> {
        (0..self.0.len()).map(BodyId)
    }

    pub(super) fn result(&self, id: BodyId) -> Type {
        self.0[id.0].result
    }

    /// Return the body replaced.
    pub(super) fn replace(&mut self, id: BodyId, body: Body) -> Body {
        std::mem::replace(&mut self.0[id.0].body, body)
    }
}

impl Index<BodyId> for Bodies {
    type Output = Body;

    fn index(&self, id: BodyId) -> &Body {
        &self.0[id.0].body
    }
}

/// What a decision selects on one path, and the values the locals of its
/// patterns take there.
#[derive(Clone, Copy)]
pub(super) struct Selection<'a> {
    pub(super) body: BodyId,
    pub(super) locals: &'a HashMap<LocalId, Value>,
}

pub(super) enum Part<'a> {
    Unpack(&'a Unpack),
    Expression(&'a Expr),
    /// The value that a `?` takes apart.
    Try(&'a Expr),
    Selection(Selection<'a>),
}

impl Body {
    /// Visit the parts of this body, but not those of the bodies it selects.
    pub(super) fn for_each_part<'a>(&'a self, visit: &mut dyn FnMut(Part<'a>)) {
        for binding in &self.bindings {
            visit(Part::Unpack(&binding.unpack));
            match &binding.value {
                Bound::Value(value) => visit(Part::Expression(value)),
                Bound::Try(value) => visit(Part::Try(value)),
                Bound::If { condition, yes, no } => {
                    visit(Part::Expression(condition));
                    yes.for_each_part(visit);
                    no.for_each_part(visit);
                }
                Bound::Match { subject, decision } => {
                    visit(Part::Expression(subject));
                    decision.for_each_selection(&mut |selection| visit(Part::Selection(selection)));
                }
            }
        }
        visit(Part::Expression(&self.result));
    }
}

impl Decision {
    pub(super) fn for_each_selection<'a>(&'a self, visit: &mut dyn FnMut(Selection<'a>)) {
        match self {
            Self::Body { body, locals } => visit(Selection {
                body: *body,
                locals,
            }),
            Self::Match { arms, .. } => {
                for arm in arms {
                    arm.decision.for_each_selection(visit);
                }
            }
            Self::Record { decision, .. } | Self::Split { decision, .. } => {
                decision.for_each_selection(visit);
            }
            Self::Let {
                subject,
                locals,
                decision,
                ..
            } => {
                visit(Selection {
                    body: *subject,
                    locals,
                });
                decision.for_each_selection(visit);
            }
            Self::Guard {
                condition,
                locals,
                otherwise,
                matched,
            } => {
                visit(Selection {
                    body: *condition,
                    locals,
                });
                otherwise.for_each_selection(visit);
                matched.for_each_selection(visit);
            }
            Self::Numeral {
                equal, otherwise, ..
            } => {
                equal.for_each_selection(visit);
                otherwise.for_each_selection(visit);
            }
            Self::Unreachable { .. } => {}
        }
    }
}
