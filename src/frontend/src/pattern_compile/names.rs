//! Find the locals that code reads and does not bind.

use super::bodies::{Bodies, BodyId, Part, Selection};
use super::lifted::{Body, Expr, ExprKind, Step};
use super::{BTreeMap, HashSet, LiveLocal, LocalId, Pattern, Row, Type, Unpack, d};

/// A join takes free locals in addition to the branch result.
pub(super) fn live_in(rest: &Body, result_local: LocalId) -> Vec<LiveLocal> {
    let mut names = Names::default();
    names.bound.insert(result_local);
    names.body(rest);
    names.free()
}

/// The locals the rows of a match read and do not bind.
pub(super) fn free_in_rows(rows: &[Row], bodies: &Bodies) -> Vec<LiveLocal> {
    let mut names = Names::default();
    for row in rows {
        for pattern in &row.patterns {
            names.pattern(pattern);
        }
        for guard in &row.guard {
            names.guard(&guard.test);
        }
    }
    names.bodies(rows.iter().map(|row| row.body).collect(), bodies);
    names.free()
}

/// The locals a selected body reads and does not bind.
pub(super) fn free_in_body(body: BodyId, bodies: &Bodies) -> Vec<LiveLocal> {
    let mut names = Names::default();
    names.bodies(vec![body], bodies);
    names.free()
}

/// The locals read and bound. No two bindings in scope of each other have the
/// same number.
#[derive(Default)]
pub(super) struct Names {
    read: BTreeMap<LocalId, Type>,
    bound: HashSet<LocalId>,
}

impl Names {
    fn free(self) -> Vec<LiveLocal> {
        self.read
            .into_iter()
            .filter(|(local, _)| !self.bound.contains(local))
            .map(|(local, ty)| LiveLocal { local, ty })
            .collect()
    }

    pub(super) fn extend(&mut self, other: Self) {
        self.read.extend(other.read);
        self.bound.extend(other.bound);
    }

    pub(super) fn reads(&self, local: LocalId) -> bool {
        self.read.contains_key(&local)
    }

    fn pattern(&mut self, pattern: &Pattern) {
        pattern.for_each_bound(&mut |local| {
            self.bound.insert(local);
        });
    }

    pub(super) fn expression(&mut self, expression: &Expr) {
        expression.for_each_within(&mut |inner| {
            if let ExprKind::Local(local) = inner.kind {
                self.read.entry(local).or_insert(inner.ty);
            }
        });
    }

    fn guard(&mut self, guard: &d::Expr) {
        guard.for_each_within(&mut |inner| {
            if let d::ExprKind::Local(local) = inner.kind {
                self.read.entry(local).or_insert(inner.ty);
            }
            inner.for_each_bound(|local| {
                self.bound.insert(local);
            });
        });
    }

    fn body(&mut self, body: &Body) {
        for binding in &body.bindings {
            self.pattern(&binding.pattern);
            self.step(&binding.value);
        }
        self.expression(&body.result);
    }

    pub(super) fn step(&mut self, step: &Step) {
        self.expression(step.evaluated());
        for row in step.rows() {
            self.pattern(&row.pattern);
            if let Some(guard) = &row.guard {
                self.guard(guard);
            }
        }
        for branch in step.branches() {
            self.body(branch);
        }
    }

    /// Read each body once, however many paths select it.
    fn bodies(&mut self, mut unread: Vec<BodyId>, bodies: &Bodies) {
        let mut read = HashSet::default();
        while let Some(id) = unread.pop() {
            if !read.insert(id) {
                continue;
            }
            bodies[id].for_each_part(&mut |part| match part {
                Part::Unpack(unpack) => self.unpack(unpack),
                Part::Expression(expression) | Part::Try(expression) => {
                    self.expression(expression);
                }
                Part::Selection(Selection { body, locals }) => {
                    self.bound.extend(locals.keys());
                    unread.push(body);
                }
            });
        }
    }

    fn unpack(&mut self, unpack: &Unpack) {
        match unpack {
            Unpack::Ignore => {}
            Unpack::Bind(local) => {
                self.bound.insert(*local);
            }
            Unpack::Fields { fields, .. } => fields.iter().for_each(|field| self.unpack(field)),
        }
    }
}
