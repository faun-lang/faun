//! Choose which bindings to remove, move or keep.

use std::collections::VecDeque;

use super::super::index::Pool;
use super::super::inert::Inert;
use super::super::recognised::Recognised;
use super::super::walk::operands;
use super::super::{Body, Expr, ExprId, Local, Program};
use super::order::{BodyAt, Lists, Writes};
use super::reads::{Read, Reads};
use super::{ArmOf, Fate, Position, Site};

/// The new contents of a body.
///
/// Two arms of the old program can share an expression and still need different
/// plans, so each arm gets its own.
pub(super) struct PlannedBody {
    /// In their new order.
    pub bindings: VecDeque<PlannedExpr>,
    pub tail: PlannedExpr,
}

pub(super) struct PlannedExpr {
    pub id: ExprId,
    /// The number of locals in scope before this expression in the old program.
    /// A binding gets this number as its local. The fields of a match's arms are
    /// numbered from here.
    pub source_level: Local,
    pub arms: Vec<PlannedBody>,
}

/// Whether the expression being planned stays in the body or moves into an arm.
#[derive(Clone, Copy)]
enum Reader {
    Stays(Site),
    /// Suppose a match moves into an arm. Whatever its own arms use is recorded
    /// as used by the arm it moves to, so an [`ArmOf`] always names a match that
    /// stays.
    Sinks(ArmOf),
}

impl Reader {
    const fn operand(self) -> Read {
        match self {
            Self::Stays(_) => Read::Here,
            Self::Sinks(arm) => Read::InArm(arm),
        }
    }

    const fn in_arm(self, arm: usize) -> Read {
        match self {
            Self::Stays(site) => Read::InArm(ArmOf { site, arm }),
            Self::Sinks(arm) => Read::InArm(arm),
        }
    }
}

pub(super) struct Planner<'a> {
    program: &'a Program,
    lists: Lists<'a>,
    inert: Inert<'a>,
}

impl<'a> Planner<'a> {
    pub(super) fn new(program: &'a Program, recognised: &'a Recognised) -> Self {
        Self {
            program,
            lists: Lists::new(program, recognised),
            inert: Inert::of(program, recognised),
        }
    }

    pub(super) fn definition(&mut self, body: Body, arity: usize) -> PlannedBody {
        self.body(body, &mut Reads::at(Local::at(arity)))
    }

    fn body(&mut self, source: Body, reads: &mut Reads) -> PlannedBody {
        let body = BodyAt::new(self.lists, source, reads.level());
        reads.bind(body.bindings.len());
        let mut tail = self.expr(body.tail, Reader::Stays(Site::Tail), reads);
        let mut bindings: Pool<Position, _> = body.bindings.iter().map(|_| None).collect();
        let mut fates: Pool<Position, _> = body.bindings.iter().map(|_| Fate::Dropped).collect();
        let mut writes = Writes::new(body);
        for (position, &id) in fates.ids().zip(body.bindings).rev() {
            let fate = self.fate(id, reads.unbind(), &writes);
            fates[position] = fate;
            match fate {
                Fate::Dropped => {}
                Fate::Sunk(arm) => {
                    let reader = match arm.site {
                        Site::Tail => &mut tail,
                        Site::Binding(at) => bindings[at]
                            .as_mut()
                            .expect("the match of an arm that takes a binding is kept"),
                    };
                    let sunk = self.expr(id, Reader::Sinks(arm), reads);
                    reader.arms[arm.arm].bindings.push_front(sunk);
                }
                Fate::Kept => {
                    writes.add(position);
                    let kept = self.expr(id, Reader::Stays(Site::Binding(position)), reads);
                    bindings[position] = Some(kept);
                }
            }
        }
        let order = writes.order(&fates, &mut self.inert);
        let planned = |at| {
            bindings[at]
                .take()
                .expect("each kept binding is ordered once")
        };
        PlannedBody {
            bindings: order.into_iter().map(planned).collect(),
            tail,
        }
    }

    /// Choose what to do with the binding `id`. `read` and `writes` describe the
    /// part of the body after it.
    fn fate(&mut self, id: ExprId, read: Option<Read>, writes: &Writes<'_>) -> Fate {
        if !self.inert.is(id) {
            return Fate::Kept;
        }
        match read {
            None => Fate::Dropped,
            Some(Read::InArm(arm)) if !writes.come_between(id, arm.site) => Fate::Sunk(arm),
            Some(_) => Fate::Kept,
        }
    }

    fn expr(&mut self, id: ExprId, reader: Reader, reads: &mut Reads) -> PlannedExpr {
        let source_level = reads.level();
        for atom in operands(self.program, id) {
            reads.add(atom.0, reader.operand());
        }
        let mut arms = vec![];
        if let Expr::Match(_, source) = self.program.expr(id) {
            for (at, arm) in self.program.arms(source).iter().enumerate() {
                let fields = self.program.fields(arm.ctor).len();
                let mut in_arm = Reads::at(source_level.offset(fields));
                arms.push(self.body(arm.body, &mut in_arm));
                reads.add_arm(in_arm, reader.in_arm(at));
            }
        }
        PlannedExpr {
            id,
            source_level,
            arms,
        }
    }
}
