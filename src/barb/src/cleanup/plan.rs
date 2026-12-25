//! Which bindings of each body stay, where the others go, and in what order.

use std::collections::VecDeque;

use super::super::facts::Recognised;
use super::super::index::Pool;
use super::super::inert::Inert;
use super::super::walk::operands;
use super::super::{Body, Expr, ExprId, Local, Program};
use super::order::{BodyAt, Lists, Writes, kept, reads_first};
use super::reads::{Read, Reads};
use super::{ArmOf, Fate, Position, Site};

/// A body as it is to be written.
///
/// A plan is of one occurrence of a body, since arms may share expressions and
/// each reads its own locals.
pub(super) struct PlannedBody {
    /// In the order to write them.
    pub bindings: VecDeque<PlannedExpr>,
    pub tail: PlannedExpr,
}

pub(super) struct PlannedExpr {
    pub id: ExprId,
    /// The level it stands at in the source. A binding is the local of that
    /// level, and the fields of an arm take the levels from there on.
    pub source_level: Local,
    pub arms: Vec<PlannedBody>,
}

/// What the reads of an expression count as, in the body being planned.
#[derive(Clone, Copy)]
enum Reader {
    /// The expression stays in the body.
    Stays(Site),
    /// The expression sinks, and all it reads is read in that arm, so an
    /// [`ArmOf`] is always of an expression that stays.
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

    /// Plan the body of a definition of `arity` parameters.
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
                            .expect("an arm is of a binding that stays"),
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
        let order = if writes.is_empty() {
            kept(&fates).collect()
        } else {
            reads_first(body, &fates, &mut self.inert)
        };
        let planned = |at| bindings[at].take().expect("each is kept once");
        PlannedBody {
            bindings: order.into_iter().map(planned).collect(),
            tail,
        }
    }

    /// What becomes of the binding `id`, which the rest of its body reads as
    /// `read`, and after which it keeps `writes`.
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
