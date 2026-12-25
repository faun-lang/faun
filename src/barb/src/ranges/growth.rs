//! Bounds the elements of a list that a loop updates.
//!
//! If each step raises the largest element by at most `d`, then `n` steps raise
//! it by at most `n * d`. There is a better bound for a loop that replaces
//! element `i` with at most its old value plus `d` and then moves on to
//! `i + 1`. It never reads an element that it wrote, so the whole loop raises
//! the largest element by at most `d`.

use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{Arm, Block, Built, Call, Evaluation, Kind, Numeric, Test, Var};
use crate::{Bounds, FnId, Program, TypeShape, type_shape};

#[derive(Clone, Copy, Debug)]
pub(crate) struct Growth {
    pub list: Var,
    by: u64,
    count: Option<Var>,
}

impl Growth {
    pub(crate) fn bound(
        self,
        inputs: &[Bounds],
        seed: Bounds,
        limit: Option<Bounds>,
    ) -> Option<Bounds> {
        let n = match self.count {
            None => 1,
            Some(at) => inputs[at].and(limit?).high?,
        };
        let high = seed.high?.checked_add(self.by.checked_mul(n)?)?;
        Some(Bounds {
            low: 0,
            high: Some(high),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fact {
    Unknown,
    Param(Var),
    Next(Var),
    Rest(Var),
    Constant(u64),
    List(u64),
    Dropped(Var),
    Item(Option<Var>, u64),
    Updated(Var, u64),
    Below {
        left: Var,
        right: Var,
        yes: u64,
        no: u64,
    },
    Return,
}
use Fact::{Below, Constant, Dropped, Item, List, Next, Param, Rest, Return, Unknown, Updated};

pub(super) fn infer(program: &Program, numeric: &Numeric) -> Vec<Option<Growth>> {
    if numeric.list_elements.results.is_empty() {
        return Vec::new();
    }
    let mut found = vec![None; numeric.functions.len()];
    for id in program.graph().callees_first() {
        if !numeric.list_elements.results[id.index()] {
            continue;
        }
        let ty = program.function(id).result;
        let TypeShape::Sequence { element, .. } = type_shape(program, ty) else {
            continue;
        };
        if !matches!(type_shape(program, element), TypeShape::Natural { .. }) {
            continue;
        }
        for (list, &param) in program.params(id).iter().enumerate() {
            if param == ty
                && let Some(growth) = analyze(numeric, id, list, &found)
            {
                found[id.index()] = Some(growth);
                break;
            }
        }
    }
    found
}

fn analyze(numeric: &Numeric, id: FnId, list: Var, known: &[Option<Growth>]) -> Option<Growth> {
    let id = id.index();
    let f = &numeric.functions[id];
    let Evaluation::Body(body) = &f.evaluation else {
        return None;
    };
    if f.entry_inputs.is_some() {
        return None;
    }
    let mut walk = Walk {
        numeric,
        id,
        list,
        known,
        locals: (0..f.counts.len()).map(Param).collect(),
        growth: None,
    };
    walk.locals[list] = List(0);
    match walk.block(body, true)? {
        Return => walk.growth,
        List(by) if walk.growth.is_none() => Some(Growth {
            list,
            by,
            count: None,
        }),
        _ => None,
    }
}

struct Walk<'a> {
    numeric: &'a Numeric,
    known: &'a [Option<Growth>],
    id: usize,
    list: Var,
    growth: Option<Growth>,
    locals: Vec<Fact>,
}

impl Walk<'_> {
    fn block(&mut self, body: &Block, tail: bool) -> Option<Fact> {
        let base = self.locals.len();
        for s in &body.statements {
            let value = self.term(&s.term.kind, false)?;
            self.locals.push(value);
        }
        let result = self.term(&body.tail.kind, tail);
        self.locals.truncate(base);
        result
    }

    fn term(&mut self, kind: &Kind, tail: bool) -> Option<Fact> {
        Some(match kind {
            Kind::Copy(x) => self.locals[*x],
            Kind::Const { value, .. } if tail && value.high == Some(0) => List(0),
            Kind::Build {
                built: Built::Empty,
                ..
            } if tail => List(0),
            Kind::Const { exact: Some(n), .. } => Constant(u64::try_from(*n).ok()?),
            Kind::Build {
                built: Built::Step(rest),
                args,
                ..
            } => add(self.locals[args[*rest]], 1),
            Kind::Build {
                built: Built::Push(rest),
                args,
                ..
            } => match (self.locals[args[*rest]], self.locals[args[1 - rest]]) {
                (List(x), Item(None, y)) => List(x.max(y)),
                _ => Unknown,
            },
            Kind::Call(call) if call.callee == self.id => {
                if !tail || self.growth.is_some() {
                    return None;
                }
                self.growth = Some(self.back_edge(call)?);
                Return
            }
            Kind::Call(call) => self.call(call),
            Kind::Match { on, arms, .. } => self.branch(*on, arms, tail)?,
            _ => Unknown,
        })
    }

    fn branch(&mut self, on: Var, arms: &[Arm], tail: bool) -> Option<Fact> {
        if let Below {
            left: x,
            right: y,
            yes,
            no,
        } = self.locals[on]
            && minimum(arms, x, y, yes, no)
        {
            return Some(match self.locals[x] {
                item @ Item(..) => item,
                _ => match self.locals[y] {
                    item @ Item(..) => item,
                    _ => Unknown,
                },
            });
        }
        let mut answer = None;
        for arm in arms {
            let base = self.locals.len();
            for at in 0..arm.fields.len() {
                let fact = self.field(arm.test, on, at);
                self.locals.push(fact);
            }
            let result = self.block(&arm.body, tail)?;
            self.locals.truncate(base);
            answer = Some(match (answer, result) {
                (None, r) => r,
                (Some(Return | List(0)), Return) | (Some(Return), List(0)) => Return,
                (Some(List(a)), List(b)) => List(a.max(b)),
                _ => Unknown,
            });
        }
        // The operands of a comparison can be local to a single arm.
        // Its scope indices may already refer to different values.
        match answer {
            Some(Below { .. }) => Some(Unknown),
            other => other,
        }
    }

    fn field(&self, test: Test, on: Var, at: usize) -> Fact {
        match (test, self.locals[on]) {
            (Test::Step(rest), Param(p))
                if at == rest
                    && self
                        .numeric
                        .sequence_params
                        .binary_search(&(self.id, p))
                        .is_ok() =>
            {
                Rest(p)
            }
            (Test::Step(rest), List(d)) if at == rest => List(d),
            (Test::Step(_), List(d)) => Item(None, d),
            (Test::Step(rest), Dropped(i)) if at != rest => Item(Some(i), 0),
            _ => Unknown,
        }
    }

    fn back_edge(&self, call: &Call) -> Option<Growth> {
        let arg = |at| self.locals[call.args[at]];
        let (count, by) = match arg(self.list) {
            Updated(i, d) if arg(i) == Next(i) => (None, d),
            List(d) => {
                let counter = (0..call.args.len()).find(|&i| arg(i) == Rest(i))?;
                (Some(counter), d)
            }
            _ => return None,
        };
        Some(Growth {
            list: self.list,
            by,
            count,
        })
    }

    fn call(&self, call: &Call) -> Fact {
        let arg = |at: usize| self.locals[call.args[at]];
        if let Some(op) = call.recognition.arithmetic {
            return match op.operation {
                Operation::Add => match (arg(0), arg(1)) {
                    (a, Constant(n)) | (Constant(n), a) => add(a, n),
                    _ => Unknown,
                },
                Operation::LessThan { .. } => Below {
                    left: call.args[0],
                    right: call.args[1],
                    yes: op.tags.yes,
                    no: op.tags.no,
                },
                _ => Unknown,
            };
        }
        match call.recognition.sequence {
            Some(SequenceOperation::Drop) if call.args[0] == self.list => match arg(1) {
                Param(i) => Dropped(i),
                _ => Unknown,
            },
            Some(SequenceOperation::Take) => match arg(0) {
                v @ List(_) => v,
                _ => Unknown,
            },
            Some(SequenceOperation::Replace) if call.args[0] == self.list => match arg(2) {
                Item(Some(i), d) if arg(1) == Param(i) => Updated(i, d),
                _ => Unknown,
            },
            _ => {
                if let Some(g) = self.known[call.callee]
                    && g.count.is_none()
                    && let List(d) = arg(g.list)
                    && let Some(sum) = d.checked_add(g.by)
                {
                    return List(sum);
                }
                Unknown
            }
        }
    }
}

fn add(value: Fact, by: u64) -> Fact {
    match value {
        Param(i) if by == 1 => Next(i),
        Item(from, d) => d.checked_add(by).map_or(Unknown, |n| Item(from, n)),
        _ => Unknown,
    }
}

fn minimum(arms: &[Arm], x: Var, y: Var, yes: u64, no: u64) -> bool {
    arms.len() == 2 && arms.iter().all(|arm| {
        let Test::Tag(tag) = arm.test else {
            return false;
        };
        arm.body.statements.is_empty()
            && matches!(arm.body.tail.kind, Kind::Copy(v) if (tag == yes && v == x) || (tag == no && v == y))
    })
}
