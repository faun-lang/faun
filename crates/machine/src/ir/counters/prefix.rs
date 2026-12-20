//! A loop over a clipped prefix can stop at its index alone. While
//! index < min(a, b), a counter starting at b and falling once per
//! index increment cannot be zero. Check every back edge before erasing
//! the second exit. Do this before claims obscure the two lengths.

use super::{
    Binary, Builder, Class, Exit, Op, Pass, Program, Reading, Rebuild, RegionId, Relation,
    Terminator, ValueId, continues, rewrite,
};
use rustc_hash::FxHashSet;

pub(in crate::ir) fn remove(source: &Program) -> Option<Program> {
    let definitions = source.definitions();
    let uses = source.use_counts();
    let mut pass = Prefix::default();
    for op in &source.ops {
        let Op::Loop { initial, body } = *op else {
            continue;
        };
        let reading = Reading {
            source,
            definitions: &definitions,
            uses: &uses,
            body,
            initial: source.values(initial),
            rounds: continues(source, body),
        };
        if let Some((test, remaining)) = reading.redundant_exit() {
            pass.tests.insert(test);
            for round in reading.rounds {
                pass.steps.insert(round[remaining]);
            }
        }
    }
    (!pass.tests.is_empty()).then(|| rewrite::rebuild(source, &mut pass))
}

impl Reading<'_> {
    fn prefix_bound(&self) -> Option<(RegionId, ValueId)> {
        let p = self.source;
        let params = p.values(p.region(self.body).params);
        let slot = |value| params.iter().position(|&v| v == value);
        let (suffix, active) = self.nonempty(self.body)?;
        let Op::Binary {
            op: Binary::Monus,
            left: bound,
            right: index,
        } = self.definitions.op(suffix)?
        else {
            return None;
        };
        let done = slot(index)?;
        if !self.is_zero(self.initial[done])
            || self.stepped(done, Binary::Add) != Some(1)
            || !(p.class(index) == Class::Word || self.is_exact(done))
        {
            return None;
        }
        let length = if let Some(at) = slot(bound) {
            if self.rounds.iter().any(|r| r[at] != bound) {
                return None;
            }
            self.initial[at]
        } else {
            bound
        };
        Some((active, length))
    }

    fn redundant_exit(&self) -> Option<(ValueId, usize)> {
        let p = self.source;
        let params = p.values(p.region(self.body).params);
        let (active, length) = self.prefix_bound()?;
        let (left, next) = self.nonempty(active)?;
        let remaining = params.iter().position(|&v| v == left)?;
        if p.class(left) != Class::Word
            || self.stepped(remaining, Binary::Sub) != Some(1)
            || !self.clipped(length, self.initial[remaining])
        {
            return None;
        }
        let CountUses {
            tests,
            position: None,
        } = self.only_tested(remaining, None)?
        else {
            return None;
        };
        let [test] = tests[..] else { return None };
        let (Op::If { condition, .. }, results) = p.walk(active).last()? else {
            return None;
        };
        if *condition != test
            || self.uses[test.index()] != 1
            || results.is_empty()
            || p.yielded(active)? != results
            || p.region(next).terminator?.exit != Exit::Continue
        {
            return None;
        }
        Some((test, remaining))
    }

    fn nonempty(&self, region: RegionId) -> Option<(ValueId, RegionId)> {
        let (
            Op::If {
                condition,
                else_region,
                ..
            },
            _,
        ) = self.source.walk(region).last()?
        else {
            return None;
        };
        let Op::Compare {
            relation: Relation::Equal,
            left,
            right,
        } = self.definitions.op(*condition)?
        else {
            return None;
        };
        self.is_zero(right).then_some((left, *else_region))
    }

    fn clipped(&self, length: ValueId, limit: ValueId) -> bool {
        if self.held(length) == self.held(limit) {
            return true;
        }
        let Some(Op::If {
            condition,
            then_region,
            else_region,
        }) = self.definitions.op(length)
        else {
            return false;
        };
        let Some(Op::Compare {
            relation: Relation::Less,
            left,
            right,
        }) = self.definitions.op(condition)
        else {
            return false;
        };
        let yields = |region, value| self.source.yielded(region) == Some(&[value][..]);
        let limit = self.held(limit);
        (limit == self.held(left) || limit == self.held(right))
            && yields(then_region, left)
            && yields(else_region, right)
    }

    /// The value `value` holds unchanged: what a conversion proved to fit
    /// its range converts, as a list's length held at its proved bound.
    /// A conversion without that proof may mask, so it is a value apart.
    fn held(&self, mut value: ValueId) -> ValueId {
        while self.source.fitted.contains(&value)
            && let Some(Op::Convert { value: from }) = self.definitions.op(value)
        {
            value = from;
        }
        value
    }
}

use super::CountUses;

#[derive(Default)]
struct Prefix {
    tests: FxHashSet<ValueId>,
    steps: FxHashSet<ValueId>,
    forwarded: Option<ValueId>,
}

impl Pass for Prefix {
    fn op(&mut self, r: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::If {
                condition,
                else_region,
                ..
            } if self.tests.contains(&condition) => {
                r.region(b, else_region, &[], self);
                self.forwarded = Some(results[0]);
                true
            }
            Op::Binary { left, .. } if self.steps.contains(&results[0]) => {
                r.stands_for(results[0], r.value(left));
                true
            }
            _ => false,
        }
    }
    fn exit(&mut self, r: &Rebuild<'_>, _: &mut Builder, t: Terminator) -> bool {
        self.forwarded
            .take()
            .is_some_and(|v| r.source().values(t.values).first() == Some(&v))
    }
}
