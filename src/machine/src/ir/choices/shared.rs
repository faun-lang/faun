//! What both arms of an `If` do, to values that may differ.
//!
//! Where each arm of a merge writes the element it took, the two do the same
//! operations in the same order. Choosing what they read first leaves one copy
//! of them, which runs whichever arm would have run. That moves nothing onto a
//! path that would not have run it, so it is safe for a store or a check too.

use std::cell::RefCell;

use rustc_hash::FxHashMap as HashMap;

use super::super::model::Reads;
use super::super::rewrite::{Pass, Rebuild};
use super::super::{Builder, Class, Op, Program, Range, RegionId, ValueId};
use super::{Condition, computed_at, is_register, wider};

/// The most values that what the arms share may read a choice of. More take
/// longer to choose than a mispredicted branch.
const MOST_CHOSEN: usize = 4;

type Written<'a> = (&'a Op, &'a [ValueId]);

/// How many operations of each arm come before what only computes and may run
/// on any path, if the arms share them.
pub(super) fn shared(source: &Program, arms: [RegionId; 2]) -> Option<[usize; 2]> {
    let ends = arms.map(|arm| {
        let is_total = |&(op, results): &Written<'_>| match *results {
            [result] => computed_at(source, source.class(result), *op).is_some(),
            _ => false,
        };
        source.walk(arm).rev().skip_while(is_total).count()
    });
    if ends != [0, 0] {
        let mut matching = Matching {
            source,
            pairs: HashMap::default(),
            chosen: Vec::new(),
        };
        matching.ops([0, 1].map(|at| source.walk(arms[at]).take(ends[at])))?;
    }
    Some(ends)
}

/// The class of whichever of two values holds the other, where an operation
/// that reads or writes one could the other: they are as wide.
fn holds_both(source: &Program, [one, other]: [ValueId; 2]) -> Option<Class> {
    let classes = [one, other].map(|value| source.class(value));
    (classes[0].whole_width() == classes[1].whole_width())
        .then(|| wider(source, one, other))
        .flatten()
}

fn is_one_constant(source: &Program, [one, other]: [ValueId; 2]) -> bool {
    let value = source.constant_value(one);
    value.is_some()
        && value == source.constant_value(other)
        && source.class(one) == source.class(other)
}

const fn is_constant(op: &Op) -> bool {
    matches!(op, Op::Constant { .. })
}

/// The arms' operations side by side, as far as they are the same.
struct Matching<'a> {
    source: &'a Program,
    /// What the second arm has for each value of the first.
    pairs: HashMap<ValueId, ValueId>,
    /// The values to choose between.
    chosen: Vec<[ValueId; 2]>,
}

impl<'a> Matching<'a> {
    fn ops(&mut self, arms: [impl Iterator<Item = Written<'a>>; 2]) -> Option<()> {
        let [mut then, mut otherwise] = arms.map(|ops| ops.filter(|(op, _)| !is_constant(op)));
        loop {
            match (then.next(), otherwise.next()) {
                (None, None) => return Some(()),
                (Some(then), Some(otherwise)) => self.op([then, otherwise])?,
                _ => return None,
            }
        }
    }

    fn op(&mut self, pair: [Written<'a>; 2]) -> Option<()> {
        let source = self.source;
        let [(&then, then_results), (&otherwise, other_results)] = pair;
        if then_results.len() != other_results.len() {
            return None;
        }
        match (then, otherwise) {
            (
                Op::If {
                    condition,
                    then_region,
                    else_region,
                },
                Op::If {
                    condition: other,
                    then_region: other_then,
                    else_region: other_else,
                },
            ) => {
                self.read([condition, other])?;
                self.region([then_region, other_then])?;
                self.region([else_region, other_else])?;
            }
            (Op::Loop { .. }, _) => return None,
            _ => {
                if !is_same_but_for_values(then, otherwise) {
                    return None;
                }
                let read = [then, otherwise].map(|op| source.operands(&op).collect::<Vec<_>>());
                self.reads(&read[0], &read[1])?;
            }
        }
        for (&then, &otherwise) in then_results.iter().zip(other_results) {
            holds_both(source, [then, otherwise])?;
            if source.fitted.contains(&then) != source.fitted.contains(&otherwise) {
                return None;
            }
            self.pairs.insert(then, otherwise);
        }
        Some(())
    }

    fn region(&mut self, arms: [RegionId; 2]) -> Option<()> {
        let source = self.source;
        self.ops(arms.map(|arm| source.walk(arm)))?;
        match arms.map(|arm| source.region(arm).terminator) {
            [None, None] => Some(()),
            [Some(then), Some(otherwise)] if then.exit == otherwise.exit => {
                self.reads(source.values(then.values), source.values(otherwise.values))
            }
            _ => None,
        }
    }

    /// Each arm's operand is renamed for one operation at a time, so an operand
    /// that one arm reads twice has to be one in the other as well.
    fn reads(&mut self, then: &[ValueId], otherwise: &[ValueId]) -> Option<()> {
        if then.len() != otherwise.len() {
            return None;
        }
        for (at, pair) in then.iter().zip(otherwise).enumerate() {
            let earlier = then[..at].iter().zip(otherwise);
            if earlier
                .into_iter()
                .any(|other| (other.0 == pair.0) != (other.1 == pair.1))
            {
                return None;
            }
            self.read([*pair.0, *pair.1])?;
        }
        Some(())
    }

    fn read(&mut self, pair: [ValueId; 2]) -> Option<()> {
        let [then, otherwise] = pair;
        if then == otherwise
            || self.pairs.get(&then) == Some(&otherwise)
            || self.chosen.contains(&pair)
            || is_one_constant(self.source, pair)
        {
            return Some(());
        }
        let class = holds_both(self.source, pair)?;
        self.chosen.push(pair);
        (is_register(class, self.source.word()) && self.chosen.len() <= MOST_CHOSEN).then_some(())
    }
}

/// Whether two operations are one but for which values they read.
fn is_same_but_for_values(mut one: Op, mut other: Op) -> bool {
    let counts = [&mut one, &mut other].map(|op| match op.reads() {
        Reads::Inline(values) => {
            let values = values.into_iter().flatten();
            values.map(|value| *value = ValueId::at(0)).count()
        }
        Reads::Run(run) => std::mem::replace(run, Range::EMPTY).len(),
    });
    counts[0] == counts[1] && one == other
}

/// Writes what the arms share once, reading a choice where they differ.
pub(super) struct Sharing<'r, 'a> {
    pub(super) rebuild: &'r Rebuild<'a>,
    pub(super) condition: Condition,
    /// The choices made so far where they can be read again.
    pub(super) made: RefCell<Vec<([ValueId; 2], ValueId)>>,
}

impl<'a> Sharing<'_, 'a> {
    pub(super) fn ops<P: Pass>(
        &self,
        b: &mut Builder,
        [then, otherwise]: [Vec<Written<'a>>; 2],
        pass: &mut P,
    ) {
        let (constants, then): (Vec<_>, Vec<_>) =
            then.into_iter().partition(|(op, _)| is_constant(op));
        let (more, otherwise): (Vec<_>, Vec<_>) =
            otherwise.into_iter().partition(|(op, _)| is_constant(op));
        for (&op, results) in constants.into_iter().chain(more) {
            self.rebuild.copy(b, op, results, pass);
        }
        for pair in then.into_iter().zip(otherwise) {
            self.op(b, pair.into(), pass);
        }
    }

    fn op<P: Pass>(&self, b: &mut Builder, pair: [Written<'a>; 2], pass: &mut P) {
        let source = self.rebuild.source();
        let [(&then, then_results), (&otherwise, other_results)] = pair;
        if let (
            Op::If {
                condition,
                then_region,
                else_region,
            },
            Op::If {
                condition: other,
                then_region: other_then,
                else_region: other_else,
            },
        ) = (then, otherwise)
        {
            let condition = self.chosen(b, [condition, other]);
            let classes: Vec<Class> = (then_results.iter().zip(other_results))
                .map(|(&then, &otherwise)| {
                    holds_both(source, [then, otherwise]).expect("a class that holds both")
                })
                .collect();
            let pass = RefCell::new(pass);
            let fresh = b.if_(
                condition,
                &classes,
                |b| self.region(b, [then_region, other_then], &mut **pass.borrow_mut()),
                |b| self.region(b, [else_region, other_else], &mut **pass.borrow_mut()),
            );
            self.rebuild.stand(then_results, &fresh);
            self.rebuild.stand(other_results, &fresh);
        } else {
            self.plain(b, pair);
        }
    }

    /// Writes an operation that holds no region.
    fn plain(&self, b: &mut Builder, pair: [Written<'a>; 2]) {
        let source = self.rebuild.source();
        let [(&then, then_results), (&otherwise, other_results)] = pair;
        let read = [then, otherwise].map(|op| source.operands(&op).collect::<Vec<_>>());
        let chosen: Vec<_> = (read[0].iter().zip(&read[1]))
            .map(|(&then, &otherwise)| self.chosen(b, [then, otherwise]))
            .collect();
        // The operation is written at the class that holds both results.
        let then_holds = (then_results.iter().zip(other_results)).all(|(&then, &otherwise)| {
            holds_both(source, [then, otherwise]) == Some(source.class(then))
        });
        let (op, results, reads) = if then_holds {
            (then, then_results, &read[0])
        } else {
            (otherwise, other_results, &read[1])
        };
        let before: Vec<_> = (reads.iter())
            .map(|&value| self.rebuild.standing(value))
            .collect();
        for (&value, &chosen) in reads.iter().zip(&chosen) {
            self.rebuild.stands_for(value, chosen);
        }
        self.rebuild.plain(b, op, results);
        for (&value, before) in reads.iter().zip(before) {
            self.rebuild.restand(value, before);
        }
        for (&then, &otherwise) in then_results.iter().zip(other_results) {
            let fresh = self
                .rebuild
                .value(if then_holds { then } else { otherwise });
            self.rebuild.stands_for(then, fresh);
            self.rebuild.stands_for(otherwise, fresh);
        }
    }

    fn region<P: Pass>(&self, b: &mut Builder, arms: [RegionId; 2], pass: &mut P) {
        let source = self.rebuild.source();
        let made = self.made.borrow().len();
        self.ops(b, arms.map(|arm| source.walk(arm).collect()), pass);
        if let [Some(then), Some(otherwise)] = arms.map(|arm| source.region(arm).terminator) {
            let values: Vec<_> = (source.values(then.values).iter())
                .zip(source.values(otherwise.values))
                .map(|(&then, &otherwise)| self.chosen(b, [then, otherwise]))
                .collect();
            b.leave_as(then, &values);
        }
        self.made.borrow_mut().truncate(made);
    }

    fn chosen(&self, b: &mut Builder, pair: [ValueId; 2]) -> ValueId {
        let source = self.rebuild.source();
        let [then, otherwise] = pair.map(|old| self.rebuild.value(old));
        if then == otherwise || is_one_constant(source, pair) {
            return then;
        }
        let made = |(values, _): &&([ValueId; 2], ValueId)| *values == [then, otherwise];
        if let Some(&(_, value)) = self.made.borrow().iter().find(made) {
            return value;
        }
        let class = holds_both(source, pair).expect("a class that holds both");
        let value = self.condition.choice(b, class, [then, otherwise]);
        self.made.borrow_mut().push(([then, otherwise], value));
        value
    }
}
