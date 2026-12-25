//! Finds fields of a tagged union that hold only a filler when the tag has a
//! given value.
//!
//! A value of a type with several constructors is held as a tag and a set of
//! slots. A constructor fills the slots it doesn't use with a constant, such as
//! the empty buffer or a cell without fields. Such a constant isn't counted, so
//! releasing it does nothing. If a match knows the tag of a call's result, it
//! doesn't have to release the other constructors' slots. This happens at every
//! `?` on a result that is `Ok`, where the slot for the error's string holds a
//! filler.
//!
//! The facts come from the values that reach each tuple and don't depend on
//! types:
//!
//! - A call's result has the facts that hold at every return of the function.
//!   These are found by repeating until nothing changes.
//! - A branch's results have the facts that hold for both arms.
//! - A loop's results have the facts that hold at every break.
//!
//! A slot holds a filler under a tag if this is true of every tuple that
//! reaches it: its tag is a different constant, or its slot holds a constant,
//! or both come from a tuple that has the same fact.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::ownership::{Unclaimed, managed};
use super::{Exit, FunctionId, Op, Program, Range, RegionId, Relation, ValueId};

/// The fact that `slot` holds an uncounted constant whenever the field at `tag`
/// has the value `value`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Unused {
    tag: usize,
    value: u64,
    slot: usize,
}

#[derive(Default)]
struct Exits {
    returns: Vec<Range>,
    tails: Vec<FunctionId>,
    tuples: Vec<Range>,
}

pub(super) struct Inactive {
    constants: Vec<Option<u64>>,
    /// For each result of a call, branch or loop with several results, the
    /// first of those results and this one's position.
    places: Vec<Option<(ValueId, usize)>>,
    /// The operation that produced each group of results, by its first result.
    producers: HashMap<ValueId, Op>,
    /// For each condition that tests whether a value equals a constant, the
    /// value and the constant.
    equals: HashMap<ValueId, (ValueId, u64)>,
    /// The values of each `Break` of a loop, by the loop's body.
    breaks: HashMap<RegionId, Vec<Range>>,
    /// For each function, the values of its returns, the functions it
    /// tail-calls, and every tuple that one of its regions ends with.
    exits: Vec<Exits>,
    returns: Vec<HashSet<Unused>>,
}

impl Inactive {
    pub(super) fn of(source: &Program, unclaimed: &Unclaimed) -> Self {
        let count = source.values_count();
        let mut inactive = Self {
            constants: vec![None; count],
            places: vec![None; count],
            producers: HashMap::default(),
            equals: HashMap::default(),
            breaks: HashMap::default(),
            exits: Vec::new(),
            returns: Vec::new(),
        };
        for function in source.functions() {
            let mut exits = Exits::default();
            if let Some(body) = function.body() {
                inactive.region(source, body, None, &mut exits);
            }
            inactive.exits.push(exits);
        }
        if inactive.producers.is_empty() {
            return inactive;
        }
        inactive.returns = inactive
            .exits
            .iter()
            .map(|exits| inactive.candidates(source, exits))
            .collect();
        inactive.narrow(source, unclaimed);
        inactive
    }

    /// Removes facts until the ones left are consistent. It starts with every
    /// fact that could be true, so a recursive call doesn't rule out a fact
    /// that the other returns have.
    fn narrow(&mut self, source: &Program, unclaimed: &Unclaimed) {
        loop {
            let mut changed = false;
            for id in 0..self.returns.len() {
                let facts: Vec<Unused> = self.returns[id].iter().copied().collect();
                for fact in facts {
                    let exits = &self.exits[id];
                    let holds = exits
                        .returns
                        .iter()
                        .all(|&values| self.holds(source, unclaimed, fact, values))
                        && exits
                            .tails
                            .iter()
                            .all(|tail| self.returns[tail.index()].contains(&fact));
                    if !holds {
                        self.returns[id].remove(&fact);
                        changed = true;
                    }
                }
            }
            if !changed {
                return;
            }
        }
    }

    /// Returns whether `value` is a constant that needs no release in one arm
    /// of a branch on `condition`. `then` selects the arm.
    pub(super) fn unused(
        &self,
        source: &Program,
        unclaimed: &Unclaimed,
        condition: ValueId,
        then: bool,
        value: ValueId,
    ) -> bool {
        let Some((tag, known)) = self.guard(source, condition, then) else {
            return false;
        };
        match (self.places[tag.index()], self.places[value.index()]) {
            // A buffer that a loop builds can be the root of a region.
            // Releasing it resets the region, so it must be released on every
            // path, even if it holds a filler.
            (_, Some((first, _)))
                if matches!(self.producers.get(&first), Some(Op::Loop { .. })) =>
            {
                false
            }
            (Some((first, tag)), Some((other, slot))) if first == other => self.produces(
                source,
                unclaimed,
                first,
                Unused {
                    tag,
                    value: known,
                    slot,
                },
            ),
            _ => false,
        }
    }

    /// Returns the value that a branch on `condition` tests, and the number it
    /// is known to be in the chosen arm.
    fn guard(&self, source: &Program, condition: ValueId, then: bool) -> Option<(ValueId, u64)> {
        let two = |value: ValueId| {
            source
                .class(value)
                .facts()
                .and_then(|bounds| (bounds.high? == bounds.low + 1).then_some(bounds.low))
        };
        if let Some(&(tag, known)) = self.equals.get(&condition) {
            if then {
                return Some((tag, known));
            }
            let low = two(tag)?;
            return Some((tag, if known == low { low + 1 } else { low }));
        }
        let low = two(condition)?;
        Some((condition, if then { low + 1 } else { low }))
    }

    fn region(
        &mut self,
        source: &Program,
        region: RegionId,
        looping: Option<RegionId>,
        exits: &mut Exits,
    ) {
        for (op, results) in source.walk(region) {
            match *op {
                Op::Constant { value } => self.constants[results[0].index()] = Some(value),
                Op::Compare {
                    relation: Relation::Equal,
                    left,
                    right,
                } => self.compared(results[0], left, right),
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(source, then_region, looping, exits);
                    self.region(source, else_region, looping, exits);
                }
                Op::Loop { body, .. } => self.region(source, body, Some(body), exits),
                _ => {}
            }
            if results.len() > 1 && matches!(op, Op::Call { .. } | Op::If { .. } | Op::Loop { .. })
            {
                self.producers.insert(results[0], *op);
                for (place, &result) in results.iter().enumerate() {
                    self.places[result.index()] = Some((results[0], place));
                }
            }
        }
        self.exit(source, region, looping, exits);
    }

    /// Records that `condition` tests whether `left` equals `right`, if one of
    /// them is a constant.
    fn compared(&mut self, condition: ValueId, left: ValueId, right: ValueId) {
        let compared = match (self.constants[left.index()], self.constants[right.index()]) {
            (_, Some(known)) => Some((left, known)),
            (Some(known), _) => Some((right, known)),
            _ => None,
        };
        if let Some(compared) = compared {
            self.equals.insert(condition, compared);
        }
    }

    fn exit(
        &mut self,
        source: &Program,
        region: RegionId,
        looping: Option<RegionId>,
        exits: &mut Exits,
    ) {
        let Some(terminator) = source.region(region).terminator else {
            return;
        };
        match terminator.exit {
            Exit::Return => exits.returns.push(terminator.values),
            Exit::TailCall(function) => exits.tails.push(function),
            Exit::Break => {
                let body = looping.expect("a break leaves a loop");
                self.breaks.entry(body).or_default().push(terminator.values);
            }
            Exit::Yield | Exit::Continue => {}
        }
        if matches!(terminator.exit, Exit::Return | Exit::Break | Exit::Yield) {
            exits.tuples.push(terminator.values);
        }
    }

    /// Returns every fact that a function's returns could have. The tags are
    /// the constants in any tuple as wide as the function's result, and the
    /// slots are all the counted ones.
    fn candidates(&self, source: &Program, exits: &Exits) -> HashSet<Unused> {
        let mut facts = HashSet::default();
        let Some(&first) = exits.returns.first() else {
            return facts;
        };
        let classes: Vec<_> = source
            .values(first)
            .iter()
            .map(|&value| source.class(value))
            .collect();
        for &values in &exits.tuples {
            let values = source.values(values);
            if values.len() != classes.len() {
                continue;
            }
            for (tag, &known) in values.iter().enumerate() {
                let Some(value) = self.constants[known.index()] else {
                    continue;
                };
                for (slot, &class) in classes.iter().enumerate() {
                    if managed(class) {
                        facts.insert(Unused { tag, value, slot });
                    }
                }
            }
        }
        facts
    }

    fn holds(&self, source: &Program, unclaimed: &Unclaimed, fact: Unused, values: Range) -> bool {
        let values = source.values(values);
        let (tag, slot) = (values[fact.tag], values[fact.slot]);
        if self.constants[tag.index()].is_some_and(|known| known != fact.value)
            || unclaimed.is_immortal(slot)
        {
            return true;
        }
        match (self.places[tag.index()], self.places[slot.index()]) {
            (Some((first, tag)), Some((other, slot))) if first == other => self.produces(
                source,
                unclaimed,
                first,
                Unused {
                    tag,
                    value: fact.value,
                    slot,
                },
            ),
            _ => false,
        }
    }

    /// Returns whether `fact` holds for the results of an operation, given its
    /// first result.
    fn produces(
        &self,
        source: &Program,
        unclaimed: &Unclaimed,
        first: ValueId,
        fact: Unused,
    ) -> bool {
        match self.producers.get(&first) {
            Some(Op::Call { function, .. }) => self
                .returns
                .get(function.index())
                .is_some_and(|facts| facts.contains(&fact)),
            Some(&Op::If {
                then_region,
                else_region,
                ..
            }) => [then_region, else_region].into_iter().all(|arm| {
                source.region(arm).terminator.is_none_or(|terminator| {
                    terminator.exit != Exit::Yield
                        || self.holds(source, unclaimed, fact, terminator.values)
                })
            }),
            Some(Op::Loop { body, .. }) => self.breaks.get(body).is_none_or(|breaks| {
                breaks
                    .iter()
                    .all(|&values| self.holds(source, unclaimed, fact, values))
            }),
            _ => false,
        }
    }
}
