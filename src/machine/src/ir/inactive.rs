//! Slots a tuple leaves holding a filler while another holds a given tag.
//!
//! A tagged union is a tuple of a tag and slots, and a constructor fills
//! the slots it does not use with values laid out before the program runs:
//! the empty buffer, or a cell of no fields. So where a match on what a
//! call returns knows the tag, the slots of the other constructors hold
//! values whose claims count nothing, and releasing them there is work for
//! nothing. That is every `?` on a result that did not fail, whose error
//! carries a string.
//!
//! The facts are read from what reaches each tuple, not from types: a call
//! has what every return of its function has, to a fixed point, a branch
//! what both its arms yield, a loop what it breaks with. A slot holds a
//! filler under a tag where every tuple reaching it either holds another
//! constant tag, or a value laid out before the program runs in the slot,
//! or the slot and tag of a tuple with that fact itself.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::ownership::{Unclaimed, managed};
use super::{Exit, FunctionId, Op, Program, Range, RegionId, Relation, ValueId};

/// Where `tag` holds `value`, `slot` holds a value laid out before the
/// program runs.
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
    /// Each result of a call, branch or loop of several, with its first
    /// result and its place.
    places: Vec<Option<(ValueId, usize)>>,
    /// The operation each first result of several came from.
    producers: HashMap<ValueId, Op>,
    /// What each condition compares with a constant.
    equals: HashMap<ValueId, (ValueId, u64)>,
    /// What each loop breaks with, by its body.
    breaks: HashMap<RegionId, Vec<Range>>,
    /// What each function returns with, the functions it becomes, and
    /// every tuple it leaves a region with.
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

    /// Fewer facts hold each round, from all that might at first: a return
    /// through a call of its own function holds what the rest do.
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

    /// Whether `value` holds a value laid out before the program runs in
    /// the arm of a branch on `condition` that is `then` or not.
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
            // A buffer a loop builds may be the root of a region, which is
            // reset where it is released: on every path, filler or not.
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

    /// The tag a branch on `condition` knows and what it holds in the arm.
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

    /// Note `condition` as asking whether `left` is `right`, a constant.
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

    /// Note what `region` leaves with.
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

    /// Every fact a function's returns might have: a constant tag left
    /// with in any tuple as wide as what it returns, with each managed slot.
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

    /// Whether the tuple `values` has `fact`.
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

    /// Whether the results of the operation whose first is `first` have `fact`.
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
