//! A cell an `if` or a loop answers only to be destructured, answered as its
//! tag and the fields read of it.
//!
//! A definition answering a variant of several things, `Ok((perm, count,
//! r))` or `Err(Done)`, and the one call that matches it straight away, are
//! one loop once the definition is inlined: the loop builds a cell in an
//! arm and leaves with it, and what follows reads its tag and fields and
//! drops it. The cell is an allocation every time, and taking it apart is a
//! claim on each field and then the release of the cell, which gives every
//! field up again where it was the last holder.
//!
//! Where every `Break` of the loop, or every arm of the `if`, answers a cell
//! built there and read nowhere else, or a cell an inner `if` or loop
//! answers the same way, and what follows only reads the tag and fields of
//! it, the cell is never built: each arm answers the tag and the fields
//! that are read, and each read is the value answered for it. An arm whose
//! cell has another shape answers a stand-in nothing reads for a field it
//! lacks, as only a read under the right tag is ever made.
//!
//! A target holding its values in memory rather than registers, as the
//! 6502 does, carries a cell's one handle for less than its fields through
//! each `if` and loop they pass, so lowering asks for this only for a
//! target whose word is at least thirty-two bits.
//!
//! This runs before claims are placed, so a field answered is held as any
//! answer is, and given up on the way that does not read it, as releasing
//! the cell would have given it up.

use std::cell::RefCell;

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Exit, Op, Program, Range, RegionId, ShapeId, Terminator, ValueId};

/// The most fields read of one cell that are answered in its place: past
/// this, a loop carrying them all in registers costs more than the cell.
const MOST: usize = 8;

/// `source` with each cell that is answered only to be destructured
/// answered as its tag and fields.
#[must_use]
pub fn spread(source: &Program) -> Program {
    let found = Found::of(source);
    if found.slots.is_empty() {
        return source.clone();
    }
    rewrite::rebuild(
        source,
        &mut Spread {
            found,
            op_results: HashMap::default(),
            arms: Vec::new(),
            loops: Vec::new(),
        },
    )
}

/// One field read of a spread cell: the shape it is read at, its place in
/// that shape, and the class the shape holds it at.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Slot {
    shape: ShapeId,
    index: u32,
    class: Class,
}

/// Which cells are spread, and the fields read of each.
#[derive(Default)]
struct Found {
    /// The group of each cell that is spread: one an `if` or loop answers,
    /// or one built to be answered by one.
    group: HashMap<ValueId, usize>,
    /// The fields read of each group, in the order they are answered.
    slots: Vec<Vec<Slot>>,
    /// The instruction building each spread cell that is built, not
    /// answered by an inner `if` or loop.
    built: HashMap<ValueId, Op>,
}

/// What a program says of its values that deciding needs.
struct Facts<'a> {
    source: &'a Program,
    uses: Vec<usize>,
    /// How many uses of each value read its tag or a field.
    reads: Vec<usize>,
    /// What writes each value, and where among what it writes it is.
    writers: Vec<Option<(Op, usize)>>,
}

impl<'a> Facts<'a> {
    fn of(source: &'a Program) -> Self {
        let mut facts = Self {
            source,
            uses: source.use_counts(),
            reads: vec![0; source.values_count()],
            writers: vec![None; source.values_count()],
        };
        for body in source.functions().iter().filter_map(super::Function::body) {
            for (op, results) in source.walk_within(body) {
                if let Op::CellTag { cell } | Op::CellField { cell, .. } = *op {
                    facts.reads[cell.index()] += 1;
                }
                for (at, &result) in results.iter().enumerate() {
                    facts.writers[result.index()] = Some((*op, at));
                }
            }
        }
        facts
    }

    /// Every value answered at `at` by the `if` or loop `op`.
    fn op_results(&self, op: Op, at: usize) -> Vec<ValueId> {
        let source = self.source;
        let left = match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => [then_region, else_region]
                .into_iter()
                .filter_map(|arm| leaving(source, arm, Exit::Yield))
                .collect(),
            Op::Loop { body, .. } => breaks(source, body),
            _ => Vec::new(),
        };
        left.into_iter().map(|values| values[at]).collect()
    }

    /// Whether `value`, read only where it is answered, is a cell built
    /// for that, or one an inner `if` or loop answers so; each such added
    /// to `members`.
    fn built(&self, value: ValueId, members: &mut Vec<ValueId>) -> bool {
        if self.uses[value.index()] != 1 {
            return false;
        }
        let ok = match self.writers[value.index()] {
            Some((Op::Cell { .. }, _)) => true,
            Some((op @ (Op::If { .. } | Op::Loop { .. }), at)) => self
                .op_results(op, at)
                .into_iter()
                .all(|result| self.built(result, members)),
            _ => false,
        };
        if ok {
            members.push(value);
        }
        ok
    }
}

impl Found {
    fn of(source: &Program) -> Self {
        let facts = Facts::of(source);
        let mut found = Self::default();
        for body in source.functions().iter().filter_map(super::Function::body) {
            for (op, results) in source.walk_within(body) {
                if !matches!(op, Op::If { .. } | Op::Loop { .. }) {
                    continue;
                }
                for (at, &result) in results.iter().enumerate() {
                    found.consider(&facts, *op, at, result);
                }
            }
        }
        found
    }

    /// Spread `result`, answered at `at` by `op`, where it is read only for
    /// its tag and fields and every answer is built to be.
    fn consider(&mut self, facts: &Facts<'_>, op: Op, at: usize, result: ValueId) {
        let source = facts.source;
        let read = facts.reads[result.index()];
        if source.class(result) != Class::Cell || read == 0 || facts.uses[result.index()] != read {
            return;
        }
        let mut members = Vec::new();
        let built = facts
            .op_results(op, at)
            .into_iter()
            .all(|result| facts.built(result, &mut members));
        let Some(slots) = built.then(|| read_of(source, result)).flatten() else {
            return;
        };
        let group = self.slots.len();
        self.slots.push(slots);
        for member in members.into_iter().chain([result]) {
            self.group.insert(member, group);
            if let Some((op @ Op::Cell { .. }, _)) = facts.writers[member.index()] {
                self.built.insert(member, op);
            }
        }
    }
}

/// The fields read of `cell`, each once, where there are few enough and
/// each is one a stand-in can be made for.
fn read_of(source: &Program, cell: ValueId) -> Option<Vec<Slot>> {
    let mut slots: Vec<Slot> = Vec::new();
    for body in source.functions().iter().filter_map(super::Function::body) {
        for (op, _) in source.walk_within(body) {
            if let Op::CellField {
                cell: read,
                index,
                shape,
            } = *op
                && read == cell
            {
                let class =
                    source.shaped(shape)[usize::try_from(index).expect("a field index fits")];
                let slot = Slot {
                    shape,
                    index,
                    class,
                };
                if !slots.contains(&slot) {
                    slots.push(slot);
                }
            }
        }
    }
    let stands = slots.iter().all(|slot| slot.class != Class::Address);
    (stands && slots.len() <= MOST).then_some(slots)
}

/// What `region` forwards where it leaves by `exit`.
pub(super) fn leaving(source: &Program, region: RegionId, exit: Exit) -> Option<Vec<ValueId>> {
    let leaves = source.region(region).terminator?;
    (leaves.exit == exit).then(|| source.values(leaves.values).to_vec())
}

/// What each `Break` of the loop of `body` answers: those in its arms,
/// and not those of a loop within it, which leave that loop.
pub(super) fn breaks(source: &Program, body: RegionId) -> Vec<Vec<ValueId>> {
    let mut found = Vec::new();
    let mut regions = vec![body];
    while let Some(region) = regions.pop() {
        for (op, _) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                regions.extend([then_region, else_region]);
            }
        }
        found.extend(leaving(source, region, Exit::Break));
    }
    found
}

/// The rewrite: each spread answer written as its tag and fields.
struct Spread {
    found: Found,
    /// What the new program answers for each spread cell: its tag, then
    /// its group's fields in order.
    op_results: HashMap<ValueId, Vec<ValueId>>,
    /// For each `if` being written, innermost last, the group of each of
    /// its answers that is spread.
    arms: Vec<Vec<Option<usize>>>,
    /// The same for each loop being written.
    loops: Vec<Vec<Option<usize>>>,
}

impl Pass for Spread {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.branch(rebuild, b, condition, [then_region, else_region], results);
                true
            }
            Op::Loop { initial, body } => {
                self.looped(rebuild, b, initial, body, results);
                true
            }
            // Built where it is answered, from its fields.
            Op::Cell { .. } => self.found.group.contains_key(&results[0]),
            Op::CellTag { cell } => self.op_results.get(&cell).is_some_and(|values| {
                rebuild.stands_for(results[0], values[0]);
                true
            }),
            Op::CellField { cell, index, shape } => {
                self.field(rebuild, b, cell, index, shape, results[0])
            }
            _ => false,
        }
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let groups = match terminator.exit {
            Exit::Yield => self.arms.last(),
            Exit::Break => self.loops.last(),
            Exit::Continue | Exit::Return => None,
        };
        let Some(groups) = groups.filter(|groups| groups.iter().any(Option::is_some)) else {
            return false;
        };
        let groups = groups.clone();
        let source = rebuild.source();
        let mut values = Vec::new();
        for (&old, group) in source.values(terminator.values).iter().zip(groups) {
            match group {
                Some(group) => values.extend(self.rewrite_result(rebuild, b, old, group)),
                None => values.push(rebuild.value(old)),
            }
        }
        if terminator.exit == Exit::Yield {
            b.yield_(&values);
        } else {
            b.break_(&values);
        }
        true
    }
}

struct ResultPlan {
    groups: Vec<Option<usize>>,
    classes: Vec<Class>,
}

impl Spread {
    /// A read of a field of a spread cell: the value answered for it.
    fn field(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        cell: ValueId,
        index: u32,
        shape: ShapeId,
        result: ValueId,
    ) -> bool {
        let (Some(values), Some(&group)) =
            (self.op_results.get(&cell), self.found.group.get(&cell))
        else {
            return false;
        };
        let at = self.found.slots[group]
            .iter()
            .position(|slot| slot.shape == shape && slot.index == index)
            .expect("a flattened field read must have an assigned slot");
        let value = values[1 + at];
        let class = rebuild.source().class(result);
        let read = if b.class(value) == class {
            value
        } else {
            b.convert(class, value)
        };
        rebuild.stands_for(result, read);
        true
    }

    /// What an arm answers for the spread cell `old` of `group`: the tag
    /// and fields of the cell it built, or what an inner one answered.
    fn rewrite_result(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        old: ValueId,
        group: usize,
    ) -> Vec<ValueId> {
        if let Some(values) = self.op_results.get(&old) {
            return values.clone();
        }
        let source = rebuild.source();
        let Some(&Op::Cell { tag, fields, shape }) = self.found.built.get(&old) else {
            unreachable!(
                "a flattened result must come from a cell construction or an earlier flattening"
            );
        };
        let fields = source.values(fields);
        let mut values = vec![b.constant(Class::Word, u64::from(tag))];
        for slot in &self.found.slots[group] {
            values.push(if slot.shape == shape {
                rebuild.value(fields[usize::try_from(slot.index).expect("a field index fits")])
            } else {
                stand_in(b, slot.class)
            });
        }
        values
    }

    /// The classes `results` are answered at, and the group of each that
    /// is spread.
    fn result_plan(&self, source: &Program, results: &[ValueId]) -> ResultPlan {
        let groups: Vec<Option<usize>> = results
            .iter()
            .map(|result| self.found.group.get(result).copied())
            .collect();
        let mut classes = Vec::new();
        for (&result, group) in results.iter().zip(&groups) {
            match group {
                Some(group) => {
                    classes.push(Class::Word);
                    classes.extend(self.found.slots[*group].iter().map(|slot| slot.class));
                }
                None => classes.push(source.class(result)),
            }
        }
        ResultPlan { groups, classes }
    }

    /// Say what stands for each of `results`, answered as `fresh`.
    fn result(
        &mut self,
        rebuild: &Rebuild<'_>,
        results: &[ValueId],
        fresh: &[ValueId],
        groups: &[Option<usize>],
    ) {
        let mut fresh = fresh.iter().copied();
        for (&was, group) in results.iter().zip(groups) {
            match group {
                Some(group) => {
                    let values = fresh.by_ref().take(1 + self.found.slots[*group].len());
                    self.op_results.insert(was, values.collect());
                }
                None => rebuild.stands_for(
                    was,
                    fresh
                        .next()
                        .expect("the rebuilt call must return a value for each result"),
                ),
            }
        }
    }

    fn branch(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) {
        let ResultPlan { groups, classes } = self.result_plan(rebuild.source(), results);
        self.arms.push(groups.clone());
        let condition = rebuild.value(condition);
        let fresh = {
            // Both arms walk with this pass, one after the other.
            let pass = RefCell::new(&mut *self);
            b.if_(
                condition,
                &classes,
                |b| rebuild.region(b, arms[0], &[], &mut **pass.borrow_mut()),
                |b| rebuild.region(b, arms[1], &[], &mut **pass.borrow_mut()),
            )
        };
        self.arms.pop();
        self.result(rebuild, results, &fresh, &groups);
    }

    fn looped(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) {
        let source = rebuild.source();
        let ResultPlan { groups, classes } = self.result_plan(source, results);
        // A loop iterates at the classes it was written with.
        let params = source.values(source.region(body).params);
        let initial: Vec<ValueId> = rebuild
            .args(initial)
            .into_iter()
            .zip(params)
            .map(|(value, &param)| {
                let class = source.class(param);
                if b.class(value) == class {
                    value
                } else {
                    b.convert(class, value)
                }
            })
            .collect();
        self.loops.push(groups.clone());
        let fresh = b.loop_(&initial, &classes, |b, params| {
            rebuild.region(b, body, params, self);
        });
        self.loops.pop();
        self.result(rebuild, results, &fresh, &groups);
    }
}

/// A value of `class` nothing reads, answered for a field a cell lacks.
fn stand_in(b: &mut Builder, class: Class) -> ValueId {
    match class {
        Class::Buffer => {
            let shape = b.shape(&[]);
            b.buffer_empty(shape)
        }
        Class::Cell => {
            let shape = b.shape(&[]);
            b.cell(0, shape, &[])
        }
        Class::Natural | Class::Word | Class::Bounded(_) => b.constant(class, 0),
        Class::Address => unreachable!("no field read as an address is spread"),
    }
}
