//! Vectorize a map over a grid after entering its active interval.
//! The loop carries a column, and often a row, beside its index. Stop
//! before rollover and resume the scalar loop for all borders, partial
//! batches, failed bounds checks and unsafe overlap.

use rustc_hash::FxHashSet;

use super::{
    Batch, Beside, Binary, Builder, Chunk, Class, Definitions, Exit, Map, Op, Program, Rebuild,
    RegionId, Relation, Target, ValueId, W, Walk,
};

pub(super) struct Row {
    /// Loop parameters between the index and the coordinates, and whether
    /// they advance with the index.
    state: Vec<(ValueId, bool)>,
    map: Map,
    grid: Grid,
}

#[derive(Clone, Copy)]
struct Grid {
    column: ValueId,
    width: ValueId,
    row: Option<ValueId>,
}

impl Row {
    fn run_length(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        zero: ValueId,
        one: ValueId,
    ) -> (ValueId, ValueId) {
        let index = r.value(self.map.walk.index);
        let end = r.value(self.map.walk.end);
        // Saturating distances turn out-of-range starts into empty runs.
        // A single test after rounding covers either exhausted dimension.
        let mut count = b.binary_at(W, Binary::Monus, end, index);
        let columns = b.binary_at(
            W,
            Binary::Monus,
            r.value(self.grid.width),
            r.value(self.grid.column),
        );
        let shorter = b.compare(Relation::Less, count, columns);
        let shorter = b.convert(Class::fixed(1), shorter);
        count = b.select(shorter, count, columns);
        // The scalar loop takes the last column, which updates the
        // coordinates, and the last round, so subtract once from the
        // shorter distance.
        count = b.binary(Binary::Monus, count, one);
        let mask = b.constant(W, !(self.map.lanes() - 1));
        let n = b.binary(Binary::And, count, mask);
        let mut refused = vec![b.compare(Relation::Equal, n, zero)];
        // The end may have one more bit than the loop parameter.
        if !b.class(end).fits(b.class(index), r.source().word()) {
            let max = b.constant(W, super::word_limit(b.class(index)));
            refused.push(b.compare(Relation::Less, max, end));
        }
        (super::any(b, refused), n)
    }

    pub(super) fn emit(&self, r: &Rebuild<'_>, b: &mut Builder, chunks: &mut Vec<Chunk>) {
        let index = r.value(self.map.walk.index);

        let zero = b.constant(W, 0);
        let one = b.constant(W, 1);
        let (refused, n) = self.run_length(r, b, zero, one);
        // Avoid checking every source address on each scalar tail pixel.
        b.unless(refused, |b| {
            let mut refused = Vec::new();
            let (dest, n) = self.map.guard(r, b, &mut refused, n, one);
            let refused = super::any(b, refused);
            b.if_(
                refused,
                &[],
                |b| b.yield_(&[]),
                |b| {
                    let target = Target { dest, ramp: None };
                    self.map.batches(r, b, chunks, target, zero, n);
                    let advance = |b: &mut Builder, v| {
                        let sum = b.binary_at(W, Binary::Add, v, n);
                        b.convert(b.class(v), sum)
                    };
                    let mut args = vec![advance(b, index)];
                    for &(param, step) in &self.state {
                        let value = r.value(param);
                        args.push(if step { advance(b, value) } else { value });
                    }
                    args.push(advance(b, r.value(self.grid.column)));
                    args.extend(self.grid.row.map(|row| r.value(row)));
                    b.continue_(&args);
                },
            );
        });
    }
}

pub(super) fn plus_one(defs: &Definitions<'_>, value: ValueId, base: ValueId) -> bool {
    matches!(defs.op(value), Some(Op::Binary { op: Binary::Add, left, right })
        if left == base && matches!(defs.op(right), Some(Op::Constant { value: 1 })))
}

/// One round of a loop over an index, tested where it begins or ends.
struct Iteration<'a> {
    end: ValueId,
    step: ValueId,
    updates: &'a [ValueId],
    region: RegionId,
    // Instructions following the coordinate rollover.
    tail: usize,
}

impl Iteration<'_> {
    fn prefix(&self, p: &Program, region: RegionId) -> usize {
        p.ops(region).len()
            - if self.region == region {
                self.tail + 1
            } else {
                0
            }
    }
}

fn iteration<'a>(
    p: &'a Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
) -> Option<Iteration<'a>> {
    let (end, region, back, tail) = if let Some((end, region)) = header(p, body, index) {
        (end, region, region, 0)
    } else {
        let (end, back) = back_edge(p, defs, body)?;
        (end, body, back, 2)
    };
    let exit = p.region(back).terminator?;
    let (&step, updates) = p.values(exit.values).split_first()?;
    if exit.exit != Exit::Continue
        || !plus_one(defs, step, index)
        || !p.class(index).fits(W, p.word())
        || !p.class(index).fits(p.class(step), p.word())
        || !p.class(end).fits(W, p.word())
    {
        return None;
    }
    Some(Iteration {
        end,
        step,
        updates,
        region,
        tail,
    })
}

fn back_edge(p: &Program, defs: &Definitions<'_>, body: RegionId) -> Option<(ValueId, RegionId)> {
    let (
        &Op::If {
            condition,
            then_region,
            else_region,
        },
        _,
    ) = p.walk(body).next_back()?
    else {
        return None;
    };
    let Op::Compare {
        relation,
        left,
        right: end,
    } = defs.op(condition)?
    else {
        return None;
    };
    let [again, _] = super::index_arms(relation, then_region, else_region)?;
    let exit = p.region(again).terminator?;
    if p.walk(body).nth_back(1)?.1 != [condition]
        || !p.ops(again).is_empty()
        || p.values(exit.values).first()? != &left
    {
        return None;
    }
    Some((end, again))
}

fn rollover(
    p: &Program,
    defs: &Definitions<'_>,
    region: RegionId,
    coords: &[ValueId],
    updated: &[ValueId],
    tail: usize,
) -> Option<Grid> {
    let (&column, rows) = coords.split_first()?;
    let (last, results) = p.walk(region).nth_back(tail)?;
    let Op::If {
        condition,
        else_region,
        ..
    } = *last
    else {
        return None;
    };
    let Op::Compare {
        relation: Relation::Equal,
        left,
        right: width,
    } = defs.op(condition)?
    else {
        return None;
    };
    if results != updated
        || !plus_one(defs, left, column)
        || !p.ops(else_region).is_empty()
        || p.yielded(else_region)?.split_first()? != (&left, rows)
        || !p.class(column).fits(W, p.word())
        || !p.class(width).fits(p.class(column), p.word())
        || !p.class(width).fits(p.class(left), p.word())
    {
        return None;
    }

    Some(Grid {
        column,
        width,
        row: rows.first().copied(),
    })
}

fn border(
    p: &Program,
    defs: &Definitions<'_>,
    branch: Op,
    index: ValueId,
    local: &FxHashSet<ValueId>,
) -> Option<(RegionId, ValueId, Option<ValueId>)> {
    let Op::If {
        condition,
        then_region,
        else_region,
    } = branch
    else {
        return None;
    };
    let Op::Compare {
        relation,
        left,
        right,
    } = defs.op(condition)?
    else {
        return None;
    };
    let constant = |v| matches!(defs.op(v), Some(Op::Constant { .. }));
    Some(match relation {
        Relation::Equal if matches!(defs.op(right), Some(Op::Constant { value: 0 })) => {
            (else_region, left, None)
        }
        Relation::Less
            if constant(right)
                && (left == index || !matches!(defs.op(left), Some(Op::Binary { .. }))) =>
        {
            (else_region, left, None)
        }
        Relation::Less if constant(left) => (then_region, right, None),
        Relation::Less | Relation::Equal => {
            // Whether the column is before the last, or is the last.
            let (base, width) = before_last(p, defs, left, right)?;
            let inside = match relation {
                Relation::Less => then_region,
                _ => else_region,
            };
            (!local.contains(&width)).then_some((inside, base, Some(width)))?
        }
        Relation::FloatNotAbove(_) => return None,
    })
}

/// The coordinate and width that comparing `left` with `right` asks about:
/// `x + 1` with `width`, or `x` with `width - 1`.
fn before_last(
    p: &Program,
    defs: &Definitions<'_>,
    left: ValueId,
    right: ValueId,
) -> Option<(ValueId, ValueId)> {
    if let Some(Op::Binary {
        op: Binary::Monus | Binary::Sub,
        left: width,
        right: one,
    }) = defs.op(right)
        && p.constant_value(one) == Some(1)
    {
        return Some((left, width));
    }
    let Op::Binary { left: base, .. } = defs.op(left)? else {
        return None;
    };
    (plus_one(defs, left, base) && p.class(right).fits(p.class(left), p.word()))
        .then_some((base, right))
}

const fn pure(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::Convert { .. }
            | Op::Compare { .. }
            | Op::Shift { .. }
            | Op::Binary {
                op: Binary::Add,
                ..
            }
    )
}

fn locals(p: &Program, body: RegionId) -> FxHashSet<ValueId> {
    let mut local = FxHashSet::default();
    for (_, results) in p.walk_within(body) {
        local.extend(results.iter().copied());
    }
    local
}

/// Where the index ends and the arm for every index before it, where a
/// loop starts each round with nothing but that test.
fn header(p: &Program, body: RegionId, index: ValueId) -> Option<(ValueId, RegionId)> {
    let [
        Op::Compare {
            relation,
            left,
            right: end,
        },
        Op::If {
            condition,
            then_region,
            else_region,
        },
    ] = *p.ops(body)
    else {
        return None;
    };
    let [region, _] = super::index_arms(relation, then_region, else_region)?;
    (left == index && p.walk(body).next()?.1 == [condition]).then_some((end, region))
}

impl Grid {
    fn check(
        self,
        p: &Program,
        defs: &Definitions<'_>,
        mut base: ValueId,
        bound: Option<ValueId>,
    ) -> Option<()> {
        while let Some(Op::Convert { value }) = defs.op(base) {
            if !p.class(self.width).fits(p.class(base), p.word()) {
                return None;
            }
            base = value;
        }
        if base != self.column && Some(base) != self.row || bound.is_some_and(|v| v != self.width) {
            return None;
        }
        Some(())
    }
}

/// A map over a grid in the loop of `body`, and the first value written
/// where it is entered.
pub(super) fn read(
    p: &Program,
    defs: &Definitions<'_>,
    body: RegionId,
    batch: Batch,
) -> Option<(ValueId, Row)> {
    let (&index, params) = p.values(p.region(body).params).split_first()?;
    let pass = iteration(p, defs, body, index)?;
    let (states, grid) = coordinates(p, defs, &pass, params)?;
    let (state, changes) = (&params[..states], &pass.updates[..states]);
    let local = locals(p, body);
    let changes_in = |v: &ValueId| local.contains(v) || params.contains(v) || *v == index;
    if [pass.end, grid.width].iter().any(changes_in) {
        return None;
    }
    let late = late_store(p, &pass);
    let test = Borders {
        index,
        grid,
        local: &local,
        late: late.is_some(),
    };
    let mut followed = changes.to_vec();
    followed.extend(late.as_ref().map(|late| late.value));
    let leaf = active(p, defs, &pass, test, &mut followed)?;
    let state = advancing(p, defs, state, &followed)?;
    let mut indices = vec![grid.column];
    indices.extend(state.iter().filter(|(_, steps)| *steps).map(|&(v, _)| v));
    if leaf != pass.region {
        indices.push(pass.step);
    }
    let (ops, store) = match late {
        Some(late) if leaf != pass.region => late.chosen(p, leaf, *followed.last()?),
        _ => stored(p, &pass, leaf)?,
    };
    let walk = Walk::store(index, pass.end, store)?;
    if walk.format.is_some() && batch != Batch::Sixteen || !in_step(p, &ops, local, &indices) {
        return None;
    }
    let &[first] = p.walk(leaf).next()?.1 else {
        return None;
    };
    let map = Map::scan(p, batch, walk, ops, Beside::indices(&indices))?;
    Some((first, Row { state, map, grid }))
}

/// The grid whose coordinates end `params`, all chosen by one branch, and
/// how many of `params` come before them.
fn coordinates(
    p: &Program,
    defs: &Definitions<'_>,
    pass: &Iteration<'_>,
    params: &[ValueId],
) -> Option<(usize, Grid)> {
    let coordinates = p.walk(pass.region).nth_back(pass.tail)?.1.len();
    let states = params.len().checked_sub(coordinates)?;
    let updated = pass.updates.get(states..)?;
    let grid = rollover(p, defs, pass.region, &params[states..], updated, pass.tail)?;
    Some((states, grid))
}

/// Each of `state` and whether it steps with the index, where it either
/// does or stays as it is.
fn advancing(
    p: &Program,
    defs: &Definitions<'_>,
    state: &[ValueId],
    changes: &[ValueId],
) -> Option<Vec<(ValueId, bool)>> {
    state
        .iter()
        .zip(changes)
        .map(|(&param, &change)| {
            let steps = change != param;
            let word = p.class(param) == W && p.class(change) == W;
            (!steps || word && plus_one(defs, change, param)).then_some((param, steps))
        })
        .collect()
}

type Written<'a> = (&'a Op, &'a [ValueId]);

/// A store after the border tests of what they choose, where a border
/// keeps the old element by choosing it.
struct Late<'a> {
    value: ValueId,
    store: Op,
    /// What the round writes between the tests and the store.
    address: Vec<Written<'a>>,
}

impl<'a> Late<'a> {
    /// What works out `value` in `leaf` and stores it.
    fn chosen(self, p: &'a Program, leaf: RegionId, value: ValueId) -> (Vec<Written<'a>>, Op) {
        let mut store = self.store;
        if let Op::Store { value: stored, .. } = &mut store {
            *stored = value;
        }
        (p.walk(leaf).chain(self.address).collect(), store)
    }
}

fn late_store<'a>(p: &'a Program, pass: &Iteration<'_>) -> Option<Late<'a>> {
    let mut ops = p.walk(pass.region).take(pass.prefix(p, pass.region));
    let value = ops.find_map(|(op, results)| match (op, results) {
        (Op::If { .. }, &[value]) => Some(value),
        _ => None,
    })?;
    let mut address = vec![];
    let store = loop {
        match ops.next()? {
            (&store @ Op::Store { value: stored, .. }, _) if stored == value => break store,
            written if pure(written.0) => address.push(written),
            _ => return None,
        }
    };
    ops.all(|(op, _)| pure(op)).then_some(Late {
        value,
        store,
        address,
    })
}

/// What decides whether a test is of a border.
#[derive(Clone, Copy)]
struct Borders<'a> {
    index: ValueId,
    grid: Grid,
    /// What the loop writes.
    local: &'a FxHashSet<ValueId>,
    /// Whether the store comes after the tests.
    late: bool,
}

/// Follow only tests whose outcomes cannot change before the last column,
/// to the region that works out the element: the one that stores it, or
/// where no border chooses what a late store writes, the last of `followed`.
/// Substitute each selected yield there, among the loop-carried state.
fn active(
    p: &Program,
    defs: &Definitions<'_>,
    pass: &Iteration<'_>,
    test: Borders<'_>,
    followed: &mut [ValueId],
) -> Option<RegionId> {
    let mut region = pass.region;
    loop {
        let round = || p.walk(region).take(pass.prefix(p, region));
        let mut branches = round().filter(|(op, outs)| {
            matches!(op, Op::If { .. })
                && (!test.late || followed.last().is_some_and(|value| outs.contains(value)))
        });
        let stores = round().any(|(op, _)| matches!(op, Op::Store { .. }));
        let Some((&branch, outs)) = branches.next().filter(|_| test.late || !stores) else {
            return Some(region);
        };
        if branches.next().is_some() {
            return None;
        }
        let inside = border(p, defs, branch, test.index, test.local)
            .filter(|&(_, base, bound)| test.grid.check(p, defs, base, bound).is_some());
        let Some((arm, ..)) = inside else {
            return test.late.then_some(region);
        };
        let values = p.yielded(arm)?;
        for value in followed.iter_mut() {
            if let Some(i) = outs.iter().position(|v| v == value) {
                *value = *values.get(i)?;
            }
        }
        region = arm;
    }
}

/// The store in `leaf` and what is written before it.
fn stored<'a>(
    p: &'a Program,
    pass: &Iteration<'_>,
    leaf: RegionId,
) -> Option<(Vec<Written<'a>>, Op)> {
    let mut ops = p.walk(leaf).take(pass.prefix(p, leaf));
    let mut before = vec![];
    let store = loop {
        match ops.next()? {
            (&store @ Op::Store { .. }, _) => break store,
            written => before.push(written),
        }
    };
    ops.all(|(op, _)| pure(op)).then_some((before, store))
}

/// Whether `ops` read only what is there before the row or advances with
/// `indices`, and one another.
fn in_step(
    p: &Program,
    ops: &[Written<'_>],
    mut local: FxHashSet<ValueId>,
    indices: &[ValueId],
) -> bool {
    for id in indices {
        local.remove(id);
    }
    ops.iter().all(|(op, outs)| {
        let reads = p.operands(op).all(|v| !local.contains(&v));
        for out in *outs {
            local.remove(out);
        }
        reads
    })
}
