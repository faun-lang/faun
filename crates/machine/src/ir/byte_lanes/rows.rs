//! Vectorize a guarded map after entering its active interval.
//! A flat map can also carry a column and optionally a row counter.
//! Stop before rollover and resume the scalar loop for all borders,
//! partial batches, failed bounds checks and unsafe overlap.

use rustc_hash::FxHashSet;

use super::{
    Batch, Binary, Builder, Chunk, Class, Definitions, Exit, Map, Op, Program, Rebuild, RegionId,
    Relation, ValueId, W, Walk, Width,
};

mod stencil;

pub(super) struct Row {
    // Extra loop parameters and whether they advance with the index.
    post: Option<Vec<(ValueId, bool)>>,
    map: Map,
    grid: Option<Grid>,
    upper: Option<ValueId>,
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
        // Leave the last column for the scalar counter update. An
        // explicit i + 1 < limit similarly excludes the final element.
        if let Some((at, limit)) = self
            .grid
            .map(|g| (g.column, g.width))
            .or_else(|| self.upper.map(|v| (self.map.walk.index, v)))
        {
            let at = r.value(at);
            let limit = r.value(limit);
            let columns = b.binary_at(W, Binary::Monus, limit, at);
            let inside = if self.post.is_some() {
                columns
            } else {
                b.binary(Binary::Monus, columns, one)
            };
            let shorter = b.compare(Relation::Less, count, inside);
            let shorter = b.convert(Class::fixed(1), shorter);
            count = b.select(shorter, count, inside);
        }
        // A post-tested loop reserves the final iteration of both
        // dimensions, so subtract once from the shorter distance.
        if self.post.is_some() {
            count = b.binary(Binary::Monus, count, one);
        }
        let mask = b.constant(W, !(self.map.lanes() - 1));
        let n = b.binary(Binary::And, count, mask);
        let mut bad = b.compare(Relation::Equal, n, zero);
        // The end may have one more bit than the loop parameter.
        if !b.class(end).fits(b.class(index), r.source().word()) {
            let max = b.constant(W, super::word_limit(b.class(index)));
            let wrap = b.compare(Relation::Less, max, end);
            bad = b.binary(Binary::Or, bad, wrap);
        }
        (bad, n)
    }

    pub(super) fn emit(&self, r: &Rebuild<'_>, b: &mut Builder, chunks: &mut Vec<Chunk>) {
        let index = r.value(self.map.walk.index);

        let zero = b.constant(W, 0);
        let one = b.constant(W, 1);
        let (bad, n) = self.run_length(r, b, zero, one);
        // Avoid checking every source address on each scalar tail pixel.
        b.unless(bad, |b| {
            let (bad, dest, n) = self.map.guard(r, b, zero, n, one);
            b.if_(
                bad,
                &[],
                |b| b.yield_(&[]),
                |b| {
                    self.map.batches(r, b, chunks, dest, zero, n);
                    let advance = |b: &mut Builder, v| {
                        let sum = b.binary_at(W, Binary::Add, v, n);
                        b.convert(b.class(v), sum)
                    };
                    let mut args = vec![advance(b, index)];
                    for &(param, step) in self.post.as_deref().unwrap_or_default() {
                        let value = r.value(param);
                        args.push(if step { advance(b, value) } else { value });
                    }
                    if let Some(grid) = self.grid {
                        args.push(advance(b, r.value(grid.column)));
                        if let Some(y) = grid.row {
                            args.push(r.value(y));
                        }
                    }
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
    /// Sums of the index and an invariant, made before a test that begins
    /// the round.
    positions: Vec<ValueId>,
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
    local: &FxHashSet<ValueId>,
) -> Option<Iteration<'a>> {
    let (end, region, back, tail, positions) =
        if let Some(header) = header(p, defs, body, index, local) {
            let region = skip_constants(p, defs, header.region)?;
            (header.end, region, region, 0, header.positions)
        } else {
            let (end, back) = back_edge(p, defs, body)?;
            (end, body, back, 2, vec![])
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
        positions,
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

// A lower bound stays true as the index advances. A row test is
// invariant until rollover. Record the upper bound for a flat map.
fn interior(
    p: &Program,
    defs: &Definitions<'_>,
    mut value: ValueId,
    index: ValueId,
    grid: Option<Grid>,
    local: &FxHashSet<ValueId>,
) -> Option<(RegionId, Option<ValueId>)> {
    let mut upper = None;
    loop {
        let (arm, base, bound) = border(p, defs, value, index, local)?;
        if let Some(g) = grid {
            g.check(p, defs, base, bound)?;
        } else {
            if base != index || bound.is_some() && upper.is_some() {
                return None;
            }
            upper = bound.or(upper);
        }
        let &[answer] = p.yielded(arm)? else {
            return None;
        };
        if !matches!(defs.op(answer), Some(Op::If { .. })) {
            return Some((arm, upper));
        }
        let (_, results) = p.walk(arm).next_back()?;
        if results != [answer] || !p.ops(arm).iter().rev().skip(1).all(pure) {
            return None;
        }
        value = answer;
    }
}

fn border(
    p: &Program,
    defs: &Definitions<'_>,
    value: ValueId,
    index: ValueId,
    local: &FxHashSet<ValueId>,
) -> Option<(RegionId, ValueId, Option<ValueId>)> {
    let Op::If {
        condition,
        then_region,
        else_region,
    } = defs.op(value)?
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
        Relation::Less if !local.contains(&right) => {
            let Op::Binary { left: base, .. } = defs.op(left)? else {
                return None;
            };
            if !plus_one(defs, left, base) || !p.class(right).fits(p.class(left), p.word()) {
                return None;
            }
            (then_region, base, Some(right))
        }
        _ => return None,
    })
}

const fn pure(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::Convert { .. }
            | Op::Compare { .. }
            | Op::Binary {
                op: Binary::Add,
                ..
            }
    )
}

pub(super) fn read(
    p: &Program,
    defs: &Definitions<'_>,
    body: RegionId,
    batch: Batch,
) -> Option<(ValueId, Row)> {
    let params = p.values(p.region(body).params);
    let (&index, coords) = params.split_first()?;
    if batch == Batch::Sixteen
        && coords.len() >= 2
        && let Some(row) = stencil::read(p, defs, body, index, coords)
    {
        return Some(row);
    }
    if coords.len() > 2 {
        return None;
    }
    byte_map(p, defs, body, batch, index, coords)
}

fn locals(p: &Program, body: RegionId) -> FxHashSet<ValueId> {
    let mut local = FxHashSet::default();
    for (_, results) in p.walk_within(body) {
        local.extend(results.iter().copied());
    }
    local
}

fn byte_map(
    p: &Program,
    defs: &Definitions<'_>,
    body: RegionId,
    batch: Batch,
    index: ValueId,
    coords: &[ValueId],
) -> Option<(ValueId, Row)> {
    let mut local = locals(p, body);
    local.extend(p.values(p.region(body).params).iter().copied());
    let pass = iteration(p, defs, body, index, &local)?;
    let Iteration { end, region, .. } = pass;
    let grid = match coords {
        [] => None,
        _ => Some(rollover(p, defs, region, coords, pass.updates, pass.tail)?),
    };
    if grid.is_some_and(|g| local.contains(&g.width)) || local.contains(&end) {
        return None;
    }
    let store = store(p, region, pass.tail + usize::from(grid.is_some()))?;
    let dest = store.dest;
    let (arm, upper) = interior(p, defs, store.value, index, grid, &local)?;
    let (&[stored], &[first]) = (p.yielded(arm)?, p.walk(arm).next()?.1) else {
        return None;
    };
    let mut indices = pass.positions;
    indices.push(pass.step);
    let ops = calculation(p, defs, arm, index, &indices, dest, local)?;
    indices.push(dest);
    let walk = Walk {
        index,
        end,
        dest,
        stored,
        offset: store.offset,
        format: None,
        cursor: None,
    };
    let map = Map::scan(p, batch, walk, ops, store.prefix, &indices)?;
    Some((
        first,
        Row {
            map,
            grid,
            upper,
            // A round tested where it ends has to leave one for the loop.
            post: (pass.tail > 0).then(Vec::new),
        },
    ))
}

// Splice a checked load into the straight-line calculation. Its
// comparison becomes a run guard. Failure executes the original arm,
// including whatever fallback the program supplied.
fn checked_reads(p: &Program, arm: RegionId) -> Option<Vec<(&Op, &[ValueId])>> {
    let mut ops = vec![];
    let mut body = p.walk(arm);
    while let Some((op, outs)) = body.next() {
        let &[out] = outs else {
            return None;
        };
        ops.push((op, outs));
        if !matches!(op, Op::Compare { .. }) {
            continue;
        }
        let (branch, results) = body.next()?;
        let Op::If {
            condition,
            then_region,
            ..
        } = branch
        else {
            return None;
        };
        if *condition != out || results.len() != 1 {
            return None;
        }
        let (load, loaded) = p.walk(*then_region).next_back()?;
        if !matches!(load, Op::Load { .. }) || loaded != p.yielded(*then_region)? {
            return None;
        }
        for (op, outs) in p.walk(*then_region).take(p.ops(*then_region).len() - 1) {
            if outs.len() != 1
                || !matches!(
                    op,
                    Op::Convert { .. } | Op::Binary { .. } | Op::Constant { .. }
                )
            {
                return None;
            }
            ops.push((op, outs));
        }
        ops.push((load, results));
    }
    Some(ops)
}

fn address_input(
    p: &Program,
    defs: &Definitions<'_>,
    op: Op,
    out: ValueId,
    local: &FxHashSet<ValueId>,
) -> Option<ValueId> {
    if let Op::Convert { value } = op
        && p.class(value).fits(p.class(out), p.word())
    {
        return Some(value);
    }
    if !matches!(p.class(out), Class::Address | W) {
        return None;
    }
    let invariant = |v| {
        !local.contains(&v)
            || matches!(defs.op(v), Some(Op::Convert{value}) if !local.contains(&value))
    };
    match op {
        Op::Convert { value } => Some(value),
        Op::Binary {
            op: Binary::Add,
            left,
            right,
        } if invariant(left) => Some(right),
        Op::Binary {
            op: Binary::Add,
            left,
            right,
        } if invariant(right) => Some(left),
        _ => None,
    }
}

struct Store {
    dest: ValueId,
    offset: super::Offset,
    value: ValueId,
    prefix: Vec<(Op, ValueId)>,
}

// The address calculation between the branch and store must be
// replayed when entering the vector path inside the branch.
fn store(p: &Program, region: RegionId, after: usize) -> Option<Store> {
    // The only effects on this path are the old byte read and its
    // replacement. The other arms of the border tests stay untouched.
    let mut prefix = vec![];
    let mut store = None;
    let mut loaded = false;
    let mut branch = None;
    for (&op, outs) in p.walk(region).take(p.ops(region).len() - after) {
        match op {
            Op::Load {
                width: Width::Byte, ..
            } if !loaded && branch.is_none() => loaded = true,
            Op::Store {
                width: Width::Byte,
                address,
                offset,
                value,
            } if store.is_none() => store = Some((address, offset, value)),
            Op::If { .. } if branch.is_none() && outs.len() == 1 => branch = Some(outs[0]),
            _ if pure(&op) => {
                if let Some(value) = branch
                    && store.is_none()
                {
                    if p.operands(&op).any(|v| v == value) {
                        return None;
                    }
                    prefix.push((op, outs[0]));
                }
            }
            _ => return None,
        }
    }

    let (dest, offset, value) = store?;
    (branch? == value).then_some(Store {
        dest,
        offset,
        value,
        prefix,
    })
}

/// The test a loop starts each round with.
struct Header {
    end: ValueId,
    /// The arm for every index before the end.
    region: RegionId,
    /// Sums of the index and an invariant, made before the test.
    positions: Vec<ValueId>,
}

fn header(
    p: &Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
    local: &FxHashSet<ValueId>,
) -> Option<Header> {
    let [
        ..,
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
    if left != index
        || p.walk(body).nth_back(1)?.1 != [condition]
        || !p.class(end).fits(W, p.word())
        || !p.class(index).fits(W, p.word())
    {
        return None;
    }
    Some(Header {
        end,
        region,
        positions: positions(p, defs, body, index, local)?,
    })
}

/// What `body` makes before its test, if only sums of `index` and an
/// invariant.
fn positions(
    p: &Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
    local: &FxHashSet<ValueId>,
) -> Option<Vec<ValueId>> {
    p.walk(body)
        .take(p.ops(body).len() - 2)
        .map(|(&op, outs)| match (op, outs) {
            (Op::Binary { .. }, &[out]) if p.class(out) == W => {
                (address_input(p, defs, op, out, local)? == index).then_some(out)
            }
            _ => None,
        })
        .collect()
}

fn skip_constants(p: &Program, defs: &Definitions<'_>, else_region: RegionId) -> Option<RegionId> {
    let mut region = else_region;
    while let Some(Op::If {
        condition,
        then_region,
        else_region,
    }) = p.ops(region).last()
        && let Some(Op::Constant { value }) = defs.op(*condition)
    {
        if !p.ops(region).iter().rev().skip(1).all(pure) {
            return None;
        }
        region = if value == 0 {
            *else_region
        } else {
            *then_region
        };
    }
    Some(region)
}

fn calculation<'a>(
    p: &'a Program,
    defs: &Definitions<'_>,
    arm: RegionId,
    index: ValueId,
    indices: &[ValueId],
    dest: ValueId,
    mut local: FxHashSet<ValueId>,
) -> Option<Vec<(&'a Op, &'a [ValueId])>> {
    let mut at = dest;
    while at != index {
        let op = defs.op(at)?;
        at = address_input(p, defs, op, at, &local)?;
    }
    let ops = checked_reads(p, arm)?;
    // Free operands of the map scanner must be invariant or unit stride.
    local.remove(&index);
    for at in indices {
        local.remove(at);
    }
    for (op, outs) in &ops {
        if p.operands(op).any(|v| local.contains(&v)) {
            return None;
        }
        if !matches!(op, Op::Compare { .. }) {
            local.remove(&outs[0]);
        }
    }
    Some(ops)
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
