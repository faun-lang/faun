//! Row maps with an entry or exit test. The inner path can update a buffer and yield
//! its handle through several joins, or simply store on every iteration.
use super::{
    Batch, Definitions, Exit, FxHashSet, Grid, Map, Op, Program, RegionId, Relation, Row, ValueId,
    W, Walk, border, plus_one, pure, rollover,
};

pub(super) fn read(
    p: &Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
    params: &[ValueId],
) -> Option<(ValueId, Row)> {
    let pass = iteration(p, defs, body, index)?;
    let (state, coords) = params.split_at(params.len() - 2);
    if params.len() != pass.updates.len() {
        return None;
    }
    let (changes, rollover_values) = pass.updates.split_at(state.len());
    let grid = rollover(p, defs, pass.region, coords, rollover_values, pass.tail)?;
    let mut changes = changes.to_vec();
    let local = locals(p, body);
    if [pass.end, grid.width]
        .iter()
        .any(|v| local.contains(v) || params.contains(v) || *v == index)
    {
        return None;
    }
    let leaf = active(p, defs, &pass, index, grid, &local, &mut changes)?;
    let mut indices = vec![grid.column];
    let mut carried = vec![];
    for (&param, change) in state.iter().zip(changes) {
        if change != param {
            if p.class(param) != W || p.class(change) != W || !plus_one(defs, change, param) {
                return None;
            }
            indices.push(param);
        }
        carried.push((param, change != param));
    }
    if leaf != pass.region {
        indices.push(pass.step);
    }
    let (first, map) = scan(p, &pass, leaf, index, local, &indices)?;
    Some((
        first,
        Row {
            map: map.bound_row(p, grid),
            grid: Some(grid),
            upper: None,
            post: Some(carried),
        },
    ))
}

impl Map {
    fn bound_row(mut self, p: &Program, grid: Grid) -> Self {
        use super::super::{high, word_limit};
        // The entry guard leaves the last column to the scalar loop.
        // Clamps can only shorten the run. Invariant expressions never
        // advance, so only the varying narrow coordinates need a check.
        let last_column = high(p, grid.width).saturating_sub(1);
        let n = last_column.min(high(p, self.walk.end));
        self.row_limit = Some(n);
        let columns = self.column_limits(p, grid.column, last_column);
        self.group_reads(p, &columns);
        self.narrow.retain(|&(out, paired)| {
            let max = word_limit(p.class(out));
            if columns.contains_key(&out) {
                return false;
            }
            let room = max - high(p, out);
            n > room >> u32::from(paired)
        });
        self
    }

    // Bound the untruncated coordinate at every lane by propagating
    // column + n <= width - 1 through the actual replayed expressions.
    // In particular a doubled column advances twice as fast, while a
    // halved column and its neighbors advance only every other lane.
    fn column_limits(
        &self,
        p: &Program,
        column: ValueId,
        last: u64,
    ) -> super::super::HashMap<ValueId, u64> {
        use super::super::{Binary, Direction, HashMap};
        let mut limits = HashMap::default();
        if self.narrow.is_empty() {
            return limits;
        }
        limits.insert(column, last);
        for &(op, out) in &self.addresses {
            let bound = match op {
                Op::Convert { value }
                | Op::Binary {
                    op: Binary::Monus,
                    left: value,
                    ..
                } => limits.get(&value).copied(),
                Op::Shift {
                    value,
                    direction,
                    by: 1,
                } => limits.get(&value).and_then(|&n| match direction {
                    Direction::Up => n.checked_mul(2),
                    Direction::Down => Some(n / 2),
                }),
                Op::Binary {
                    op: Binary::Add,
                    left,
                    right,
                } => [(left, right), (right, left)]
                    .into_iter()
                    .find_map(|(base, by)| limits.get(&base)?.checked_add(p.constant_value(by)?)),
                _ => None,
            };
            if let Some(n) = bound
                && n <= super::super::word_limit(p.class(out))
            {
                limits.insert(out, n);
            }
        }
        limits
    }
}

fn locals(p: &Program, body: RegionId) -> FxHashSet<ValueId> {
    let mut local = FxHashSet::default();
    for (_, results) in p.walk_within(body) {
        local.extend(results.iter().copied());
    }
    local
}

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
    let (region, end, back, tail) = if let Some((end, region)) = super::header(p, body, index) {
        (region, end, region, 0)
    } else {
        let (end, back) = back_edge(p, defs, body)?;
        (body, end, back, 2)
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
        Op::If {
            condition,
            else_region,
            ..
        },
        _,
    ) = p.walk(body).next_back()?
    else {
        return None;
    };
    let Op::Compare {
        relation: Relation::Equal,
        left,
        right: end,
    } = defs.op(*condition)?
    else {
        return None;
    };
    let exit = p.region(*else_region).terminator?;
    if p.walk(body).nth_back(1)?.1 != [*condition]
        || !p.ops(*else_region).is_empty()
        || p.values(exit.values).first()? != &left
    {
        return None;
    }
    Some((end, *else_region))
}

// Follow only tests whose outcomes cannot change before the last
// column. Substitute each selected yield in the loop-carried state.
fn active(
    p: &Program,
    defs: &Definitions<'_>,
    pass: &Iteration<'_>,
    index: ValueId,
    grid: Grid,
    local: &FxHashSet<ValueId>,
    changes: &mut [ValueId],
) -> Option<RegionId> {
    let mut region = pass.region;
    loop {
        let len = pass.prefix(p, region);
        if p.ops(region)[..len]
            .iter()
            .any(|op| matches!(op, Op::Store { .. }))
        {
            return Some(region);
        }
        let Some((_, outs)) = p
            .walk(region)
            .take(len)
            .find(|(op, _)| matches!(op, Op::If { .. }))
        else {
            return Some(region);
        };
        if !p
            .walk(region)
            .take(len)
            .all(|(op, results)| pure(op) || results == outs)
        {
            return None;
        }
        let (arm, base, bound) = border(p, defs, *outs.first()?, index, local)?;
        grid.check(p, defs, base, bound)?;
        let values = p.yielded(arm)?;
        for change in changes.iter_mut() {
            if let Some(i) = outs.iter().position(|v| v == change) {
                *change = *values.get(i)?;
            }
        }
        region = arm;
    }
}

fn scan(
    p: &Program,
    pass: &Iteration<'_>,
    leaf: RegionId,
    index: ValueId,
    mut local: FxHashSet<ValueId>,
    indices: &[ValueId],
) -> Option<(ValueId, Map)> {
    let &[first] = p.walk(leaf).next()?.1 else {
        return None;
    };
    let at = p
        .ops(leaf)
        .iter()
        .position(|op| matches!(op, Op::Store { .. }))?;
    let stop = pass.prefix(p, leaf);
    if at >= stop || !p.ops(leaf)[at + 1..stop].iter().all(pure) {
        return None;
    }
    let walk = Walk::store(index, pass.end, p.ops(leaf)[at])?;
    walk.format?;
    for id in indices {
        local.remove(id);
    }
    for (op, outs) in p.walk(leaf).take(at + 1) {
        if (leaf != pass.region && matches!(op, Op::Compare { .. }))
            || p.operands(op).any(|v| local.contains(&v))
        {
            return None;
        }
        for out in outs {
            local.remove(out);
        }
    }
    let map = Map::scan(
        p,
        Batch::Sixteen,
        walk,
        p.walk(leaf).take(at),
        vec![],
        indices,
    )?;
    Some((first, map))
}
