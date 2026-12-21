//! Post-tested row maps. The inner path can update a buffer and yield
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
    let (end, step, updates) = back_edge(p, defs, body, index)?;
    let (state, coords) = params.split_at(params.len() - 2);
    if params.len() != updates.len() {
        return None;
    }
    let (changes, rollover_values) = updates.split_at(state.len());
    let grid = rollover(p, defs, body, coords, rollover_values, 2)?;
    let mut changes = changes.to_vec();
    let local = locals(p, body);
    if [end, grid.width]
        .iter()
        .any(|v| local.contains(v) || params.contains(v) || *v == index)
    {
        return None;
    }
    let leaf = active(p, defs, body, index, grid, &local, &mut changes)?;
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
    if leaf != body {
        indices.push(step);
    }
    let (first, map) = scan(p, body, leaf, index, end, local, &indices)?;
    Some((
        first,
        Row {
            map,
            grid: Some(grid),
            upper: None,
            post: Some(carried),
        },
    ))
}

fn locals(p: &Program, body: RegionId) -> FxHashSet<ValueId> {
    let mut local = FxHashSet::default();
    for (_, results) in p.walk_within(body) {
        local.extend(results.iter().copied());
    }
    local
}

fn back_edge<'a>(
    p: &'a Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
) -> Option<(ValueId, ValueId, &'a [ValueId])> {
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
    let (&step, state) = p.values(exit.values).split_first()?;
    if exit.exit != Exit::Continue
        || p.walk(body).nth_back(1)?.1 != [*condition]
        || !p.ops(*else_region).is_empty()
        || step != left
        || !plus_one(defs, step, index)
        || !p.class(index).fits(W, p.word())
        || !p.class(index).fits(p.class(step), p.word())
        || !p.class(end).fits(W, p.word())
    {
        return None;
    }
    Some((end, step, state))
}

// Follow only tests whose outcomes cannot change before the last
// column. Substitute each selected yield in the loop-carried state.
fn active(
    p: &Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
    grid: Grid,
    local: &FxHashSet<ValueId>,
    changes: &mut [ValueId],
) -> Option<RegionId> {
    let mut region = body;
    loop {
        let len = p.ops(region).len() - if region == body { 3 } else { 0 };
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
    body: RegionId,
    leaf: RegionId,
    index: ValueId,
    end: ValueId,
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
    let stop = p.ops(leaf).len() - if leaf == body { 3 } else { 0 };
    if at >= stop || !p.ops(leaf)[at + 1..stop].iter().all(pure) {
        return None;
    }
    let walk = Walk::store(index, end, p.ops(leaf)[at])?;
    walk.format?;
    for id in indices {
        local.remove(id);
    }
    for (op, outs) in p.walk(leaf).take(at + 1) {
        if (leaf != body && matches!(op, Op::Compare { .. }))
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
