//! Batch the interior of a row in a flat byte map. Enter only after the
//! scalar border tests succeed. Leave the last column, partial batches,
//! and any overlap that could observe an earlier write to the scalar loop.

use super::{
    Batch, Binary, Builder, Chunk, Class, Definitions, Exit, Map, Op, Program, Rebuild, RegionId,
    Relation, ValueId, W, Walk, Width,
};

pub(super) struct Row {
    map: Map,
    column: ValueId,
    row: ValueId,
    width: ValueId,
}

impl Row {
    pub(super) fn emit(&self, r: &Rebuild<'_>, b: &mut Builder, chunks: &mut Vec<Chunk>) {
        let index = r.value(self.map.walk.index);
        let column = r.value(self.column);
        let end = r.value(self.map.walk.end);
        let width = r.value(self.width);
        let zero = b.constant(W, 0);
        let one = b.constant(W, 1);
        let left = b.binary_at(W, Binary::Sub, end, index);
        let columns = b.binary_at(W, Binary::Sub, width, column);
        let inside = b.binary(Binary::Sub, columns, one);
        let shorter = b.compare(Relation::Less, left, inside);
        let shorter = b.convert(Class::fixed(1), shorter);
        let count = b.select(shorter, left, inside);
        let mask = b.constant(W, !(self.map.lanes() - 1));
        let n = b.binary(Binary::And, count, mask);
        let past = b.compare(Relation::Less, end, index);
        let valid = b.compare(Relation::Less, column, width);
        let invalid = b.compare(Relation::Equal, valid, zero);
        let past = b.binary(Binary::Or, past, invalid);
        let empty = b.compare(Relation::Equal, n, zero);
        let bad = b.binary(Binary::Or, past, empty);
        // Avoid checking every source address on each scalar tail pixel.
        b.unless(bad, |b| {
            let (bad, dest) = self.map.guard(r, b, zero, n, one);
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
                    let next = advance(b, index);
                    let x = advance(b, column);
                    b.continue_(&[next, x, r.value(self.row)]);
                },
            );
        });
    }
}

fn plus_one(defs: &Definitions<'_>, value: ValueId, base: ValueId) -> bool {
    matches!(defs.op(value), Some(Op::Binary { op: Binary::Add, left, right })
        if left == base && matches!(defs.op(right), Some(Op::Constant { value: 1 })))
}

fn step(
    p: &Program,
    defs: &Definitions<'_>,
    region: RegionId,
    params: [ValueId; 3],
) -> Option<(ValueId, ValueId)> {
    let [index, column, row] = params;
    let exit = p.region(region).terminator?;
    let [next, x, y] = *p.values(exit.values) else {
        return None;
    };
    if !p.class(index).fits(p.class(next), p.word())
        || exit.exit != Exit::Continue
        || !plus_one(defs, next, index)
    {
        return None;
    }
    let Op::If {
        condition,
        else_region,
        ..
    } = defs.op(x)?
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
    let (last, results) = p.walk(region).next_back()?;
    if !matches!(last, Op::If { .. })
        || results != [x, y]
        || !plus_one(defs, left, column)
        || !p.ops(else_region).is_empty()
        || p.yielded(else_region)? != [left, row]
        || !p.class(width).fits(p.class(column), p.word())
        || !p.class(width).fits(p.class(left), p.word())
    {
        return None;
    }

    Some((next, width))
}

// Follow the chain of border tests. Within a batch the row is
// unchanged and the column stays strictly between zero and width-1.
fn interior(
    p: &Program,
    defs: &Definitions<'_>,
    mut value: ValueId,
    column: ValueId,
    row: ValueId,
    width: ValueId,
) -> Option<RegionId> {
    let mut bounded = false;
    for _ in 0..4 {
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
        let (arm, base) = match relation {
            Relation::Equal if matches!(defs.op(right), Some(Op::Constant { value: 0 })) => {
                (else_region, left)
            }
            Relation::Less if right == width => {
                let Op::Binary { left: base, .. } = defs.op(left)? else {
                    return None;
                };
                if !plus_one(defs, left, base) || !p.class(width).fits(p.class(left), p.word()) {
                    return None;
                }
                (then_region, base)
            }
            _ => return None,
        };
        let original = match defs.op(base) {
            Some(Op::Convert { value }) if p.class(width).fits(p.class(base), p.word()) => value,
            _ => base,
        };
        if original == column {
            bounded |= relation == Relation::Less;
        } else if original != row {
            return None;
        }
        let &[answer] = p.yielded(arm)? else {
            return None;
        };
        if !matches!(defs.op(answer), Some(Op::If { .. })) {
            return bounded.then_some(arm);
        }
        let (_, results) = p.walk(arm).next_back()?;
        if results != [answer] || !p.ops(arm).iter().rev().skip(1).all(pure) {
            return None;
        }
        value = answer;
    }
    None
}

fn pure(op: &Op) -> bool {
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
    let [index, column, row] = *p.values(p.region(body).params) else {
        return None;
    };
    let [
        Op::Compare {
            relation: Relation::Equal,
            left,
            right: end,
        },
        Op::If {
            condition,
            else_region,
            ..
        },
    ] = *p.ops(body)
    else {
        return None;
    };
    if left != index
        || p.walk(body).next()?.1 != [condition]
        || !p.class(end).fits(p.class(index), p.word())
        || !p.class(index).fits(W, p.word())
    {
        return None;
    }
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
    let (next, width) = step(p, defs, region, [index, column, row])?;
    let mut local = rustc_hash::FxHashSet::default();
    local.extend([index, column, row]);
    for (_, outs) in p.walk_within(body) {
        local.extend(outs.iter().copied());
    }
    if local.contains(&width) || local.contains(&end) {
        return None;
    }
    // The only effects on this path are the old byte read and its
    // replacement. The other arms of the border tests stay untouched.
    let mut store = None;
    let mut load = None;
    let mut branch = None;
    for (&op, outs) in p.walk(region).take(p.ops(region).len() - 1) {
        match op {
            Op::Load {
                width: Width::Byte,
                address,
                offset,
            } if load.is_none() && branch.is_none() => load = Some((address, offset)),
            Op::Store {
                width: Width::Byte,
                address,
                offset,
                value,
            } if store.is_none() => store = Some((address, offset, value)),
            Op::If { .. } if branch.is_none() && outs.len() == 1 => branch = Some(outs[0]),
            _ if pure(&op) => (),
            _ => return None,
        }
    }

    let (dest, offset, value) = store?;
    let (old, read_offset) = load?;
    if offset != read_offset || branch? != value {
        return None;
    }
    // Use the address of the old byte, already available before the
    // branch. Both addresses must be base + (start + index).
    let strip = |v| match defs.op(v) {
        Some(Op::Convert { value })
            if matches!(
                (p.class(v), p.class(value)),
                (Class::Address, W) | (W, Class::Address)
            ) =>
        {
            value
        }
        _ => v,
    };
    let address = |v| {
        if p.class(strip(v)) != W {
            return None;
        }
        let Op::Binary {
            op: Binary::Add,
            left,
            right,
        } = defs.op(strip(v))?
        else {
            return None;
        };
        (p.class(left) == W).then_some((strip(left), right))
    };
    let (base, at) = address(dest)?;

    if address(old)? != (base, at) || local.contains(&base) || p.class(at) != W {
        return None;
    }
    let Op::Binary {
        op: Binary::Add,
        left: start,
        right: i,
    } = defs.op(at)?
    else {
        return None;
    };

    if local.contains(&start)
        || !matches!(defs.op(i),Some(Op::Convert{value}) if value==index && p.class(index).fits(p.class(i),p.word()))
    {
        return None;
    }
    let arm = interior(p, defs, value, column, row, width)?;
    let &[stored] = p.yielded(arm)? else {
        return None;
    };
    let &[first] = p.walk(arm).next()?.1 else {
        return None;
    };
    // The ordinary map scan treats free values as invariant. The only
    // varying inputs we let through advance by one.
    for (_, outs) in p.walk(arm) {
        for out in outs {
            local.remove(out);
        }
    }
    local.remove(&index);
    local.remove(&next);
    if p.ops(arm)
        .iter()
        .flat_map(|op| p.operands(op))
        .any(|v| local.contains(&v))
    {
        return None;
    }
    let walk = Walk {
        index,
        end,
        dest: old,
        stored,
        offset,
        format: None,
        cursor: None,
    };
    let map = Map::scan(p, batch, walk, arm, p.ops(arm).len(), vec![], &[old, next])?;
    Some((
        first,
        Row {
            map,
            column,
            row,
            width,
        },
    ))
}
