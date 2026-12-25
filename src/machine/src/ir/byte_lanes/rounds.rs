//! When a loop whose index grows by one each round ends.

use super::{Binary, Definitions, Exit, Op, Program, RegionId, Relation, ValueId, W};

/// The rounds of a loop, as far as each test of its index lets them go.
pub(super) struct Rounds<'a> {
    /// Where the index ends each way the loop is left. Every one is outside
    /// the loop.
    pub(super) ends: Vec<ValueId>,
    /// What the state beside the index becomes.
    pub(super) state: &'a [ValueId],
    /// What a round works out before the test that ends it.
    pub(super) ops: Vec<Defined<'a>>,
}

/// An operation and what it defines.
pub(super) type Defined<'a> = (&'a Op, &'a [ValueId]);

impl<'a> Rounds<'a> {
    /// A walk over two lists asks where each ends, at the head of a round:
    ///
    /// ```text
    /// loop(i): if i == n then break else if i < m then WORK else break
    /// ```
    ///
    /// A round before all the ends does the work and goes on.
    pub(super) fn read(p: &'a Program, defs: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let params = p.values(p.region(body).params);
        let &index = params.first()?;
        let mut ends = vec![];
        let mut ops = vec![];
        let mut region = body;
        while let Some(Head { end, inside }) = Head::read(p, region, index) {
            ends.push(end);
            // All but the test and its branch.
            ops.extend(p.walk(region).take(p.ops(region).len() - 2));
            region = inside;
        }
        ops.extend(p.walk(region));
        let state = if let Some((end, state)) = counted(p, defs, region, index) {
            ends.push(end);
            ops.truncate(ops.len() - 2);
            state
        } else {
            again(p, defs, region, index)?
        };
        let outside = |end: &ValueId| {
            !params.contains(end) && !p.walk(region).any(|(_, outs)| outs.contains(end))
        };
        (!ends.is_empty() && ends.iter().all(outside)).then_some(Self { ends, state, ops })
    }
}

/// A region that ends in a test of the index.
pub(super) struct Head {
    pub(super) end: ValueId,
    /// The arm for every index before the end.
    pub(super) inside: RegionId,
}

impl Head {
    pub(super) fn read(p: &Program, region: RegionId, index: ValueId) -> Option<Self> {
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
        ] = *p.ops(region)
        else {
            return None;
        };
        let (_, tested) = p.walk(region).nth(p.ops(region).len() - 2)?;
        let [inside, _] = index_arms(relation, then_region, else_region)?;
        (left == index && p.class(end).fits(W, p.word()) && tested == [condition])
            .then_some(Self { end, inside })
    }
}

/// The state passed on by a region that always goes on to the next index.
fn again<'a>(
    p: &'a Program,
    defs: &Definitions<'_>,
    region: RegionId,
    index: ValueId,
) -> Option<&'a [ValueId]> {
    let exit = p.region(region).terminator?;
    let (&step, state) = p.values(exit.values).split_first()?;
    (exit.exit == Exit::Continue
        && p.class(index).fits(W, p.word())
        && p.class(index).fits(p.class(step), p.word())
        && super::rows::plus_one(defs, step, index))
    .then_some(state)
}

/// The arms of a branch on whether an index is at or below its end, for
/// one before the end and for the end itself.
pub(super) const fn index_arms(
    relation: Relation,
    then_region: RegionId,
    else_region: RegionId,
) -> Option<[RegionId; 2]> {
    match relation {
        Relation::Equal => Some([else_region, then_region]),
        Relation::Less => Some([then_region, else_region]),
        Relation::FloatNotAbove(_) => None,
    }
}

/// Post-tested unit stride: where the index ends, and the state carried
/// beside it. The scalar loop takes the last step, so it can return anything.
pub(super) fn counted<'a>(
    p: &'a Program,
    defs: &Definitions<'_>,
    body: RegionId,
    index: ValueId,
) -> Option<(ValueId, &'a [ValueId])> {
    let [
        ..,
        Op::Compare {
            relation,
            left: step,
            right: end,
        },
        Op::If {
            condition,
            then_region,
            else_region,
        },
    ] = p.ops(body)
    else {
        return None;
    };
    let [again, done] = index_arms(*relation, *then_region, *else_region)?;
    let test = p.region(body).ops.range().end - 2;
    if p.values(p.results[test]) != [*condition]
        || !p.class(*end).fits(W, p.word())
        || p.class(index) == W && p.class(*step) != W
        || !p.class(index).fits(W, p.word())
        || !p.ops(*then_region).is_empty()
        || !p.ops(*else_region).is_empty()
    {
        return None;
    }
    let state = carried(p, done, again, *step)?;
    let Op::Binary {
        op: Binary::Add,
        left,
        right,
    } = defs.op(*step)?
    else {
        return None;
    };
    (left == index && p.constant_value(right) == Some(1)).then_some((*end, state))
}

fn carried(p: &Program, done: RegionId, again: RegionId, step: ValueId) -> Option<&[ValueId]> {
    let again = p.region(again).terminator?;
    let (next, state) = p.values(again.values).split_first()?;
    (p.region(done).terminator?.exit == Exit::Break
        && again.exit == Exit::Continue
        && *next == step)
        .then_some(state)
}
