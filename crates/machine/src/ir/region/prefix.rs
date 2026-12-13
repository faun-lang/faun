//! A parser returning the rest of its input alongside a node can use a
//! slice for the bytes scanned into that node. Do this before placing
//! claims so subsequent updates see the shared buffer.
use super::forest::{Forest, regions, sites};
use crate::ir::definitions::Definitions;
use crate::ir::rewrite::{self, Pass, Rebuild};
use crate::ir::{Binary, Builder, Class, Exit, Op, Program, RegionId, ValueId};
use rustc_hash::FxHashSet as Set;

#[derive(Default)]
struct Prefixes {
    loops: Set<RegionId>,
    appends: Set<ValueId>,
}

pub(in crate::ir) fn share_prefixes(p: &Program, placed: &Program) -> Option<Program> {
    let mut plan = Prefixes::default();
    let forest = std::cell::OnceCell::new();
    for (id, function) in p.functions.iter_enumerated() {
        let Some(body) = function.body() else {
            continue;
        };
        if !p
            .every(body)
            .any(|op| matches!(op, Op::Call { function, .. } if *function == id))
        {
            continue;
        }
        for (region, op, results) in sites(p, body) {
            let Op::Loop {
                body: scan,
                initial,
            } = *op
            else {
                continue;
            };
            if let Some(append) = prefix(p, region, scan, p.values(initial), results) {
                // Only an entry-owned forest can retain this prefix. Its
                // nodes all die together, including those built on errors.
                let owner = forest.get_or_init(|| Forest::of(placed)).as_ref()?;
                if !owner.builders.contains(&id)
                    || !stored(p, region, results, Class::Cell(owner.cell))
                    || !from_argument(p, body, p.values(initial)[0])
                {
                    continue;
                }
                plan.loops.insert(scan);
                plan.appends.insert(append);
            }
        }
    }
    (!plan.loops.is_empty()).then(|| rewrite::rebuild(p, &mut plan))
}

fn from_argument(p: &Program, body: RegionId, input: ValueId) -> bool {
    let arguments = p.values(p.region(body).params);
    arguments.contains(&input)
        || p.walk(body).any(|(op, _)| {
            let Op::Loop { body, initial } = *op else {
                return false;
            };
            p.values(p.region(body).params)
                .iter()
                .zip(p.values(initial))
                .any(|(&v, arg)| v == input && arguments.contains(arg))
        })
}

// A check such as ASCII validation may replace the slice on failure.
fn stored(p: &Program, region: RegionId, slice: &[ValueId], cell: Class) -> bool {
    let mut checked = slice;
    for (op, results) in p.walk(region) {
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } if [then_region, else_region]
                .iter()
                .any(|&arm| p.outgoing(arm) == slice) =>
            {
                checked = results;
            }
            Op::Cell { fields, .. }
                if p.class(results[0]) == cell
                    && p.outgoing(region).contains(&results[0])
                    && p.values(fields) == checked =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn prefix(
    p: &Program,
    region: RegionId,
    scan: RegionId,
    initial: &[ValueId],
    results: &[ValueId],
) -> Option<ValueId> {
    let &[input, _, _, empty, start, len] = initial else {
        return None;
    };
    let &[output, _, _] = results else {
        return None;
    };
    let out = p.outgoing(region);
    if !out.contains(&input)
        || !out.iter().any(|&v| matches!(p.class(v), Class::Cell(_)))
        || p.class(input) != p.class(output)
        || p.class(empty) != p.class(input)
        || !p.class(input).is_buffer()
        || !p
            .walk(region)
            .any(|(op, r)| matches!(op, Op::BufferEmpty { .. }) && r == [empty])
        || !constant(p, region, start, 0)
        || !constant(p, region, len, 0)
    {
        return None;
    }
    let params = p.values(p.region(scan).params);
    if !initial
        .iter()
        .zip(params)
        .all(|(&a, &b)| p.class(a) == p.class(b))
        || p.class(params[1]) != p.class(params[4])
    {
        return None;
    }
    let scan = Scan {
        p,
        body: scan,
        params: params.try_into().ok()?,
        defs: p.definitions(),
    };
    let append = scan.copy()?;
    scan.paths(append).then_some(append[0])
}

struct Scan<'a> {
    p: &'a Program,
    body: RegionId,
    params: [ValueId; 6],
    defs: Definitions<'a>,
}

impl Scan<'_> {
    fn copy(&self) -> Option<[ValueId; 2]> {
        let [input, at, _, buffer, first, length] = self.params;
        let mut append = None;
        for (op, results) in self.p.walk_within(self.body) {
            if let Op::BufferAppend { operands, shape } = *op {
                let &[from, pos, n, byte] = self.p.values(operands) else {
                    return None;
                };
                let Op::BufferField {
                    buffer: source,
                    start,
                    index: 0,
                    shape: read,
                } = self.defs.op(byte)?
                else {
                    return None;
                };
                if [from, pos, n] != [buffer, first, length]
                    || [source, start] != [input, at]
                    || read != shape
                    || self.p.shaped(shape) != [Class::fixed(8)]
                    || append.replace(results.try_into().ok()?).is_some()
                {
                    return None;
                }
            } else if matches!(op, Op::Loop { .. })
                || self.p.operands(op).any(|v| v == first || v == buffer)
            {
                return None;
            }
        }
        append
    }

    // Every continue consumes one byte and adds that same byte. Every
    // stopping path returns the accumulator unchanged through its joins.
    fn paths(&self, append: [ValueId; 2]) -> bool {
        let p = self.p;
        let [_, _, _, buffer, first, length] = self.params;
        let mut pending = vec![self.body];
        let mut checked = Set::default();
        while let Some(id) = pending.pop() {
            checked.insert(id);
            let Some(term) = p.region(id).terminator else {
                return false;
            };
            let values = p.values(term.values);
            match term.exit {
                Exit::Continue if self.advances(values, append) => (),
                Exit::Yield | Exit::Break if values == [buffer, first, length] => (),
                Exit::Yield | Exit::Break => {
                    let Some((
                        &Op::If {
                            then_region,
                            else_region,
                            ..
                        },
                        results,
                    )) = p.walk(id).next_back()
                    else {
                        return false;
                    };
                    if results != values {
                        return false;
                    }
                    pending.extend([then_region, else_region]);
                }
                _ => return false,
            }
        }
        self.predicates(&checked, first, append)
    }

    fn predicates(&self, checked: &Set<RegionId>, first: ValueId, append: [ValueId; 2]) -> bool {
        let p = self.p;
        regions(p, self.body)
            .filter(|id| !checked.contains(id))
            .all(|id| {
                p.region(id).terminator.is_some_and(|t| {
                    t.exit == Exit::Yield
                        && p.values(t.values)
                            .iter()
                            .all(|&v| p.class(v).is_number() && v != first && v != append[1])
                })
            })
            && !p
                .every(self.body)
                .any(|op| p.operands(op).any(|v| append.contains(&v)))
    }

    fn advances(&self, values: &[ValueId], append: [ValueId; 2]) -> bool {
        let &[src, i, n, dst, j, k] = values else {
            return false;
        };
        let [input, at, left, _, _, length] = self.params;
        let step = |result, kind, value| {
            matches!(self.defs.op(result), Some(Op::Binary{op,left,right})
                if op==kind && left==value && matches!(self.defs.op(right),Some(Op::Constant{value:1})))
        };
        src == input
            && [dst, j] == append
            && step(i, Binary::Add, at)
            && step(n, Binary::Sub, left)
            && step(k, Binary::Add, length)
    }
}

fn constant(p: &Program, region: RegionId, value: ValueId, n: u64) -> bool {
    p.walk(region)
        .any(|(op, r)| r == [value] && matches!(*op,Op::Constant{value} if value==n))
}

impl Pass for Prefixes {
    fn op(&mut self, r: &Rebuild, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Loop { initial, body } if self.loops.contains(&body) => {
                let mut args = r.args(initial);
                args.copy_within(0..2, 3);
                let values = b.loop_(&args, &r.classes(results), |b, params| {
                    r.region(b, body, params, self);
                });
                r.stand(results, &values);
            }
            Op::BufferAppend { operands, .. } if self.appends.contains(&results[0]) => {
                r.stand(results, &r.args(operands)[..2]);
            }
            _ => return false,
        }
        true
    }
}
