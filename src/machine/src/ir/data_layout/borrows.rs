use std::collections::{BTreeMap, BTreeSet};

use crate::ir::{Class, Exit, FunctionId, Op, Passing, Program, RegionId, ShapeId, ValueId};

mod local;

/// The copies of byte views that can be avoided, because every use only reads
/// the bytes. Such a view is passed in the registers of an ordinary slice.
#[derive(Default)]
pub(in crate::ir) struct ByteBorrows(BTreeSet<ValueId>);

impl ByteBorrows {
    pub(in crate::ir) fn of(source: &Program) -> Self {
        if source.stored_lists.is_empty() {
            return Self::default();
        }
        let copies = copies(source);
        if copies.is_empty() {
            return Self::default();
        }
        let readers = Readers::of(source);
        let mut borrowed = copies.keys().copied().collect::<BTreeSet<_>>();
        for (id, _) in source.regions.iter_enumerated() {
            check_uses(source, id, &copies, &readers, &mut borrowed);
        }
        borrowed.extend(local::loans(source, &copies, &readers));
        Self(borrowed)
    }

    pub(in crate::ir) fn contains(&self, value: ValueId) -> bool {
        self.0.contains(&value)
    }
}

fn check_uses(
    source: &Program,
    region: RegionId,
    copies: &BTreeMap<ValueId, ValueId>,
    readers: &Readers,
    borrowed: &mut BTreeSet<ValueId>,
) {
    let mut kept = BTreeSet::new();
    for (op, _) in source.walk(region).rev() {
        match *op {
            Op::Keep { value } => {
                kept.insert(value);
            }
            Op::Release { .. } => {}
            Op::BufferConcat { shape, .. } | Op::BufferDifference { shape, .. }
                if byte(source, shape) =>
            {
                check_anchors(source.operands(op), copies, &kept, borrowed, |_| true);
            }
            Op::Call { function, args, .. } => {
                let operands = source.values(args).iter().copied();
                check_anchors(operands, copies, &kept, borrowed, |at| {
                    readers.reads(function, at)
                });
            }
            Op::Loop { initial, body } => {
                let initial = source.values(initial);
                for &value in initial {
                    if let Some(address) = copies.get(&value)
                        && !(kept.contains(address)
                            && readers.read_loop(source, initial, body, value))
                    {
                        borrowed.remove(&value);
                    }
                }
            }
            _ => {
                for operand in source.operands(op) {
                    borrowed.remove(&operand);
                }
            }
        }
    }
    for value in source.outgoing(region) {
        borrowed.remove(value);
    }
}

fn check_anchors(
    operands: impl Iterator<Item = ValueId>,
    copies: &BTreeMap<ValueId, ValueId>,
    kept: &BTreeSet<ValueId>,
    borrowed: &mut BTreeSet<ValueId>,
    reads: impl Fn(usize) -> bool,
) {
    for (at, operand) in operands.enumerate() {
        if let Some(address) = copies.get(&operand)
            && !(kept.contains(address) && reads(at))
        {
            borrowed.remove(&operand);
        }
    }
}

fn copies(source: &Program) -> BTreeMap<ValueId, ValueId> {
    source
        .ops
        .iter()
        .zip(&source.results)
        .filter_map(|(op, results)| {
            let Op::Call { function, args, .. } = *op else {
                return None;
            };
            let [result] = source.values(*results) else {
                return None;
            };
            let [address, _length] = source.values(args) else {
                return None;
            };
            source
                .function(function)
                .contract
                .bounded_copy
                .then_some((*result, *address))
        })
        .collect()
}

struct Readers {
    params: Vec<Vec<Option<ValueId>>>,
}

impl Readers {
    fn of(source: &Program) -> Self {
        let mut readers = Self {
            params: initial(source),
        };
        loop {
            let mut refused = Vec::new();
            for (id, function) in source.functions.iter_enumerated() {
                let Some(body) = function.body() else {
                    continue;
                };
                for (at, param) in readers.params[id.index()].iter().enumerate() {
                    if let Some(value) = param
                        && !readers.only_reads(source, body, *value, None)
                    {
                        refused.push((id, at));
                    }
                }
            }
            if refused.is_empty() {
                return readers;
            }
            for (id, at) in refused {
                readers.params[id.index()][at] = None;
            }
        }
    }

    fn reads(&self, function: FunctionId, at: usize) -> bool {
        self.params[function.index()]
            .get(at)
            .is_some_and(Option::is_some)
    }

    fn only_reads(
        &self,
        p: &Program,
        body: RegionId,
        value: ValueId,
        carried: Option<usize>,
    ) -> bool {
        if !keeps_slot(p, body, value, carried) {
            return false;
        }
        p.walk(body).all(|(op, _)| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                !p.operands(op).any(|operand| operand == value)
                    && self.only_reads(p, then_region, value, carried)
                    && self.only_reads(p, else_region, value, carried)
            }
            Op::Loop { initial, body } => self.read_loop(p, p.values(initial), body, value),
            Op::BufferField { buffer, shape, .. } if buffer == value => byte(p, shape),
            Op::BufferDifference { shape, .. } | Op::BufferConcat { shape, .. } => {
                !p.operands(op).any(|operand| operand == value) || byte(p, shape)
            }
            Op::Call { function, args, .. } => p
                .values(args)
                .iter()
                .enumerate()
                .all(|(at, &arg)| arg != value || self.reads(function, at)),
            Op::Keep { .. } => true,
            _ => !p.operands(op).any(|operand| operand == value),
        })
    }

    fn read_loop(&self, p: &Program, initial: &[ValueId], body: RegionId, value: ValueId) -> bool {
        let params = p.values(p.region(body).params);
        self.only_reads(p, body, value, None)
            && initial
                .iter()
                .zip(params)
                .enumerate()
                .all(|(at, (&from, &param))| {
                    from != value || self.only_reads(p, body, param, Some(at))
                })
    }
}

/// Returns whether the end of `body` passes on `value` only in the parameter
/// `carried` of a loop's next round, or not at all if that is absent.
///
/// A loop may advance the start and length of a borrowed slice, but its buffer
/// has to stay in the same parameter.
fn keeps_slot(p: &Program, body: RegionId, value: ValueId, carried: Option<usize>) -> bool {
    let Some(term) = p.region(body).terminator else {
        return true;
    };
    let carried = carried.filter(|_| term.exit == Exit::Continue);
    p.values(term.values)
        .iter()
        .enumerate()
        .all(|(at, &out)| (out == value) == (carried == Some(at)))
}

fn initial(source: &Program) -> Vec<Vec<Option<ValueId>>> {
    source
        .functions()
        .iter()
        .map(|function| {
            let borrowed = !function.contract.returns_piece;
            let Some(body) = function.body().filter(|_| borrowed) else {
                return Vec::new();
            };
            source.parameters[function.parameters.range()]
                .iter()
                .zip(source.values(source.region(body).params))
                .map(|(param, &value)| {
                    (param.passing == Some(Passing::Borrowed)
                        && matches!(source.class(value), Class::Buffer(_)))
                    .then_some(value)
                })
                .collect()
        })
        .collect()
}

fn byte(source: &Program, shape: ShapeId) -> bool {
    !source.stored_lists.contains_key(&shape)
        && matches!(source.shaped(shape), [class] if class.width().is_some_and(|bits| (1..=8).contains(&bits)))
}
