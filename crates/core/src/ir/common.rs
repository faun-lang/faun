//! Share repeated scalar calculations, without moving work or reading
//! memory fewer times. In particular, legalization computes the same
//! element address for each leaf of a flat record in a sequence.
//!
//! A calculation is shared with an equal one before it with no branch or
//! loop between them. One that costs more than a register is also shared
//! past those, and with an equal one in a region around its own, which has
//! always run by then. What an arm or a loop body calculated is forgotten
//! where it ends.

use rustc_hash::FxHashMap as HashMap;

use barb::float::Float;

use super::{
    Binary, Builder, Class, DataId, Direction, Op, Program, RegionId, Relation, ValueId, rewrite,
};

/// Bound the temporary table even in a very large straight-line region.
const MAX_EXPRESSIONS: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Expression {
    Address(DataId),
    Binary(Binary, ValueId, ValueId),
    Compare(Relation, ValueId, ValueId),
    Convert(ValueId),
    Shift(Direction, ValueId, u16),
    Float(Float, ValueId, Option<ValueId>),
    Count(barb::BitCount, ValueId),
}

pub(super) fn common(source: &Program) -> Program {
    let mut regions = vec![RegionId::at(0); source.values_count()];
    for (id, _) in source.regions.iter_enumerated() {
        for (_, results) in source.walk(id) {
            for &value in results {
                regions[value.index()] = id;
            }
        }
    }
    rewrite::rebuild(
        source,
        &mut Common {
            regions,
            nesting: Nesting::of(source),
            open: Vec::new(),
            canonical: (0..source.values_count()).map(ValueId::at).collect(),
            constants: HashMap::default(),
            naturals: HashMap::default(),
            nearby: HashMap::default(),
            lasting: HashMap::default(),
            added: Vec::new(),
        },
    )
}

type Key = (Class, Expression);

/// Which region each region is written in.
struct Nesting {
    parents: Vec<Option<RegionId>>,
}

impl Nesting {
    fn of(source: &Program) -> Self {
        let mut parents = vec![None; source.regions.len()];
        for (parent, _) in source.regions.iter_enumerated() {
            for (op, _) in source.walk(parent) {
                let children = match *op {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => [Some(then_region), Some(else_region)],
                    Op::Loop { body, .. } => [Some(body), None],
                    _ => [None, None],
                };
                for child in children.into_iter().flatten() {
                    parents[child.index()] = Some(parent);
                }
            }
        }
        Self { parents }
    }

    fn is_around(&self, outer: RegionId, inner: RegionId) -> bool {
        std::iter::successors(self.parents[inner.index()], |&region| {
            self.parents[region.index()]
        })
        .any(|region| region == outer)
    }
}

/// How far a calculation is shared.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// Up to the next branch or loop.
    Nearby,
    /// To the end of its region and into the regions inside it.
    Lasting,
}

impl Reach {
    /// Lasting where `op` costs more than holding its result in a register
    /// across a branch: a call or a branch once legalized, or a slow
    /// instruction. Sharing every comparison, sum and renaming conversion
    /// that far made x86-64 images 1.3% larger, the largest functions 10%.
    fn of(rebuild: &rewrite::Rebuild<'_>, op: Op) -> Self {
        let is_natural = |value: ValueId| rebuild.source().class(value) == Class::Natural;
        let costly = match op {
            Op::Binary { op, .. } => matches!(
                op,
                Binary::Div | Binary::Mod | Binary::Mul | Binary::MulHigh
            ),
            Op::Compare { left, right, .. } => is_natural(left) || is_natural(right),
            Op::Convert { value } => is_natural(value),
            Op::Count { .. } | Op::Float { .. } => true,
            _ => false,
        };
        if costly { Self::Lasting } else { Self::Nearby }
    }
}

/// A region being rewritten, and where in `added` its expressions begin.
struct Open {
    region: RegionId,
    added_from: usize,
}

struct Common {
    regions: Vec<RegionId>,
    nesting: Nesting,
    /// The region being rewritten, last, and those around it.
    open: Vec<Open>,
    /// Source IDs used only as expression keys, never as replacement code.
    canonical: Vec<ValueId>,
    constants: HashMap<(Class, u64), ValueId>,
    naturals: HashMap<DataId, ValueId>,
    /// What the region being rewritten has calculated since it was last
    /// entered.
    nearby: HashMap<Key, ValueId>,
    /// What it and the regions around it have calculated that costs more
    /// than a register.
    lasting: HashMap<Key, ValueId>,
    /// The keys of `lasting`, in the order they were added.
    added: Vec<Key>,
}

impl Common {
    /// Forget what the regions left since the last instruction calculated.
    fn enter(&mut self, region: RegionId) {
        if self.open.last().is_some_and(|last| last.region == region) {
            return;
        }
        self.nearby.clear();
        while let Some(last) = self.open.last() {
            if last.region == region {
                return;
            }
            if self.nesting.is_around(last.region, region) {
                break;
            }
            let from = last.added_from.min(self.added.len());
            for key in self.added.drain(from..) {
                self.lasting.remove(&key);
            }
            self.open.pop();
        }
        self.open.push(Open {
            region,
            added_from: self.added.len(),
        });
    }

    const fn table(&mut self, reach: Reach) -> &mut HashMap<Key, ValueId> {
        match reach {
            Reach::Lasting => &mut self.lasting,
            Reach::Nearby => &mut self.nearby,
        }
    }
}

impl rewrite::Pass for Common {
    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive key construction and region-local lookup"
    )]
    fn op(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        let [result] = *results else { return false };
        let class = rebuild.source().class(result);
        if let Op::NaturalConstant(data) = op {
            self.canonical[result.index()] = *self.naturals.entry(data).or_insert(result);
            return false;
        }
        if let Op::Constant { value } = op {
            // Equal constants identify equal expressions, but keep each
            // literal at its use so targets can fold it into an immediate
            // instead of extending a shared constant's register lifetime.
            if self.constants.len() == MAX_EXPRESSIONS {
                self.constants.clear();
            }
            self.canonical[result.index()] =
                *self.constants.entry((class, value)).or_insert(result);
            return false;
        }
        if !matches!(class, Class::Bounded(_) | Class::Word | Class::Address) {
            return false;
        }
        let value = |value: ValueId| self.canonical[value.index()];
        let expression = match op {
            Op::AddressOf(data) => Expression::Address(data),
            Op::Binary { op, left, right } => Expression::Binary(op, value(left), value(right)),
            Op::Compare {
                relation,
                left,
                right,
            } => Expression::Compare(relation, value(left), value(right)),
            Op::Convert { value: from } => Expression::Convert(value(from)),
            Op::Shift {
                direction,
                value: from,
                by,
            } => Expression::Shift(direction, value(from), by),
            Op::Float { float, operands } => {
                let operands = rebuild.source().values(operands);
                Expression::Float(
                    float,
                    value(operands[0]),
                    operands.get(1).copied().map(value),
                )
            }
            Op::Count { count, value: from } => Expression::Count(count, value(from)),
            // Loads, allocations and calls are deliberately not candidates.
            _ => return false,
        };
        self.enter(self.regions[result.index()]);
        let key = (class, expression);
        let reach = Reach::of(rebuild, op);
        if let Some(&previous) = self.table(reach).get(&key) {
            self.canonical[result.index()] = self.canonical[previous.index()];
            rebuild.stands_for(result, rebuild.value(previous));
        } else {
            rebuild.copy(b, op, results, self);
            if self.table(reach).len() == MAX_EXPRESSIONS {
                self.table(reach).clear();
                if reach == Reach::Lasting {
                    self.added.clear();
                }
            }
            self.table(reach).insert(key, result);
            if reach == Reach::Lasting {
                self.added.push(key);
            }
        }
        true
    }
}
