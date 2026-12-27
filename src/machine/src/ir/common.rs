//! Share repeated scalar calculations, without moving work. In particular,
//! legalization computes the same element address for each leaf of a flat
//! record in a sequence, and reads the same word for each leaf packed in
//! it: a load is shared with an equal one before it where nothing between
//! them could write memory, a branch or loop among them.
//!
//! A calculation is shared with an equal one before it with no branch or
//! loop between them. One that costs more than a register is also shared
//! past those, and with an equal one in a region around its own, which has
//! always run by then. A cheap one is shared with an equal one in a region
//! around its own only where its region reads that one anyway, so the
//! register is held there already. Calculated again or not, it is known to
//! be equal, so a costly calculation on it is shared. What an arm or a loop
//! body calculated is forgotten where it ends.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use barb::float::Float;
use std::cell::OnceCell;

use super::{
    Binary, Class, DataId, Direction, Offset, Op, Program, RegionId, Relation, ValueId, Width,
    rewrite,
};

/// Bound the temporary table even in a very large straight-line region.
pub(super) const MAX_EXPRESSIONS: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Expression {
    Address(DataId),
    Binary(Binary, ValueId, ValueId),
    Compare(Relation, ValueId, ValueId),
    Convert(ValueId),
    Shift(Direction, ValueId, u16),
    Float(Float, [Option<ValueId>; 3]),
    Count(barb::BitCount, ValueId),
    SwapBytes(u16, ValueId),
    Truncate(barb::float::Format, ValueId),
}

/// Only the lookup key changes. Keep the instruction's operand order.
fn ordered(a: ValueId, b: ValueId, commutative: bool) -> [ValueId; 2] {
    if commutative && a.index() > b.index() {
        [b, a]
    } else {
        [a, b]
    }
}

pub(crate) fn common(mut program: Program) -> Program {
    let mut pass = Common {
        canonical: (0..program.values_count()).map(ValueId::at).collect(),
        replacements: rewrite::Replacements::default(),
        constants: HashMap::default(),
        naturals: HashMap::default(),
        nearby: HashMap::default(),
        enclosing: Vec::new(),
        reads: Vec::new(),
        last: None,
        lasting: HashMap::default(),
        added: Vec::new(),
        loads: HashMap::default(),
    };
    for body in program.bodies() {
        pass.region(&program, body);
    }
    pass.replacements.apply(&mut program, pass.canonical);
    program
}

type Key = (Class, Expression);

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
    fn of(source: &Program, op: Op) -> Self {
        let is_natural = |value: ValueId| source.class(value) == Class::Natural;
        let costly = match op {
            Op::Binary { op, .. } => matches!(
                op,
                Binary::Div | Binary::Mod | Binary::Mul | Binary::MulHigh
            ),
            Op::Compare { left, right, .. } => is_natural(left) || is_natural(right),
            Op::Convert { value } => is_natural(value),
            Op::Count { .. } | Op::Float { .. } | Op::Truncate { .. } => true,
            _ => false,
        };
        if costly { Self::Lasting } else { Self::Nearby }
    }
}

struct Common {
    replacements: rewrite::Replacements,
    last: Option<RegionId>,
    /// Source IDs used only as expression keys, never as replacement code.
    canonical: Vec<ValueId>,
    constants: HashMap<(Class, u64), ValueId>,
    naturals: HashMap<DataId, ValueId>,
    /// What the region being rewritten has calculated since it was last
    /// entered.
    nearby: HashMap<Key, ValueId>,
    /// What each region around it had calculated where it was entered, since
    /// that region was last entered.
    enclosing: Vec<HashMap<Key, ValueId>>,
    /// What the ops of the region being rewritten, and of each around it,
    /// read, once something asks: the innermost last.
    reads: Vec<OnceCell<HashSet<ValueId>>>,
    /// What it and the regions around it have calculated. What costs less
    /// than a register is here only to be known as equal.
    lasting: HashMap<Key, ValueId>,
    /// The keys of `lasting`, in the order they were added.
    added: Vec<(RegionId, Key)>,
    /// What each load read, since the last thing that could write memory.
    loads: HashMap<(Class, Width, ValueId, Offset), ValueId>,
}

/// Whether `op` leaves memory as it was, and so what a load read.
pub(super) const fn keeps_memory(op: Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::NaturalConstant(_)
            | Op::AddressOf(_)
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::Convert { .. }
            | Op::Shift { .. }
            | Op::Float { .. }
            | Op::Count { .. }
            | Op::SwapBytes { .. }
            | Op::Truncate { .. }
            | Op::Select { .. }
            | Op::Load { .. }
    )
}

impl Common {
    fn region(&mut self, source: &Program, id: RegionId) {
        self.loads.clear();
        self.reads.push(OnceCell::new());
        for (&op, results) in source.walk(id) {
            if !keeps_memory(op) {
                self.loads.clear();
            }
            match op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => self.inside(source, id, &[then_region, else_region]),
                Op::Loop { body, .. } => self.inside(source, id, &[body]),
                Op::Load {
                    width,
                    address,
                    offset,
                } => self.load(source, (width, address, offset), results[0]),
                _ => {
                    if let &[result] = results {
                        self.consider(source, id, op, result);
                    }
                }
            }
        }
        // Tag entries by their owner rather than saving a stack length:
        // reaching the size limit can clear the table inside a nested arm.
        while self.added.last().is_some_and(|&(owner, _)| owner == id) {
            let (_, key) = self.added.pop().expect("entry in this region");
            self.lasting.remove(&key);
        }
        self.reads.pop();
    }

    /// Walk the regions of a branch or loop in `region`.
    fn inside(&mut self, source: &Program, region: RegionId, inner: &[RegionId]) {
        self.enter(region);
        for &inner in inner {
            self.region(source, inner);
        }
        self.leave(region);
        self.loads.clear();
    }

    /// What the ops of `region` read, not counting the regions inside it.
    fn reads(source: &Program, region: RegionId) -> HashSet<ValueId> {
        source
            .walk(region)
            .flat_map(|(op, _)| source.operands(op))
            .collect()
    }

    /// Keep what `region` has calculated nearby for the regions inside the
    /// branch or loop it reaches. The table is moved rather than copied, so
    /// a long region of branches stays linear.
    fn enter(&mut self, region: RegionId) {
        let nearby = if self.last == Some(region) {
            std::mem::take(&mut self.nearby)
        } else {
            HashMap::default()
        };
        self.enclosing.push(nearby);
    }

    /// Give `region` its table back where nothing inside calculated since.
    fn leave(&mut self, region: RegionId) {
        let nearby = self.enclosing.pop().expect("a region entered");
        if self.last == Some(region) {
            self.nearby = nearby;
        }
    }

    /// An equal calculation in a region around `region` that `region` reads.
    fn enclosing(&self, source: &Program, region: RegionId, key: &Key) -> Option<ValueId> {
        // Whatever is in a table around it is in `lasting` too.
        if !self.lasting.contains_key(key) {
            return None;
        }
        let reads = self.reads.last().expect("the region being rewritten");
        self.enclosing
            .iter()
            .rev()
            .filter_map(|table| table.get(key).copied())
            .find(|previous| {
                reads
                    .get_or_init(|| Self::reads(source, region))
                    .contains(previous)
            })
    }

    /// Share what `result` reads with an equal load before it.
    fn load(
        &mut self,
        source: &Program,
        (width, address, offset): (Width, ValueId, Offset),
        result: ValueId,
    ) {
        let key = (
            source.class(result),
            width,
            self.canonical[address.index()],
            offset,
        );
        if let Some(&previous) = self.loads.get(&key) {
            self.canonical[result.index()] = self.canonical[previous.index()];
            self.replacements.record(result, previous);
        } else if self.loads.len() < MAX_EXPRESSIONS {
            self.loads.insert(key, result);
        }
    }

    const fn table(&mut self, reach: Reach) -> &mut HashMap<Key, ValueId> {
        match reach {
            Reach::Lasting => &mut self.lasting,
            Reach::Nearby => &mut self.nearby,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive key construction and region-local lookup"
    )]
    fn consider(&mut self, source: &Program, region: RegionId, op: Op, result: ValueId) {
        let class = source.class(result);
        if let Op::NaturalConstant(data) = op {
            self.canonical[result.index()] = *self.naturals.entry(data).or_insert(result);
            return;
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
            return;
        }
        if !matches!(class, Class::Bounded(_) | Class::Word | Class::Address) {
            return;
        }
        let value = |value: ValueId| self.canonical[value.index()];
        let expression = match op {
            Op::AddressOf(data) => Expression::Address(data),
            Op::Binary { op, left, right } => {
                let swap = matches!(
                    op,
                    Binary::Add
                        | Binary::Mul
                        | Binary::MulHigh
                        | Binary::And
                        | Binary::Or
                        | Binary::Xor
                );
                let [a, b] = ordered(value(left), value(right), swap);
                Expression::Binary(op, a, b)
            }
            Op::Compare {
                relation,
                left,
                right,
            } => {
                let [a, b] = ordered(value(left), value(right), relation == Relation::Equal);
                Expression::Compare(relation, a, b)
            }
            Op::Convert { value: from } => Expression::Convert(value(from)),
            Op::Shift {
                direction,
                value: from,
                by,
            } => Expression::Shift(direction, value(from), by),
            Op::Float { float, operands } => {
                let operands = source.values(operands);
                Expression::Float(
                    float,
                    std::array::from_fn(|at| operands.get(at).copied().map(value)),
                )
            }
            Op::Count { count, value: from } => Expression::Count(count, value(from)),
            Op::SwapBytes { bits, value: from } => Expression::SwapBytes(bits, value(from)),
            Op::Truncate {
                format,
                value: from,
            } => Expression::Truncate(format, value(from)),
            // Loads, allocations and calls are deliberately not candidates.
            _ => return,
        };
        if self.last != Some(region) {
            self.nearby.clear();
            self.last = Some(region);
        }
        // A range says what was known where a copy was lowered: a branch
        // raises a lower bound, and a term of a sum is given the sum's
        // range. Equal operands still make one number of one width.
        let class = if matches!(expression, Expression::Binary(..)) {
            class.whole_width()
        } else {
            class
        };
        let key = (class, expression);
        let reach = Reach::of(source, op);
        let found = self.table(reach).get(&key).copied().or_else(|| {
            (reach == Reach::Nearby)
                .then(|| self.enclosing(source, region, &key))
                .flatten()
        });
        if let Some(previous) = found {
            self.canonical[result.index()] = self.canonical[previous.index()];
            self.replacements.record(result, previous);
            return;
        }
        if reach == Reach::Nearby {
            if self.nearby.len() == MAX_EXPRESSIONS {
                self.nearby.clear();
            }
            self.nearby.insert(key, result);
            if let Some(previous) = self.lasting.get(&key) {
                self.canonical[result.index()] = self.canonical[previous.index()];
                return;
            }
        }
        if self.lasting.len() == MAX_EXPRESSIONS {
            self.lasting.clear();
            self.added.clear();
            self.enclosing.iter_mut().for_each(HashMap::clear);
        }
        self.lasting.insert(key, result);
        self.added.push((region, key));
    }
}
