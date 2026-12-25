//! Finds rotates: shifts whose low and high parts are joined again. Targets
//! select an instruction such as `ROL` for them.
//!
//! Reads are counted across all regions, so a part that is also read elsewhere
//! is kept.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{Binary, Class, Direction, Function, Op, Program, ValueId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Count {
    Immediate(u8),
    Register(ValueId),
}

#[derive(Clone, Copy, Debug)]
pub struct Rotate {
    pub value: ValueId,
    pub bits: u16,
    pub count: Count,
}

#[derive(Debug)]
struct Join {
    result: ValueId,
    left: ValueId,
    right: ValueId,
}

impl Join {
    const fn new(result: ValueId, left: ValueId, right: ValueId) -> Self {
        Self {
            result,
            left,
            right,
        }
    }
}

struct HighPart {
    value: ValueId,
    shift: u16,
}

#[derive(PartialEq, Eq)]
struct Shifted {
    value: ValueId,
    count: Count,
}

#[derive(Debug, Default)]
pub struct Plan {
    pub roots: HashMap<ValueId, Rotate>,
    pub omitted: HashSet<ValueId>,
}

impl Plan {
    #[must_use]
    pub fn new(program: &Program, word_bits: u16) -> Self {
        Self::of_widths(program, word_bits, &[8, 16, 32, 64])
    }

    /// Finds only rotates of the `widths` that the target has.
    #[must_use]
    pub fn of_widths(program: &Program, word_bits: u16, widths: &[u16]) -> Self {
        let mut candidates = Candidates::new(program);
        for body in program.functions().iter().filter_map(Function::body) {
            for (op, results) in program.walk_within(body) {
                candidates.record(op, results);
            }
        }
        candidates.finish(word_bits, widths, || program.use_counts())
    }

    fn omit_unused_inputs(
        &mut self,
        program: &Program,
        defs: &[Option<&Op>],
        mut uses: Vec<usize>,
    ) {
        // An input that something else reads must be kept.
        let mut removed = Vec::new();
        for (&root, rotate) in &self.roots {
            uses[rotate.value.index()] += 1;
            if let Count::Register(count) = rotate.count {
                uses[count.index()] += 1;
            }
            removed.extend(program.operands(defs[root.index()].unwrap()));
        }
        while let Some(value) = removed.pop() {
            uses[value.index()] -= 1;
            if uses[value.index()] == 0
                && let Some(op) = defs[value.index()]
            {
                // A match leaves only these kinds of operation unread.
                if matches!(
                    op,
                    Op::Constant { .. }
                        | Op::Convert { .. }
                        | Op::Shift { .. }
                        | Op::Binary {
                            op: Binary::Mul | Binary::ShiftUp,
                            ..
                        }
                ) {
                    self.omitted.insert(value);
                    removed.extend(program.operands(op));
                }
            }
        }
    }
}

/// The definitions of values, and the sums that may be rotates. Instruction
/// selection can also look up definitions here when it matches addresses.
#[derive(Debug)]
pub struct Candidates<'a> {
    program: &'a Program,
    defs: Vec<Option<&'a Op>>,
    joins: Vec<Join>,
}

impl<'a> Candidates<'a> {
    #[must_use]
    pub fn new(program: &'a Program) -> Self {
        Self {
            program,
            defs: vec![None; program.values_count()],
            joins: Vec::new(),
        }
    }

    /// Records one instruction of the program.
    ///
    /// # Panics
    /// If a result is outside the program.
    pub fn record(&mut self, op: &'a Op, results: &[ValueId]) {
        let [result] = *results else { return };
        self.defs[result.index()] = Some(op);
        if let Op::Binary {
            op: Binary::Add | Binary::Or | Binary::Xor,
            left,
            right,
        } = *op
        {
            self.joins.push(Join::new(result, left, right));
        }
    }

    /// # Panics
    /// If the value is outside the program.
    #[must_use]
    pub fn definition(&self, value: ValueId) -> Option<&'a Op> {
        self.defs[value.index()]
    }

    /// Finds the rotates, given use counts that the caller already has.
    #[must_use]
    pub fn plan(self, word_bits: u16, uses: Vec<usize>) -> Plan {
        self.finish(word_bits, &[8, 16, 32, 64], || uses)
    }

    fn finish(self, word_bits: u16, widths: &[u16], uses: impl FnOnce() -> Vec<usize>) -> Plan {
        let shapes = Shapes {
            program: self.program,
            defs: &self.defs,
            word_bits,
        };
        let mut plan = Plan::default();
        for Join {
            result,
            left,
            right,
        } in self.joins
        {
            let rotate = shapes
                .join(left, right)
                .or_else(|| shapes.join(right, left));
            if let Some(rotate) = rotate.filter(|rotate| widths.contains(&rotate.bits)) {
                plan.roots.insert(result, rotate);
            }
        }
        if !plan.roots.is_empty() {
            plan.omit_unused_inputs(self.program, &self.defs, uses());
        }
        plan
    }
}

struct Shapes<'a> {
    program: &'a Program,
    defs: &'a [Option<&'a Op>],
    word_bits: u16,
}

impl Shapes<'_> {
    fn op(&self, value: ValueId) -> Option<Op> {
        self.defs[value.index()].copied()
    }

    fn bits(&self, value: ValueId) -> u16 {
        self.program.class(value).bits(self.word_bits)
    }

    fn high_part(&self, high: ValueId) -> Option<HighPart> {
        let (high_shift, kept) = match self.op(high) {
            Some(Op::Convert { value }) => (value, self.bits(high)),
            _ => (high, self.word_bits),
        };
        let Op::Shift {
            direction: Direction::Down,
            value: moved,
            by,
        } = self.op(high_shift)?
        else {
            return None;
        };
        (kept >= self.bits(moved).saturating_sub(by)).then_some(HighPart {
            value: moved,
            shift: by,
        })
    }

    /// Matches `low_w(x << n) + ((x << n) >> w)`, or `x << n` joined with
    /// `x >> (w - n)`. The two parts have no bits in common, so `add`, `or` and
    /// `xor` all give the same result.
    fn join(&self, low: ValueId, high: ValueId) -> Option<Rotate> {
        let HighPart {
            value: moved,
            shift: by,
        } = self.high_part(high)?;
        let (low_shift, bits) = match self.op(low)? {
            Op::Convert { value } => (value, self.bits(low)),
            // A left shift of a word already drops the bits above it.
            Op::Shift {
                direction: Direction::Up,
                ..
            } if self.bits(low) == 64 || self.program.class(low) == Class::Word => {
                (low, self.bits(low))
            }
            _ => return None,
        };
        if !matches!(bits, 8 | 16 | 32 | 64) {
            return None;
        }
        let shift = self.shifted(low_shift)?;
        let Shifted { value, count } = shift;
        if self.bits(value) > bits {
            return None;
        }
        // The high part can come from the same wide shift, if that holds more
        // bits than the rotate has. Otherwise it is a shift down of the
        // original value.
        if by == bits && bits < self.word_bits.max(self.bits(moved)) {
            if self.shifted(moved)? != shift {
                return None;
            }
        } else if !(moved == value
            && matches!(count, Count::Immediate(n) if bits.checked_sub(u16::from(n)) == Some(by)))
        {
            return None;
        }
        // Use the width of the count's class. A caller may pass any value that
        // fits the width, even one above the inferred upper bound.
        let bounded = match count {
            Count::Immediate(n) => u16::from(n) < bits,
            Count::Register(n) => self.bits(n) <= u16::try_from(bits.ilog2()).ok()?,
        };
        bounded.then_some(Rotate { value, bits, count })
    }

    fn shifted(&self, shifted: ValueId) -> Option<Shifted> {
        match self.op(shifted)? {
            Op::Shift {
                direction: Direction::Up,
                value,
                by,
            } => Some(Shifted {
                value,
                count: Count::Immediate(u8::try_from(by).ok()?),
            }),
            Op::Binary {
                op: Binary::ShiftUp,
                left,
                right,
            } => Some(Shifted {
                value: left,
                count: Count::Register(right),
            }),
            Op::Binary {
                op: Binary::Mul,
                left,
                right,
            } => self
                .scaled(left, right)
                .or_else(|| self.scaled(right, left)),
            _ => None,
        }
    }

    fn scaled(&self, value: ValueId, power: ValueId) -> Option<Shifted> {
        let Op::Binary {
            op: Binary::ShiftUp,
            left,
            right,
        } = self.op(power)?
        else {
            return None;
        };
        matches!(self.op(left), Some(Op::Constant { value: 1 })).then_some(Shifted {
            value,
            count: Count::Register(right),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The shift isn't omitted, because `main` also returns it.
    #[test]
    fn rotate_requires_matching_halves() {
        let byte = Class::fixed(8);
        let wide = Class::fixed(16);
        // A count above 7 can't rotate a byte in this expression. With `x = 1`
        // and `n = 9`, the two parts sum to 2, but `x = 255` gives 510.
        let (mut p, main) = Program::new_with_params(
            "main",
            &[
                ("x", byte),
                ("y", byte),
                ("n", Class::fixed(3)),
                ("m", Class::fixed(3)),
                ("larger", Class::fixed(4)),
            ],
        );
        let mut joins = Vec::new();
        let mut shared = None;
        p.define(main, |b, a| {
            let moved = b.binary_at(wide, Binary::ShiftUp, a[0], a[2]);
            let low = b.convert(byte, moved);
            let high = b.shift(wide, Direction::Down, moved, 8);
            for op in [Binary::Add, Binary::Or, Binary::Xor] {
                joins.push(b.binary_at(wide, op, high, low));
            }
            for (input, count) in [(a[1], a[2]), (a[0], a[3])] {
                let other = b.binary_at(wide, Binary::ShiftUp, input, count);
                let other_high = b.shift(wide, Direction::Down, other, 8);
                joins.push(b.binary_at(wide, Binary::Add, low, other_high));
            }
            let clipped = b.convert(Class::fixed(3), high);
            joins.push(b.binary_at(wide, Binary::Add, low, clipped));
            let large = b.binary_at(Class::fixed(32), Binary::ShiftUp, a[0], a[4]);
            let low_large = b.convert(byte, large);
            let high_large = b.shift(Class::fixed(32), Direction::Down, large, 8);
            joins.push(b.binary_at(Class::fixed(32), Binary::Add, low_large, high_large));
            shared = Some(moved);
            b.ret(&[moved]);
        });
        let plan = Plan::new(&p, 64);
        for (at, result) in joins.iter().enumerate() {
            assert_eq!(plan.roots.contains_key(result), at < 3);
        }
        assert!(!plan.omitted.contains(&shared.unwrap()));
    }

    /// Two shifts of a word are a rotate only if their counts add up to the
    /// word's width.
    #[test]
    fn rotates_a_word_whatever_its_width() {
        let (mut p, main) = Program::new_with_params("main", &[("x", Class::Word)]);
        let mut joins = Vec::new();
        p.define(main, |b, a| {
            for up in [31, 30, 63] {
                let low = b.shift(Class::Word, Direction::Down, a[0], 1);
                let high = b.shift(Class::Word, Direction::Up, a[0], up);
                joins.push(b.binary(Binary::Or, low, high));
            }
            b.ret(&[joins[0]]);
        });
        for (bits, rotated) in [(32, 0), (64, 2)] {
            let plan = Plan::new(&p, bits);
            let roots: Vec<_> = joins
                .iter()
                .map(|join| plan.roots.contains_key(join))
                .collect();
            assert_eq!(roots, [0, 1, 2].map(|at| at == rotated), "{bits}");
        }
    }
}
