use super::{
    BigUint, Binary, Bounds, Builder, Class, Direction, LOW_DEPTH, Offset, Op, Program, RegionId,
    Relation, Simplify, ValueId, high_word, rewrite, wrap,
};

struct OffsetTerm {
    rest: Option<ValueId>,
    index: ValueId,
    offset: u64,
}

struct LeftShift {
    input: ValueId,
    distance: u16,
}

pub(super) struct BoundTest {
    pub(super) value: ValueId,
    pub(super) bound: ValueId,
}

pub(super) struct EffectiveAddress {
    pub(super) address: ValueId,
    pub(super) offset: Offset,
}

struct Sum {
    left: ValueId,
    right: ValueId,
}

/// How an address is computed from an index: by a shift, by a multiplication,
/// or by adding the index as it is.
#[derive(Clone, Copy)]
enum Scale {
    Shift(u16),
    Size(u64),
    Bytes,
}

impl Scale {
    fn sized(size: u64) -> Self {
        match u16::try_from(size.trailing_zeros()) {
            Ok(0) if size == 1 => Self::Bytes,
            Ok(by) if size.is_power_of_two() => Self::Shift(by),
            _ => Self::Size(size),
        }
    }

    const fn bytes(self) -> i64 {
        match self {
            Self::Shift(by) => 1 << by,
            Self::Size(size) => size.cast_signed(),
            Self::Bytes => 1,
        }
    }

    fn of(self, b: &mut Builder, index: ValueId) -> ValueId {
        match self {
            Self::Shift(by) => b.shift(Class::Word, Direction::Up, index, by),
            Self::Size(size) => {
                let size = b.constant(Class::Word, size);
                b.binary_at(Class::Word, Binary::Mul, index, size)
            }
            Self::Bytes => index,
        }
    }
}

/// The operands of a natural sum in the rebuilt program, where `machine` is a
/// bounded number.
#[derive(Clone, Copy)]
pub(super) struct NaturalSum {
    natural: ValueId,
    machine: ValueId,
}

struct Dividend {
    value: ValueId,
    class: Class,
}

impl Simplify<'_> {
    /// Test whether a natural sum overflows without building a big integer.
    /// Both addends fit in 64 bits, so MAX - a cannot underflow.
    pub(super) fn overflows(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        limit: ValueId,
        sum: ValueId,
    ) -> Option<ValueId> {
        // A second use can be the conversion in the arm where the sum fits.
        // Simplifying that conversion will drop its use of the natural sum.
        let source = self.wrote.source;
        if self.legalized || source.class(sum) != Class::Natural {
            return None;
        }
        let Op::Binary {
            op: Binary::Add,
            left,
            right,
        } = self.wrote.op(sum)?
        else {
            return None;
        };
        if self.wrote.definitions.number(limit)? != u64::MAX {
            return None;
        }
        let bounded = |operand| {
            let Op::Convert { value } = self.wrote.op(operand)? else {
                return None;
            };
            let class = source.class(value);
            (class == Class::Word || source.fits(class, Class::fixed(64)))
                .then(|| rebuild.value(value))
        };
        let (left, right) = (bounded(left)?, bounded(right)?);
        let class = if self.word.bits() == 64 {
            Class::Word
        } else {
            Class::fixed(64)
        };
        let max = b.constant(class, u64::MAX);
        let left = b.convert(class, left);
        let right = b.convert(class, right);
        let room = b.binary_at(class, Binary::Monus, max, left);
        Some(b.compare(Relation::Less, room, right))
    }

    // Returns the operands of a sum of a value and a constant that can't wrap.
    // Adding the same offset to two values then preserves their order.
    pub(super) fn offset_sum(&self, value: ValueId) -> Option<(ValueId, u64)> {
        let (
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            class,
        ) = self.wrote.typed(value)?
        else {
            return None;
        };
        let (base, by) = if let Some(by) = self.number(right) {
            (left, by)
        } else {
            (right, self.number(left)?)
        };
        let bits = class.width()?;
        (self.wrote.source.class(base).width()? < bits && by <= 1 << (bits - 1))
            .then_some((base, by))
    }

    /// Records the number that a constant becomes when it is converted. A
    /// conversion from an address to a word is also replaced by a constant.
    ///
    /// Legalization converts a natural's handle to an address and back. A
    /// small natural written as a constant is therefore still known after both
    /// conversions, which decides the test of whether it points to an object.
    pub(super) fn converted(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        let Some(number) = self.number(value) else {
            return false;
        };
        // Only an address follows a natural handle back to its machine word.
        if class == Class::Word && rebuild.source().class(value) != Class::Address {
            return false;
        }
        let kept = match class {
            Class::Bounded(_) => wrap(class, number),
            Class::Word | Class::Address => match self.word_bits {
                Some(bits) if bits < 64 => number & ((1 << bits) - 1),
                Some(_) => number,
                None => return false,
            },
            Class::Cell(_) | Class::Buffer(_) | Class::Natural | Class::Frame(_) => return false,
        };
        if let Some(facts) = class.facts()
            && (kept < facts.low || facts.high.is_some_and(|high| kept > high))
        {
            return false;
        }
        self.folded[result.index()] = Some(kept);
        if class != Class::Word {
            return false;
        }
        rebuild.stands_for(result, b.constant(class, kept));
        true
    }

    /// Folds a shift of a constant, if the result's class can hold the number.
    pub(super) fn shifted(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        direction: Direction,
        value: ValueId,
        by: u16,
        result: ValueId,
    ) -> bool {
        let class = rebuild.source().class(result);
        let Some(number) = self.number(value) else {
            return false;
        };
        let moved = match direction {
            Direction::Up => number.checked_shl(u32::from(by)).unwrap_or(0),
            Direction::Down => number.checked_shr(u32::from(by)).unwrap_or(0),
        };
        let shifted = match class {
            Class::Word => match self.word_bits {
                Some(bits) if bits < 64 => moved & ((1 << bits) - 1),
                Some(_) => moved,
                None => return false,
            },
            Class::Bounded(_) if class.wraps() => moved,
            Class::Bounded(_) => {
                let op = match direction {
                    Direction::Up => Binary::ShiftUp,
                    Direction::Down => Binary::ShiftDown,
                };
                let Some(result) = self.calculated(op, number, u64::from(by), class) else {
                    return false;
                };
                result
            }
            _ => return false,
        };
        if let Some(facts) = class.facts()
            && (shifted < facts.low || facts.high.is_some_and(|high| shifted > high))
        {
            return false;
        }
        self.folded[result.index()] = Some(shifted);
        rebuild.stands_for(result, b.constant(class, shifted));
        true
    }

    /// Returns the operand and the distance of the left shift that computed
    /// `value`. It looks through conversions between words and addresses,
    /// because an immediate natural is held as an address.
    fn moved_up(&self, source: &Program, mut value: ValueId) -> Option<LeftShift> {
        let word = |class: Class| matches!(class, Class::Word | Class::Address);
        loop {
            match self.wrote.typed(value)? {
                (Op::Convert { value: from }, class) if word(class) && word(source.class(from)) => {
                    value = from;
                }
                (
                    Op::Shift {
                        direction: Direction::Up,
                        value: from,
                        by,
                    },
                    Class::Word,
                ) => {
                    return Some(LeftShift {
                        input: from,
                        distance: by,
                    });
                }
                _ => return None,
            }
        }
    }

    /// Records that a conversion gives zero if it only keeps bits that a left
    /// shift cleared, such as the tag of an immediate natural.
    ///
    /// The conversion itself stays, so this returns `false`. The recorded
    /// number lets operations that read it be folded.
    pub(super) fn cleared(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        let Some(bits) = class.width() else {
            return false;
        };
        if class.wraps() || class.facts().is_none_or(|facts| facts.low > 0) {
            return false;
        }
        let Some(LeftShift { distance: by, .. }) = self.moved_up(rebuild.source(), value) else {
            return false;
        };
        if bits <= by {
            self.folded[result.index()] = Some(0);
        }
        false
    }

    /// Replaces `(x << n) >> n` with `x`, if `x` leaves `n` bits free at the
    /// top of a word. This happens when the number in an immediate natural is
    /// written and read back.
    pub(super) fn unshifted(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        by: u16,
        result: ValueId,
    ) -> bool {
        let (Some(word_bits), class) = (self.word_bits, rebuild.source().class(result)) else {
            return false;
        };
        let Some(LeftShift {
            input: from,
            distance: moved,
        }) = self.moved_up(rebuild.source(), value)
        else {
            return false;
        };
        let bounded = rebuild.value(from);
        let room = b
            .class(bounded)
            .width()
            .is_some_and(|bits| bits + by <= word_bits);
        if moved != by || !room || !b.class(bounded).fits(class, self.word) {
            return false;
        }
        rebuild.stands_for(result, bounded);
        true
    }

    /// Replaces a branch on a known condition with the body of the arm it
    /// takes, if that arm yields.
    pub(super) fn taken(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let source = rebuild.source();
        let Some(number) = self.number(condition) else {
            return false;
        };
        let arm = arms[usize::from(number == 0)];
        let Some(yielded) = source.yielded(arm) else {
            return false;
        };
        if !source.region(arm).params.is_empty()
            || yielded.len() != results.len()
            || yielded
                .iter()
                .zip(results)
                .any(|(&value, &result)| !source.class(value).fits(source.class(result), self.word))
        {
            return false;
        }
        for (op, written) in source.walk(arm) {
            if !rewrite::Pass::op(self, rebuild, b, *op, written) {
                rebuild.copy(b, *op, written, self);
            }
        }
        for (&result, &value) in results.iter().zip(yielded) {
            rebuild.stands_for(result, rebuild.value(value));
            self.folded[result.index()] = self.number(value);
        }
        true
    }

    /// Removes a conversion to a class that the value already fits, and
    /// converts constants in advance.
    pub(super) fn widened(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        let bounded = rebuild.value(value);
        if b.class(bounded).fits(class, self.word) {
            rebuild.stands_for(result, bounded);
            return true;
        }
        let Some(number) = self.number(value) else {
            return false;
        };
        if !matches!(class, Class::Bounded(_)) {
            return false;
        }
        rebuild.stands_for(result, b.constant(class, wrap(class, number)));
        true
    }

    /// Rewrites `x - c == k` to `x == k + c` and `c - x == k` to
    /// `x == c - k`. Only follow fits that preserve the difference.
    ///
    /// A list pattern tests whether the rest is empty by comparing the length
    /// less one with zero, then the length less two, and so on. Each test can
    /// compare the length itself instead, so the whole chain of differences is
    /// undone at once.
    ///
    /// If anything else reads one of the differences, the chain has to be
    /// computed anyway, and the comparison stays as it is.
    pub(super) fn equal_before_difference(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        let (start, mut equal) = match (self.number(left), self.number(right)) {
            (None, Some(asked)) => (left, asked),
            (Some(asked), None) => (right, asked),
            _ => return false,
        };
        let source = rebuild.source();
        let mut value = start;
        while self.other_uses[value.index()] == 0 {
            let difference = self.wrote.definitions.kept_from(value);
            let Some((Binary::Sub, [from, by])) = self.wrote.op(difference).and_then(Op::binary)
            else {
                break;
            };
            let (next, number) = match (self.number(from), self.number(by)) {
                (None, Some(c)) => (from, equal.checked_add(c)),
                (Some(c), None) => (by, c.checked_sub(equal)),
                _ => break,
            };
            let Some(number) = number else {
                return false;
            };
            if !Self::holds(source.class(next), number, self.word.bits()) {
                return false;
            }
            value = next;
            equal = number;
        }
        if value == start {
            return false;
        }
        let equal = b.constant(Class::Bounded(Bounds::new(equal, Some(equal))), equal);
        let compared = b.compare(Relation::Equal, rebuild.value(value), equal);
        rebuild.stands_for(result, compared);
        true
    }

    /// Joins constant differences whose intermediate results have no other
    /// reader: `(x - 1) - 1` becomes `x - 2`.
    pub(super) fn taken_at_once(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        let class = rebuild.source().class(result);
        let Some(mut total) = self.number(right) else {
            return false;
        };
        let mut value = left;
        while self.uses[value.index()] == 1
            && let Some((Binary::Sub, [from, by])) = self.wrote.op(value).and_then(Op::binary)
            && [right, by, value, from].map(|v| rebuild.source().class(v)) == [class; 4]
            && let Some(sum) = self.number(by).and_then(|by| total.checked_add(by))
            && Self::holds(class, sum, self.word.bits())
        {
            total = sum;
            value = from;
        }
        if value == left {
            return false;
        }
        let total = b.constant(class, total);
        let left_over = b.binary_at(class, Binary::Sub, rebuild.value(value), total);
        rebuild.stands_for(result, left_over);
        true
    }

    /// Returns whether a value of `class` can be `number`.
    fn holds(class: Class, number: u64, word_bits: u16) -> bool {
        match class {
            Class::Word => word_bits >= 64 || number >> word_bits == 0,
            class => class
                .facts()
                .and_then(|facts| facts.high)
                .is_some_and(|high| number <= high),
        }
    }

    /// Matches `value ∸ bound == 0` and returns `value` and `bound`, if both
    /// fit in a word, the test feeds one branch and the difference only
    /// feeds comparisons with constants.
    pub(super) fn left_nothing(&self, source: &Program, condition: ValueId) -> Option<BoundTest> {
        let [difference, right] = self.wrote.op(condition)?.compared(Relation::Equal)?;
        let [value, bound] = self.wrote.op(difference)?.binary_inputs(Binary::Monus)?;
        let in_a_word = |at: ValueId| match source.class(at) {
            Class::Word => true,
            class => class.facts().is_some_and(|facts| facts.high.is_some()),
        };
        (self.number(right) == Some(0)
            && self.uses[condition.index()] == 1
            // Earlier passes can still combine branches on a shared difference.
            && (self.uses[difference.index()] == 1 || self.legalized && self.other_uses[difference.index()] == 0)
            && in_a_word(value)
            && in_a_word(bound))
        .then_some(BoundTest { value, bound })
    }

    pub(super) fn places(&self, value: ValueId) -> Option<u32> {
        let number = self.number(value)?;
        number.is_power_of_two().then(|| number.trailing_zeros())
    }

    pub(super) fn number(&self, value: ValueId) -> Option<u64> {
        self.wrote
            .number(value)
            .or_else(|| self.folded[value.index()])
            .or_else(|| {
                let (Op::Convert { value: from }, class) = self.wrote.typed(value)? else {
                    return None;
                };
                let number = self
                    .wrote
                    .number(from)
                    .or_else(|| self.folded[from.index()])?;
                let fits = match class {
                    Class::Word => true,
                    Class::Bounded(facts) => {
                        number >= facts.low && facts.high.is_none_or(|high| number <= high)
                    }
                    _ => false,
                };
                fits.then_some(number)
            })
    }

    /// Moves a constant that is added to `address` into the offset, and
    /// returns the new pair.
    pub(super) fn effective(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        address: ValueId,
        offset: Offset,
    ) -> Option<EffectiveAddress> {
        self.displaced_index(rebuild, b, address, offset)
            .or_else(|| self.displaced(rebuild, b, address, offset))
    }

    /// Moves a constant term of a sum into the offset if the sum has no other
    /// reader.
    ///
    /// This waits until the word size is known, because the address has to
    /// wrap at that size.
    fn displaced(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        address: ValueId,
        offset: Offset,
    ) -> Option<EffectiveAddress> {
        let Offset::Bytes(at) = offset else {
            return None;
        };
        self.word_bits?;
        let (Op::Convert { value: sum }, Class::Address) = self.wrote.typed(address)? else {
            return None;
        };
        if self.uses[address.index()] != 1 || self.uses[sum.index()] != 1 {
            return None;
        }
        let OffsetTerm {
            rest,
            index,
            offset: by,
        } = self.known_term(sum)?;
        // Small forward offsets are the same number on every target.
        if at < 0 || by >= 1 << 14 {
            return None;
        }
        let at = at.checked_add(i32::try_from(by).ok()?)?;
        let index = rebuild.value(index);
        let base = rest.map_or(index, |rest| {
            let rest = rebuild.value(rest);
            // The sum has to wrap like a word, whatever the bounds of `rest`
            // are.
            let class = match b.class(rest) {
                Class::Address => Class::Address,
                _ => Class::Word,
            };
            b.binary_at(class, Binary::Add, rest, index)
        });
        let base = b.convert(Class::Address, base);
        Some(EffectiveAddress {
            address: base,
            offset: Offset::Bytes(at),
        })
    }

    /// Moves a constant that is added to an index into the offset, so that
    /// `base + (i + k) * size` becomes `base + i * size` with the offset
    /// `k * size`.
    ///
    /// All the elements read near `i` can then share one address.
    fn displaced_index(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        address: ValueId,
        offset: Offset,
    ) -> Option<EffectiveAddress> {
        let Offset::Bytes(at) = offset else {
            return None;
        };
        let (Op::Convert { value: sum }, Class::Address) = self.wrote.typed(address)? else {
            return None;
        };
        let (
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            Class::Word,
        ) = self.wrote.typed(sum)?
        else {
            return None;
        };
        [(left, right), (right, left)]
            .into_iter()
            .find_map(|(base, term)| {
                // The elements may start a constant number of bytes after
                // `base`.
                let (scaled, start) = self.past_index(term).unwrap_or((term, 0));
                let (sum, scale) = self.scaled_index(scaled)?;
                let (index, by) = self.past_index(sum)?;
                // If something else reads the sum, it has to be computed
                // anyway, and using the index as well would keep both values
                // in use.
                if self.uses[sum.index()] != 1 {
                    return None;
                }
                let at = i64::from(at)
                    .checked_add(start)?
                    .checked_add(by.checked_mul(scale.bytes())?)?;
                // Small forward offsets are the same number on every target.
                let at = i32::try_from(at)
                    .ok()
                    .filter(|at| (0..1 << 14).contains(at))?;
                let address = Self::element(b, rebuild.value(base), rebuild.value(index), scale);
                Some(EffectiveAddress {
                    address,
                    offset: Offset::Bytes(at),
                })
            })
    }

    fn element(b: &mut Builder, base: ValueId, index: ValueId, scale: Scale) -> ValueId {
        let scaled = scale.of(b, index);
        let class = match b.class(base) {
            Class::Address => Class::Address,
            _ => Class::Word,
        };
        let address = b.binary_at(class, Binary::Add, base, scaled);
        b.convert(Class::Address, address)
    }

    /// Splits `scaled` into an index and the size of an element. If it isn't a
    /// shift or a product by a constant, it counts bytes.
    fn scaled_index(&self, scaled: ValueId) -> Option<(ValueId, Scale)> {
        if !self.in_a_word(scaled) {
            return None;
        }
        Some(match self.wrote.op(scaled) {
            Some(Op::Shift {
                direction: Direction::Up,
                value,
                by,
            }) if by < 16 => (value, Scale::Shift(by)),
            Some(Op::Binary {
                op: Binary::Mul,
                left,
                right,
            }) => match (self.number(left), self.number(right)) {
                (_, Some(size)) if size < 1 << 14 => (left, Scale::sized(size)),
                (Some(size), _) if size < 1 << 14 => (right, Scale::sized(size)),
                _ => (scaled, Scale::Bytes),
            },
            _ => (scaled, Scale::Bytes),
        })
    }

    /// Splits `sum` into an index and a constant, which is negative for a
    /// difference.
    fn past_index(&self, sum: ValueId) -> Option<(ValueId, i64)> {
        let Op::Binary { op, left, right } = self.wrote.op(sum)? else {
            return None;
        };
        if !self.in_a_word(sum) {
            return None;
        }
        // A word's constant is read as signed, because subtracting can be
        // written as adding a number that wraps.
        let signed = |value: ValueId| self.number(value).map(u64::cast_signed);
        let (index, by) = match (op, signed(left), signed(right)) {
            (Binary::Add, _, Some(by)) => (left, by),
            (Binary::Add, Some(by), _) => (right, by),
            (Binary::Sub, _, Some(by)) => (left, by.checked_neg()?),
            _ => return None,
        };
        (self.in_a_word(index) && by.unsigned_abs() < 1 << 14).then_some((index, by))
    }

    /// Returns whether arithmetic on `value` is either exact or wraps at the
    /// same size as an address.
    fn in_a_word(&self, value: ValueId) -> bool {
        let source = self.wrote.source;
        match source.class(value) {
            Class::Word => self.word_bits.is_some(),
            class @ Class::Bounded(_) => self
                .word_bits
                .zip(class.width())
                .is_some_and(|(word, bits)| bits <= word),
            _ => false,
        }
    }

    fn known_term(&self, sum: ValueId) -> Option<OffsetTerm> {
        let Sum { left, right } = self.word_sum(sum)?;
        if let Some(by) = self.number(left) {
            return Some(OffsetTerm {
                rest: None,
                index: right,
                offset: by,
            });
        }
        if let Some(by) = self.number(right) {
            return Some(OffsetTerm {
                rest: None,
                index: left,
                offset: by,
            });
        }
        let (rest, inner) = [(left, right), (right, left)]
            .into_iter()
            .find(|&(_, inner)| self.word_sum(inner).is_some() && self.uses[inner.index()] == 1)?;
        let Sum {
            left: first,
            right: second,
        } = self.word_sum(inner)?;
        match (self.number(first), self.number(second)) {
            (Some(by), _) => Some(OffsetTerm {
                rest: Some(rest),
                index: second,
                offset: by,
            }),
            (_, Some(by)) => Some(OffsetTerm {
                rest: Some(rest),
                index: first,
                offset: by,
            }),
            _ => None,
        }
    }

    fn word_sum(&self, value: ValueId) -> Option<Sum> {
        match self.wrote.typed(value)? {
            (
                Op::Binary {
                    op: Binary::Add,
                    left,
                    right,
                },
                Class::Word,
            ) => Some(Sum { left, right }),
            _ => None,
        }
    }

    pub(super) fn folding(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Binary,
        [left, right]: [ValueId; 2],
        result: ValueId,
    ) -> bool {
        let class = rebuild.source().class(result);
        if !matches!(class, Class::Word | Class::Bounded(_)) {
            return false;
        }
        let (x, y) = (self.number(left), self.number(right));
        if let (Some(x), Some(y)) = (x, y)
            && let Some(value) = self.calculated(op, x, y, class)
        {
            self.folded[result.index()] = Some(value);
            rebuild.stands_for(result, b.constant(class, value));
            return true;
        }
        let same = match (op, x, y) {
            (Binary::Add | Binary::Sub | Binary::Monus | Binary::Or | Binary::Xor, _, Some(0))
            | (Binary::Mul | Binary::Div, _, Some(1)) => Some(left),
            (Binary::Add | Binary::Or | Binary::Xor, Some(0), _) | (Binary::Mul, Some(1), _) => {
                Some(right)
            }
            _ => None,
        };
        if let Some(same) = same {
            let bounded = rebuild.value(same);
            if b.class(bounded).fits(class, self.word) {
                rebuild.stands_for(result, bounded);
                return true;
            }
        }
        if matches!(op, Binary::Mul | Binary::And) && (x == Some(0) || y == Some(0)) {
            self.folded[result.index()] = Some(0);
            rebuild.stands_for(result, b.constant(class, 0));
            return true;
        }
        false
    }

    /// Arithmetic on words can only be folded once the word size is known,
    /// because it wraps there.
    fn calculated(&self, op: Binary, x: u64, y: u64, class: Class) -> Option<u64> {
        let result = match class {
            Class::Word => {
                let bits = self.word.bits();
                let result = match op {
                    Binary::Add => x.wrapping_add(y),
                    Binary::Sub => x.wrapping_sub(y),
                    Binary::Monus => x.saturating_sub(y),
                    Binary::Mul => x.wrapping_mul(y),
                    Binary::MulHigh => high_word(x, y, bits)?,
                    Binary::Div => x.checked_div(y).unwrap_or(0),
                    Binary::Mod => x.checked_rem(y).unwrap_or(x),
                    Binary::And => x & y,
                    Binary::Or => x | y,
                    Binary::Xor => x ^ y,
                    Binary::ShiftUp | Binary::ShiftDown => return None,
                };
                return Some(if bits >= 64 {
                    result
                } else {
                    result & ((1 << bits) - 1)
                });
            }
            _ => match op {
                Binary::Add => x.checked_add(y)?,
                Binary::Sub => x.checked_sub(y)?,
                Binary::Monus => x.saturating_sub(y),
                Binary::Mul => x.checked_mul(y)?,
                Binary::MulHigh => return None,
                Binary::Div => x.checked_div(y).unwrap_or(0),
                Binary::Mod => x.checked_rem(y).unwrap_or(x),
                Binary::And => x & y,
                Binary::Or => x | y,
                Binary::Xor => x ^ y,
                Binary::ShiftUp => x
                    .checked_shl(u32::try_from(y).ok()?)
                    .filter(|m| m >> y == x)?,
                Binary::ShiftDown => x.checked_shr(u32::try_from(y).ok()?).unwrap_or(0),
            },
        };
        (wrap(class, result) == result).then_some(result)
    }

    pub(super) fn moved(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Binary,
        value: ValueId,
        power: ValueId,
        result: ValueId,
    ) -> bool {
        let Some((Binary::ShiftUp, [left, right])) = self.wrote.op(power).and_then(Op::binary)
        else {
            return false;
        };
        let class = rebuild.source().class(result);
        let by = rebuild.value(right);
        if !self.one(left) {
            return false;
        }
        // For a shift distance of the width or more, a wrapping product is
        // zero, but a shift instruction reduces the distance modulo the width
        // and keeps bits. Below the width, both drop the same bits.
        let below_width = || {
            let most = rebuild.source().class(right).facts().and_then(|f| f.high);
            most.zip(class.width())
                .is_some_and(|(most, bits)| most < u64::from(bits))
        };
        if op == Binary::ShiftUp && class.wraps() && !below_width() {
            return false;
        }
        let moved = if op == Binary::ShiftDown {
            let Dividend {
                value: x,
                class: work,
            } = self.dividend(rebuild, value, class);
            let moved = b.binary_at(work, op, x, by);
            if work == class {
                moved
            } else {
                b.convert(class, moved)
            }
        } else {
            b.binary_at(class, op, rebuild.value(value), by)
        };
        rebuild.stands_for(result, moved);
        true
    }

    /// Rewrites `(n + a) + b` to `n + (a + b)`, where `n` is a natural and the
    /// others are bounded. This saves an addition of naturals if nothing else
    /// reads the inner sum.
    pub(super) fn regrouped(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        sum: ValueId,
        q: ValueId,
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        if source.class(result) != Class::Natural || self.uses[sum.index()] != 1 {
            return false;
        }
        let Some((sum, q)) = self
            .natural_and_small(rebuild, sum)
            .zip(self.small_word(rebuild, q))
        else {
            return false;
        };
        let Some(small) = narrow(b, Binary::Add, sum.machine, q) else {
            return false;
        };
        let widened = b.convert(Class::Natural, small);
        let total = b.binary_at(Class::Natural, Binary::Add, sum.natural, widened);
        self.sums.insert(
            result,
            NaturalSum {
                natural: sum.natural,
                machine: small,
            },
        );
        rebuild.stands_for(result, total);
        true
    }

    /// Multiplies two bounded numbers as machine numbers if the product fits
    /// in a word, and converts the result to a natural.
    pub(super) fn narrowed_product(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        if rebuild.source().class(result) != Class::Natural {
            return false;
        }
        let Some((p, q)) = self
            .small_word(rebuild, left)
            .zip(self.small_word(rebuild, right))
        else {
            return false;
        };
        let Some(product) = narrow(b, Binary::Mul, p, q) else {
            return false;
        };
        let fits = b
            .class(product)
            .facts()
            .and_then(Bounds::width)
            .is_some_and(|bits| bits <= self.word.bits());
        if !fits {
            return false;
        }
        self.small.insert(result, product);
        rebuild.stands_for(result, b.convert(Class::Natural, product));
        true
    }

    /// Returns the operands of `sum` if it adds a natural and a bounded
    /// number.
    fn natural_and_small(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        sum: ValueId,
    ) -> Option<NaturalSum> {
        if let Some(&written) = self.sums.get(&sum) {
            return Some(written);
        }
        let (
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            Class::Natural,
        ) = self.wrote.typed(sum)?
        else {
            return None;
        };
        let (natural, machine) = match (
            self.small_word(rebuild, left),
            self.small_word(rebuild, right),
        ) {
            (Some(machine), None) => (right, machine),
            (None, Some(machine)) => (left, machine),
            _ => return None,
        };
        Some(NaturalSum {
            natural: rebuild.value(natural),
            machine,
        })
    }

    /// Returns the bounded number, in the rebuilt program, that `value` is
    /// converted from.
    pub(super) fn small_word(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        value: ValueId,
    ) -> Option<ValueId> {
        self.small.get(&value).copied().or_else(|| {
            self.widened_word(rebuild.source(), value)
                .map(|from| rebuild.value(from))
        })
    }

    pub(super) fn widened_word(&self, source: &Program, value: ValueId) -> Option<ValueId> {
        let (Op::Convert { value: from }, Class::Natural) = self.wrote.typed(value)? else {
            return None;
        };
        matches!(source.class(from), Class::Bounded(_))
            .then_some(from)
            .filter(|&from| {
                source
                    .class(from)
                    .facts()
                    .and_then(|facts| facts.high)
                    .is_some()
            })
    }

    pub(super) fn one(&self, value: ValueId) -> bool {
        match self.wrote.typed(value) {
            Some((
                Op::Convert { value: from },
                Class::Natural | Class::Word | Class::Bounded(_),
            )) => self.number(from) == Some(1),
            _ => self.number(value) == Some(1),
        }
    }

    /// Finds the narrowest class that a quotient or remainder of `value` can
    /// be computed at, since machine arithmetic is cheaper than arithmetic on
    /// naturals.
    ///
    /// Neither result is larger than the dividend, but both can be zero, so
    /// the class starts at zero.
    fn dividend(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        mut value: ValueId,
        class: Class,
    ) -> Dividend {
        let source = rebuild.source();
        let widened = |from: Class, to: Class| {
            matches!(from, Class::Bounded(_) | Class::Word)
                && (to == Class::Natural || from.fits(to, self.word))
        };
        while let Some((Op::Convert { value: from }, to)) = self.wrote.typed(value) {
            if !widened(source.class(from), to) {
                break;
            }
            value = from;
        }
        let narrowest = source.class(value);
        let work = if widened(narrowest, class) {
            narrowest.down_to_zero()
        } else {
            class
        };
        Dividend {
            value: rebuild.value(value),
            class: work,
        }
    }

    /// Computes `value % (1 << n)` as `value - ((value >> n) << n)`. The
    /// shifted value is never larger than the dividend, so it fits in the same
    /// class.
    pub(super) fn below_moved(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        power: ValueId,
        result: ValueId,
    ) -> bool {
        let Some((Binary::ShiftUp, [left, right])) = self.wrote.op(power).and_then(Op::binary)
        else {
            return false;
        };
        if !self.one(left) {
            return false;
        }
        let class = rebuild.source().class(result);
        let Dividend {
            value: x,
            class: work,
        } = self.dividend(rebuild, value, class);
        let by = rebuild.value(right);
        let down = b.binary_at(work, Binary::ShiftDown, x, by);
        let back = b.binary_at(work, Binary::ShiftUp, down, by);
        let left_over = b.binary_at(work, Binary::Sub, x, back);
        let left_over = if work == class {
            left_over
        } else {
            b.convert(class, left_over)
        };
        rebuild.stands_for(result, left_over);
        true
    }

    /// Joins tests for clear bits: `a & m == 0` and `b & m == 0` becomes
    /// `(a | b) & m == 0`.
    pub(super) fn clear_together(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        [left, right]: [ValueId; 2],
        result: ValueId,
    ) -> bool {
        let tested = self.clear_bits(left).zip(self.clear_bits(right));
        let Some(((mut words, mask), (more, other))) = tested else {
            return false;
        };
        words.extend(more);
        let is_word = |&value: &ValueId| rebuild.source().class(value) == Class::Word;
        if mask != other || !words.iter().all(is_word) {
            return false;
        }
        let words = words.into_iter().map(|word| rebuild.value(word));
        let any = words.reduce(|any, word| b.binary(Binary::Or, any, word));
        let mask = b.constant(Class::Word, mask);
        let any = b.binary(Binary::And, any.expect("a word on each side"), mask);
        let none = b.constant(Class::Word, 0);
        rebuild.stands_for(result, b.compare(Relation::Equal, any, none));
        true
    }

    /// Returns the values that `test` requires to have none of the bits in a
    /// mask, and the mask.
    fn clear_bits(&self, test: ValueId) -> Option<(Vec<ValueId>, u64)> {
        match self.wrote.op(test)? {
            Op::Binary {
                op: Binary::And,
                left,
                right,
            } => {
                let (mut words, mask) = self.clear_bits(left)?;
                let (more, other) = self.clear_bits(right)?;
                words.extend(more);
                (mask == other).then_some((words, mask))
            }
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } if self.number(right) == Some(0) => match self.wrote.op(left)? {
                Op::Binary {
                    op: Binary::And,
                    left,
                    right,
                } => Some((vec![left], self.number(right)?)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Replaces a remainder by `2^bits` with a conversion to a narrower class.
    ///
    /// On targets without a division instruction, this avoids a loop over the
    /// bits of the dividend. It handles powers up to 2^64.
    pub(super) fn remainder(
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        bits: u64,
        result: ValueId,
    ) -> bool {
        let Some(bits) = u16::try_from(bits).ok().filter(|&bits| bits <= 64) else {
            return false;
        };
        let class = Class::fixed(bits);
        let low = b.convert(class, rebuild.value(left));
        let narrowed = if rebuild.source().class(result) == Class::Natural {
            b.convert(Class::Natural, low)
        } else {
            low
        };
        rebuild.stands_for(result, narrowed);
        true
    }

    /// Computes only the low bits of a natural expression that is converted to
    /// a bounded class.
    ///
    /// Reduction modulo 2^64 can be moved inside additions and
    /// multiplications. It can also be moved inside a monus whose right
    /// operand is never larger than its left.
    pub(super) fn wrapping(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        if !matches!(class, Class::Bounded(_)) || !self.computed(rebuild.source(), value) {
            return false;
        }
        let Some(low) = self.low(rebuild, b, value, LOW_DEPTH) else {
            return false;
        };
        let low = if b.class(low).fits(class, self.word) {
            low
        } else {
            b.convert(class, low)
        };
        rebuild.stands_for(result, low);
        true
    }

    fn computed(&self, source: &Program, value: ValueId) -> bool {
        let Some((Op::Binary { op, left, right }, Class::Natural)) = self.wrote.typed(value) else {
            return false;
        };
        op == Binary::Mod && self.kept(source, right).is_some()
            || self.carried(source, op, left, right).is_some()
    }

    /// Returns the wrapping form of `op`. A monus becomes a subtraction only
    /// if it can't saturate.
    pub(super) fn carried(
        &self,
        source: &Program,
        op: Binary,
        left: ValueId,
        right: ValueId,
    ) -> Option<Binary> {
        match op {
            Binary::Add | Binary::Mul => Some(op),
            Binary::Monus if self.no_less(source, left, right) => Some(Binary::Sub),
            _ => None,
        }
    }

    /// Rebuilds `value` modulo 2^64 from the low bits of its operands. `depth`
    /// limits how many operations it looks through.
    pub(super) fn low(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        depth: u8,
    ) -> Option<ValueId> {
        let source = rebuild.source();
        let class = source.class(value);
        let wide = Class::fixed(64);
        match class {
            Class::Bounded(_) => return Some(rebuild.value(value)),
            Class::Word => return Some(b.convert(wide, rebuild.value(value))),
            Class::Natural => {}
            Class::Cell(_) | Class::Buffer(_) | Class::Address | Class::Frame(_) => return None,
        }
        let stands = |b: &mut Builder| Some(b.convert(wide, rebuild.value(value)));
        let Some(depth) = depth.checked_sub(1) else {
            return stands(b);
        };
        let Some(op) = self.wrote.op(value) else {
            return stands(b);
        };
        match op {
            Op::Convert { value: from } if source.class(from) != Class::Natural => {
                self.low(rebuild, b, from, depth)
            }
            Op::NaturalConstant(_) | Op::Constant { .. } => {
                let digits = self.known(source, value)?.to_u64_digits();
                let number = digits.first().copied().unwrap_or(0);
                Some(b.constant(Class::Bounded(Bounds::at(number)), number))
            }
            Op::Binary { op, left, right } => {
                if op == Binary::Mod
                    && let Some(bits) = self.kept(source, right)
                {
                    return self.low_kept(rebuild, b, left, bits, depth);
                }
                let Some(op) = self.carried(source, op, left, right) else {
                    return stands(b);
                };
                let left = self.low(rebuild, b, left, depth)?;
                let right = self.low(rebuild, b, right, depth)?;
                Some(b.binary_at(wide, op, left, right))
            }
            _ => stands(b),
        }
    }

    fn low_kept(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        bits: u64,
        depth: u8,
    ) -> Option<ValueId> {
        let low = self.low(rebuild, b, value, depth)?;
        let Some(bits) = u16::try_from(bits).ok().filter(|&bits| bits < 64) else {
            return Some(low);
        };
        let kept = Class::fixed(bits);
        if b.class(low).fits(kept, self.word) {
            return Some(low);
        }
        Some(b.convert(kept, low))
    }

    /// Returns whether `left` is known to be at least `right`, so that a monus
    /// is an ordinary subtraction.
    fn no_less(&self, source: &Program, left: ValueId, right: ValueId) -> bool {
        let Some(most) = self.most(source, right) else {
            return false;
        };
        if self.known(source, left).is_some_and(|known| known >= most) {
            return true;
        }
        let Some((Binary::Add, [one, other])) = self.wrote.op(left).and_then(Op::binary) else {
            return false;
        };
        [one, other]
            .into_iter()
            .filter_map(|side| self.known(source, side))
            .any(|added| added >= most)
    }

    fn most(&self, source: &Program, value: ValueId) -> Option<BigUint> {
        let bounded = match self.wrote.typed(value) {
            Some((Op::Convert { value: from }, Class::Natural)) => source.class(from),
            _ => source.class(value),
        };
        bounded.facts()?.high.map(BigUint::from)
    }

    pub(super) fn known(&self, source: &Program, value: ValueId) -> Option<BigUint> {
        match self.wrote.typed(value)? {
            (Op::NaturalConstant(data), ..) => {
                Some(BigUint::from_bytes_le(source.datum_bytes(data)))
            }
            (Op::Constant { value }, ..) => Some(BigUint::from(value)),
            (Op::Convert { value: from }, Class::Natural) => self.number(from).map(BigUint::from),
            _ => self.number(value).map(BigUint::from),
        }
    }

    pub(super) fn kept(&self, source: &Program, modulus: ValueId) -> Option<u64> {
        let number = self.known(source, modulus)?;
        (number.count_ones() == 1).then(|| number.bits() - 1)
    }

    pub(super) fn masked(&self, source: &Program, mask: ValueId) -> Option<u64> {
        let number = self.known(source, mask)? + 1u32;
        (number.count_ones() == 1).then(|| number.bits() - 1)
    }
}

/// Applies `op` to two bounded numbers in a class that holds every result, or
/// returns `None` if that class would be too wide.
fn narrow(b: &mut Builder, op: Binary, p: ValueId, q: ValueId) -> Option<ValueId> {
    let high = |value: ValueId| b.class(value).facts().and_then(|facts| facts.high);
    let (p_high, q_high) = (high(p)?, high(q)?);
    let most = match op {
        Binary::Add => p_high.checked_add(q_high)?,
        Binary::Mul => p_high.checked_mul(q_high)?,
        _ => return None,
    };
    if most >= 1 << 62 {
        return None;
    }
    let bounded = Class::Bounded(Bounds::new(0, Some(most)));
    let [p, q] = [p, q].map(|value| b.convert(bounded, value));
    Some(b.binary_at(bounded, op, p, q))
}
