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

/// How an address counts an index: in elements of a power of two, of any
/// size, or in bytes.
#[derive(Clone, Copy)]
enum Scale {
    Shift(u16),
    Size(u64),
    Bytes,
}

impl Scale {
    /// Elements of `size` bytes, which a power of two shifts to.
    fn sized(size: u64) -> Self {
        match u16::try_from(size.trailing_zeros()) {
            Ok(0) if size == 1 => Self::Bytes,
            Ok(by) if size.is_power_of_two() => Self::Shift(by),
            _ => Self::Size(size),
        }
    }

    /// The bytes of one element.
    const fn bytes(self) -> i64 {
        match self {
            Self::Shift(by) => 1 << by,
            Self::Size(size) => size.cast_signed(),
            Self::Bytes => 1,
        }
    }

    /// The word `index` scaled, as the address had what it replaces.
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

/// A natural sum of a natural and a bounded number, in the new program.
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
    // Adding the same offset preserves order if neither sum can wrap.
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

    pub(super) fn exact_difference(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        let Op::Binary {
            op: Binary::Monus,
            left,
            right,
        } = op
        else {
            return false;
        };
        let result = results[0];
        let class = rebuild.source().class(result);
        if !self.implied.never_stops[result.index()] {
            return false;
        }
        let (left, right) = (rebuild.value(left), rebuild.value(right));
        let difference =
            if b.class(left).fits(class, self.word) && b.class(right).fits(class, self.word) {
                b.binary_at(class, Binary::Sub, left, right)
            } else {
                // The difference is below the left operand, but may be below
                // what either operand can be: `3109 - e` for `e` in
                // `2151..4196` is under `958`.
                let wide = self
                    .word
                    .widest(b.class(left), b.class(right))
                    .down_to_zero();
                let difference = b.binary_at(wide, Binary::Sub, left, right);
                b.convert(class, difference)
            };
        rebuild.stands_for(result, difference);
        true
    }

    /// A number known before the program runs, converted: the number the
    /// conversion keeps, known for whatever reads it, and written as a
    /// constant where it is read as a word.
    ///
    /// A handle is converted to an address and back as legalization takes
    /// a natural apart, so a small natural written as a constant is known
    /// through both, and asking whether it names an object is returned.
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

    /// A number known before the program runs, moved some places: the
    /// number it comes to, where it is one the class holds.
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

    /// What `value` was moved up from, and by how many places, where it
    /// was moved up at a word and read back, as a word or the address an
    /// immediate natural is, with nothing else done to it.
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

    /// The low bits of a value moved up some places are zero: kept to no
    /// more bits than it was moved, it is zero, as an immediate natural's
    /// tag is. Said of the conversion, which is left as is, so
    /// that what asks of it is returned.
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

    /// A value moved up some places at a word and down as many is what it
    /// was, where it had room at the top for them: an immediate natural's
    /// number, made one and read back.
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

    /// A branch on a condition known before the program runs, or one either
    /// arm of which returns what the other would, is the arm it takes, written
    /// where the branch was, where that arm yields: what it yields is what the
    /// branch returned.
    pub(super) fn taken(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let source = rebuild.source();
        let known = self.number(condition);
        let arm = match known {
            Some(number) => arms[usize::from(number == 0)],
            None => match self.equality_alone(source, condition, arms) {
                Some(arm) => arm,
                None => return false,
            },
        };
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

    /// A conversion that takes nothing off, and a constant read at another
    /// width.
    ///
    /// A value already narrow enough is read as is. One that is
    /// not, and is a number known before the program runs, is written at the
    /// width it is read at -- where that width is one this tier knows, which
    /// a machine word's is not.
    pub(super) fn widened(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        // An earlier rule may have narrowed the value, so check the rebuilt
        // program.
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

    /// Every bit of a sixty-four-bit word less `x`, where `x` is held in the
    /// word, is `x` with every bit flipped: an exclusive or, which takes no
    /// borrow from one digit to the next where a target holds the word in
    /// several, as a 16-bit or 32-bit one does. The ones go first, so a
    /// machine flipping in place flips them rather than `x`, which may
    /// still be read.
    pub(super) fn complemented(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        let class = source.class(result);
        let in_word = class.facts().and_then(|facts| facts.high) == Some(u64::MAX);
        if !in_word || self.number(left) != Some(u64::MAX) || !self.no_less(source, left, right) {
            return false;
        }
        let flipped = b.binary_at(
            class,
            Binary::Xor,
            rebuild.value(left),
            rebuild.value(right),
        );
        rebuild.stands_for(result, flipped);
        true
    }

    /// A number added to a difference from a number, in a sixty-four-bit
    /// word, is the difference from their sum: `(c - x) + k` is
    /// `(c + k) - x`, the sum taken in the word. The difference is one that
    /// never borrows: a word's, a monus whose left is at least the most its
    /// right can be, or every bit flipped, which is every bit less it. So `!x +
    /// 1`, every bit less `x` and one more, is
    /// `0 - x`, the negation the word holds, with nothing written for it.
    pub(super) fn folded_past(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        difference: ValueId,
        added: ValueId,
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        let class = source.class(result);
        let in_word = |class: Class| class.facts().and_then(|facts| facts.high) == Some(u64::MAX);
        let Some(k) = self.number(added) else {
            return false;
        };
        let Some((Op::Binary { op, left, right }, bounded)) = self.wrote.typed(difference) else {
            return false;
        };
        let (left, right) = match op {
            Binary::Xor if self.number(right) == Some(u64::MAX) => (right, left),
            _ => (left, right),
        };
        let never_borrows = match op {
            Binary::Sub => in_word(bounded),
            Binary::Monus => self.no_less(source, left, right),
            Binary::Xor => in_word(bounded) && self.number(left) == Some(u64::MAX),
            _ => false,
        };
        let Some(c) = self.number(left) else {
            return false;
        };
        if !in_word(class) || !never_borrows {
            return false;
        }
        let from = b.constant(class, c.wrapping_add(k));
        let folded = b.binary_at(class, Binary::Sub, from, rebuild.value(right));
        rebuild.stands_for(result, folded);
        true
    }

    /// `(x + c) - k`, where the sum and the difference are exact, is `x`
    /// moved by the constants' difference, and so is a monus, which keeps
    /// its floor where `k` is the larger: `x` less what `k` exceeds `c` by
    /// reaches zero exactly where the original does. A window `d` rows down
    /// from `y - 3` reads `y + d - 3`, which is `y` itself at its centre.
    pub(super) fn offset_difference(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Binary,
        sum: ValueId,
        taken: ValueId,
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        let class = source.class(result);
        let Some(k) = self.number(taken) else {
            return false;
        };
        let Some((x, c)) = self.exact_sum(sum) else {
            return false;
        };
        if !exact(class) {
            return false;
        }
        // A sum or difference reads its operands at its own class, which a
        // monus need not.
        let high = |class: Class| class.facts().and_then(|facts| facts.high);
        let read = high(source.class(x))
            .zip(high(class))
            .is_some_and(|(x, most)| x <= most);
        let x = rebuild.value(x);
        let moved = match c.cmp(&k) {
            std::cmp::Ordering::Equal => b.convert(class, x),
            std::cmp::Ordering::Greater if read => {
                let by = constant(b, c - k);
                b.binary_at(class, Binary::Add, x, by)
            }
            std::cmp::Ordering::Less if read || op == Binary::Monus => {
                let by = constant(b, k - c);
                b.binary_at(class, op, x, by)
            }
            _ => return false,
        };
        rebuild.stands_for(result, moved);
        true
    }

    /// `sum` as `x + c`, a value and a constant, where the sum is exact.
    fn exact_sum(&self, sum: ValueId) -> Option<(ValueId, u64)> {
        let (
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            added,
        ) = self.wrote.typed(sum)?
        else {
            return None;
        };
        let (x, c) = match (self.number(left), self.number(right)) {
            (None, Some(c)) => (left, c),
            (Some(c), None) => (right, c),
            _ => return None,
        };
        exact(added).then_some((x, c))
    }

    /// `x - c == k` is `x == c + k`. Lowering writes a difference only where
    /// it does not wrap, so taking `c` off is undone by adding it back, and
    /// a run of differences, each taking a constant off the last, is undone
    /// at once: a list's pattern asks whether each rest is empty, and asks
    /// so of its length less one, less two, and so on, each a sum of its
    /// own, where it can ask of the length itself. Where something else
    /// reads a difference of the run, as a walk reads the rest it goes on
    /// with, the run is worked out anyway, and asking whether one is zero
    /// is no dearer than asking of the number before it.
    pub(super) fn equal_before_difference(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        let (mut value, asked) = match (self.number(left), self.number(right)) {
            (None, Some(asked)) => (left, asked),
            (Some(asked), None) => (right, asked),
            _ => return false,
        };
        if !self.spare[value.index()] {
            return false;
        }
        let mut taken = 0u64;
        while let Some(Op::Binary {
            op: Binary::Sub,
            left: from,
            right: by,
        }) = self.wrote.op(value)
            && let Some(sum) = self.number(by).and_then(|by| taken.checked_add(by))
        {
            taken = sum;
            value = from;
        }
        let Some(equal) = asked.checked_add(taken) else {
            return false;
        };
        if taken == 0 || !Self::holds(rebuild.source().class(value), equal, Some(self.word.bits()))
        {
            return false;
        }
        let equal = b.constant(
            Class::Bounded(Bounds {
                low: equal,
                high: Some(equal),
            }),
            equal,
        );
        let compared = b.compare(Relation::Equal, rebuild.value(value), equal);
        rebuild.stands_for(result, compared);
        true
    }

    /// Whether a value of `class` can be `number`, in a word `word_bits`
    /// wide.
    fn holds(class: Class, number: u64, word_bits: Option<u16>) -> bool {
        match class {
            Class::Word => word_bits.is_some_and(|bits| bits >= 64 || number >> bits == 0),
            class => class
                .facts()
                .and_then(|facts| facts.high)
                .is_some_and(|high| number <= high),
        }
    }

    /// A constant-bound comparison requires room for the next value in the
    /// operand's width. For dynamic bounds, see [`Self::not_below`].
    pub(super) fn at_most(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        if self.number(right) != Some(0) {
            return false;
        }
        let Some(Op::Binary {
            op: Binary::Monus,
            left: value,
            right: bound,
        }) = self.wrote.op(left)
        else {
            return false;
        };
        let Some(next) = self.number(bound).and_then(|bound| bound.checked_add(1)) else {
            return self.not_below(rebuild, b, BoundTest { value, bound }, left, result);
        };
        if !Self::holds(rebuild.source().class(value), next, self.word_bits) {
            return false;
        }
        let next = b.constant(
            Class::Bounded(Bounds {
                low: next,
                high: Some(next),
            }),
            next,
        );
        let less = b.compare(Relation::Less, rebuild.value(value), next);
        rebuild.stands_for(result, less);
        true
    }

    /// The value and bound of `value ∸ bound == 0`, where that is
    /// `condition`, nothing else reads it or the difference, and both are
    /// words.
    pub(super) fn left_nothing(&self, source: &Program, condition: ValueId) -> Option<BoundTest> {
        let Op::Compare {
            relation: Relation::Equal,
            left: difference,
            right,
        } = self.wrote.op(condition)?
        else {
            return None;
        };
        let Op::Binary {
            op: Binary::Monus,
            left: value,
            right: bound,
        } = self.wrote.op(difference)?
        else {
            return None;
        };
        let in_a_word = |at: ValueId| match source.class(at) {
            Class::Word => true,
            class => class.facts().is_some_and(|facts| facts.high.is_some()),
        };
        (self.number(right) == Some(0)
            && self.uses[condition.index()] == 1
            && self.uses[difference.index()] == 1
            && in_a_word(value)
            && in_a_word(bound))
        .then_some(BoundTest { value, bound })
    }

    /// With no other users of the difference, one comparison replaces both
    /// the subtraction and the zero test.
    fn not_below(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        BoundTest { value, bound }: BoundTest,
        difference: ValueId,
        result: ValueId,
    ) -> bool {
        let in_a_word = |at: ValueId| match rebuild.source().class(at) {
            Class::Word => true,
            class => class.facts().is_some_and(|facts| facts.high.is_some()),
        };
        if self.uses[difference.index()] != 1 || !in_a_word(value) || !in_a_word(bound) {
            return false;
        }
        let below = b.compare(Relation::Less, rebuild.value(bound), rebuild.value(value));
        let zero = b.constant(Class::Bounded(Bounds::at(0)), 0);
        let no_more = b.compare(Relation::Equal, below, zero);
        rebuild.stands_for(result, no_more);
        true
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

    /// A natural difference reaches zero exactly when the value is at most
    /// the bound. A nested `Succ(Succ(_))` pattern can produce this shape.
    pub(super) fn natural_at_most(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        let Some((
            Op::Binary {
                op: Binary::Sub,
                left: value,
                right: bound,
            },
            Class::Natural,
        )) = self.wrote.typed(left)
        else {
            return false;
        };
        let next = self
            .natural_number(bound)
            .and_then(|bound| bound.checked_add(1));
        let (Some(next), Some(0)) = (next, self.natural_number(right)) else {
            return false;
        };
        let next = b.constant(Class::Natural, next);
        let less = b.compare(Relation::Less, rebuild.value(value), next);
        rebuild.stands_for(result, less);
        true
    }

    fn natural_number(&self, value: ValueId) -> Option<u64> {
        match self.wrote.typed(value)? {
            (Op::Constant { value }, Class::Natural) => Some(value),
            (Op::Convert { value: from }, Class::Natural) => self.number(from),
            _ => None,
        }
    }

    /// The address and offset that reach what `offset` from `address` does
    /// with a number of the address folded into the offset.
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

    /// Fold only a single-use sum with a small forward offset after the word
    /// size is known, so address arithmetic wraps at the right width.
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
        // A small forward offset represents the same number on every target.
        if at < 0 || by >= 1 << 14 {
            return None;
        }
        let at = at.checked_add(i32::try_from(by).ok()?)?;
        let index = rebuild.value(index);
        let base = rest.map_or(index, |rest| {
            let rest = rebuild.value(rest);
            // The sum wraps as the word it was, whatever bounds `rest` has.
            let class = match b.class(rest) {
                Class::Address => Class::Address,
                _ => Class::Word,
            };
            b.binary_at(class, Binary::Add, rest, index)
        });
        let base = if b.class(base) == Class::Address {
            base
        } else {
            b.convert(Class::Address, base)
        };
        Some(EffectiveAddress {
            address: base,
            offset: Offset::Bytes(at),
        })
    }

    /// Fold a number added to what an address counts in elements into the
    /// offset: the element `k` past an index is `k` elements further on
    /// from the index's own. The address is then of the index alone, which
    /// every element read from it shares.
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
                // The elements may themselves start a number of bytes on.
                let (scaled, start) = self.past_index(term).unwrap_or((term, 0));
                let (sum, scale) = self.scaled_index(scaled)?;
                let (index, by) = self.past_index(sum)?;
                // A sum read elsewhere stays, and the index beside it.
                if self.uses[sum.index()] != 1 {
                    return None;
                }
                let at = i64::from(at)
                    .checked_add(start)?
                    .checked_add(by.checked_mul(scale.bytes())?)?;
                // A small forward offset is the same number on every target.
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

    /// The address of the element at `index` from `base`.
    fn element(b: &mut Builder, base: ValueId, index: ValueId, scale: Scale) -> ValueId {
        let index = if b.class(index) == Class::Word {
            index
        } else {
            b.convert(Class::Word, index)
        };
        let scaled = scale.of(b, index);
        let class = match b.class(base) {
            Class::Address => Class::Address,
            _ => Class::Word,
        };
        let address = b.binary_at(class, Binary::Add, base, scaled);
        b.convert(Class::Address, address)
    }

    /// What `scaled` counts in elements, and the size of one: a word
    /// shifted up or multiplied by a number, or counted in bytes.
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

    /// The index `sum` is a number past, and the number, which may be
    /// before it: a sum or a difference that is exact or wraps as a word.
    fn past_index(&self, sum: ValueId) -> Option<(ValueId, i64)> {
        let Op::Binary { op, left, right } = self.wrote.op(sum)? else {
            return None;
        };
        if !self.in_a_word(sum) {
            return None;
        }
        // A word's number is read as signed: a step back wraps past zero.
        let signed = |value: ValueId| self.number(value).map(u64::cast_signed);
        let (index, by) = match (op, signed(left), signed(right)) {
            (Binary::Add, _, Some(by)) => (left, by),
            (Binary::Add, Some(by), _) => (right, by),
            (Binary::Sub, _, Some(by)) => (left, by.checked_neg()?),
            _ => return None,
        };
        (self.in_a_word(index) && by.unsigned_abs() < 1 << 14).then_some((index, by))
    }

    /// Whether `value` is a number of one word: one whose arithmetic is
    /// exact, or wraps where an address does.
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

    /// A word operation wraps when the program specifies the word width.
    fn calculated(&self, op: Binary, x: u64, y: u64, class: Class) -> Option<u64> {
        let result = match class {
            Class::Word => {
                let bits = self.word_bits?;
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
        let Some(Op::Binary {
            op: Binary::ShiftUp,
            left,
            right,
        }) = self.wrote.op(power)
        else {
            return false;
        };
        let class = rebuild.source().class(result);
        let by = rebuild.value(right);
        // The count must fit the width the target shifts by.
        if !self.one(left) {
            return false;
        }
        // A wrapping product by a power of two the width or more is zero,
        // where an instruction moves by the count modulo the width and
        // keeps bits. Below the width the two drop the same bits.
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

    /// Combining two widened word terms avoids a second natural addition when
    /// the inner sum has no other users.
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
        self.sums[result.index()] = Some(NaturalSum {
            natural: sum.natural,
            machine: small,
        });
        rebuild.stands_for(result, total);
        true
    }

    /// A product of two numbers whose bounds keep it within a word, as a
    /// product of those numbers converted.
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
        self.small[result.index()] = Some(product);
        rebuild.stands_for(result, b.convert(Class::Natural, product));
        true
    }

    /// A natural sum of a natural and a bounded number, each as the new
    /// program has it: one this pass wrote, or one it copied.
    fn natural_and_small(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        sum: ValueId,
    ) -> Option<NaturalSum> {
        if let Some(written) = self.sums[sum.index()] {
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

    /// The bounded number the new program has `value`, a natural, as a
    /// conversion of.
    fn small_word(&self, rebuild: &rewrite::Rebuild<'_>, value: ValueId) -> Option<ValueId> {
        self.small[value.index()].or_else(|| {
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

    /// Neither quotient nor remainder exceeds the dividend, and machine
    /// arithmetic costs less than natural arithmetic. Either may be zero,
    /// so the class keeps only the dividend's greatest.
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

    /// The shifted value fits wherever the dividend fits, since it cannot
    /// exceed it.
    pub(super) fn below_moved(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        power: ValueId,
        result: ValueId,
    ) -> bool {
        let Some(Op::Binary {
            op: Binary::ShiftUp,
            left,
            right,
        }) = self.wrote.op(power)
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

    /// A remainder by a power of two can be a width change.
    /// On targets without division, this avoids a loop over the dividend bits.
    /// Natural divisors up to 2^64 are supported.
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

    /// Reduction modulo 2^64 distributes over addition and multiplication, as
    /// well
    /// as a monus whose right operand never exceeds its left.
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

    /// Subtraction may wrap only when the monus would not saturate.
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

    /// The depth limit bounds how far the modulo rewrite looks below the
    /// conversion.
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

    /// A bound proving the left operand is at least the right enables wrapping
    /// subtraction. This includes a constant matching the maximum right
    /// operand.
    fn no_less(&self, source: &Program, left: ValueId, right: ValueId) -> bool {
        let Some(most) = self.most(source, right) else {
            return false;
        };
        if self.known(source, left).is_some_and(|known| known >= most) {
            return true;
        }
        let Some(Op::Binary {
            op: Binary::Add,
            left: one,
            right: other,
        }) = self.wrote.op(left)
        else {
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

/// `op` of two bounded numbers at a class bounding its result, where that
/// is within the limit a wide number is held to.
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
    let bounded = Class::Bounded(Bounds {
        low: 0,
        high: Some(most),
    });
    let [p, q] = [p, q].map(|value| {
        if b.class(value) == bounded {
            value
        } else {
            b.convert(bounded, value)
        }
    });
    Some(b.binary_at(bounded, op, p, q))
}

/// Whether `class` is a bounded number that does not wrap.
fn exact(class: Class) -> bool {
    matches!(class, Class::Bounded(_)) && !class.wraps()
}

/// `n` as a constant whose class holds only `n`.
fn constant(b: &mut Builder, n: u64) -> ValueId {
    b.constant(
        Class::Bounded(Bounds {
            low: n,
            high: Some(n),
        }),
        n,
    )
}
