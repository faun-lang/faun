use super::{
    BigUint, Binary, Bounds, Builder, Class, Direction, Exit, LOW_DEPTH, Offset, Op, Program,
    RegionId, Relation, Simplify, ValueId, high_word, rewrite, wrap,
};

struct OffsetTerm {
    rest: Option<ValueId>,
    index: ValueId,
    offset: u64,
}

impl Simplify {
    /// A number known before the program runs, converted: the number the
    /// conversion keeps, known for whatever reads it, and written as a
    /// constant where it is read as a word.
    ///
    /// A handle is converted to an address and back as legalization takes
    /// a natural apart, so a small natural written as a constant is known
    /// through both, and asking whether it names an object is answered.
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
        // A number is followed to a word only from an address: the handle
        // a natural constant is, read back as the word it is to ask what
        // it holds. Any other number read as a word stays the conversion
        // it was, as it was before this was written.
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
            Class::Cell | Class::Buffer | Class::Natural => return false,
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
        // At a word, or a class as wide, the bits moved past its top are
        // gone; anything narrower has to hold what it comes to.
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
    fn moved_up(&self, source: &Program, mut value: ValueId) -> Option<(ValueId, u16)> {
        let word = |class: Class| matches!(class, Class::Word | Class::Address);
        loop {
            match self.wrote.0[value.index()]? {
                (Op::Convert { value: from }, class, _)
                    if word(class) && word(source.class(from)) =>
                {
                    value = from;
                }
                (
                    Op::Shift {
                        direction: Direction::Up,
                        value: from,
                        by,
                    },
                    Class::Word,
                    _,
                ) => return Some((from, by)),
                _ => return None,
            }
        }
    }

    /// The low bits of a value moved up some places are nought: kept to no
    /// more bits than it was moved, it is nought, as an immediate natural's
    /// tag is. Said of the conversion, which is left where it stands, so
    /// that what asks of it is answered.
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
        let Some((_, by)) = self.moved_up(rebuild.source(), value) else {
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
        let Some((from, moved)) = self.moved_up(rebuild.source(), value) else {
            return false;
        };
        let bounded = rebuild.value(from);
        let room = b
            .class(bounded)
            .width()
            .is_some_and(|bits| bits + by <= word_bits);
        if moved != by || !room || !b.class(bounded).fits(class) {
            return false;
        }
        rebuild.stands_for(result, bounded);
        true
    }

    /// A branch on a condition known before the program runs is the arm it
    /// takes, written where the branch was, where that arm yields: what it
    /// yields is what the branch answered.
    pub(super) fn taken(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let Some(number) = self.number(condition) else {
            return false;
        };
        let source = rebuild.source();
        let arm = arms[usize::from(number == 0)];
        let region = source.region(arm);
        let Some(terminator) = region.terminator else {
            return false;
        };
        if terminator.exit != Exit::Yield || !source.values(region.params).is_empty() {
            return false;
        }
        let yielded = source.values(terminator.values);
        if yielded.len() != results.len()
            || yielded
                .iter()
                .zip(results)
                .any(|(&value, &result)| !source.class(value).fits(source.class(result)))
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
    /// A value already narrow enough is read where it stands. One that is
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
        // A value already narrow enough is read as it stands: what it can
        // be, the wider class admits, so nothing happens in between. What it
        // is held at is asked of the program being written, since a rule
        // before this one may have made it narrower than it was.
        let bounded = rebuild.value(value);
        if b.class(bounded).fits(class) {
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
    /// right can be, or every bit flipped, which is every bit less it. So `!x + 1`, every bit less `x` and one more, is
    /// `0 - x`, the negation the word holds, with nothing written for it.
    pub(super) fn folded_past(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (difference, added): (ValueId, ValueId),
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        let class = source.class(result);
        let in_word = |class: Class| class.facts().and_then(|facts| facts.high) == Some(u64::MAX);
        let Some(k) = self.number(added) else {
            return false;
        };
        let Some((Op::Binary { op, left, right }, bounded, _)) = self.wrote.0[difference.index()]
        else {
            return false;
        };
        let (left, right) = match op {
            // Every bit flipped is every bit less the word.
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

    /// `value ∸ bound == 0`, for a bound known before the program runs, as
    /// `value < bound + 1`: where the value could be that next number, so
    /// that it is held at least as wide as the number it is compared with.
    /// For a bound worked out as the program runs, see [`Self::not_below`].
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
        let Some((
            Op::Binary {
                op: Binary::Monus,
                left: value,
                right: bound,
            },
            _,
            _,
        )) = self.wrote.0[left.index()]
        else {
            return false;
        };
        let Some(next) = self.number(bound).and_then(|bound| bound.checked_add(1)) else {
            return self.not_below(rebuild, b, (value, bound), (left, result));
        };
        let reaches = match rebuild.source().class(value) {
            Class::Word => self
                .word_bits
                .is_some_and(|bits| bits >= 64 || next >> bits == 0),
            class => class
                .facts()
                .and_then(|facts| facts.high)
                .is_some_and(|high| next <= high),
        };
        if !reaches {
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
    pub(super) fn left_nothing(
        &self,
        source: &Program,
        condition: ValueId,
    ) -> Option<(ValueId, ValueId)> {
        let (
            Op::Compare {
                relation: Relation::Equal,
                left: difference,
                right,
            },
            _,
            _,
        ) = self.wrote.0[condition.index()]?
        else {
            return None;
        };
        let (
            Op::Binary {
                op: Binary::Monus,
                left: value,
                right: bound,
            },
            _,
            _,
        ) = self.wrote.0[difference.index()]?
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
        .then_some((value, bound))
    }

    /// `value ∸ bound == 0` for a bound worked out as the program runs, both
    /// words: `bound < value` not holding. Only where nothing else reads the
    /// difference, which then goes, so that one comparison stands for a
    /// subtraction and a test rather than beside them.
    fn not_below(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (value, bound): (ValueId, ValueId),
        (difference, result): (ValueId, ValueId),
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

    /// How many places a value multiplies or divides by, where it is a power
    /// of two known before the program runs.
    pub(super) fn places(&self, value: ValueId) -> Option<u32> {
        let number = self.number(value)?;
        number.is_power_of_two().then(|| number.trailing_zeros())
    }

    /// The number an old value is, where a constant wrote it, it was
    /// worked out here from ones, or it is one of those held wider: a
    /// number is the same number at any class it fits.
    pub(super) fn number(&self, value: ValueId) -> Option<u64> {
        self.wrote
            .number(value)
            .or_else(|| self.folded[value.index()])
            .or_else(|| {
                let (Op::Convert { value: from }, class, _) = self.wrote.0[value.index()]? else {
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

    /// `value - bound == 0` for a natural and a bound known before the
    /// program runs: a natural's difference stops at nought too, and a
    /// natural reaches every number, so it is nought exactly where the value
    /// is below the bound and one. A pattern `Succ(Succ(_))` asks this of
    /// what the first `Succ` took apart.
    pub(super) fn natural_at_most(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (left, right): (ValueId, ValueId),
        result: ValueId,
    ) -> bool {
        let Some((
            Op::Binary {
                op: Binary::Sub,
                left: value,
                right: bound,
            },
            Class::Natural,
            _,
        )) = self.wrote.0[left.index()]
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

    /// The number a natural known before the program runs is: one written
    /// as a natural, or a word's number made one.
    fn natural_number(&self, value: ValueId) -> Option<u64> {
        match self.wrote.0[value.index()]? {
            (Op::Constant { value }, Class::Natural, _) => Some(value),
            (Op::Convert { value: from }, Class::Natural, _) => self.number(from),
            _ => None,
        }
    }

    /// An address a known number past another, as that other and an offset
    /// the number further on: `x + (c + y)` read at `k` is `x + y` read at
    /// `k + c`, and `c + y` is `y` read there. A machine reads the number
    /// as part of the address rather than adding it first. Only a sum
    /// nothing else reads is taken apart, so nothing is worked out twice,
    /// only once the word's width is known, since an address wraps at it,
    /// and only for a small number forward.
    pub(super) fn displaced(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        address: ValueId,
        offset: Offset,
    ) -> Option<(ValueId, Offset)> {
        let Offset::Bytes(at) = offset else {
            return None;
        };
        self.word_bits?;
        let (Op::Convert { value: sum }, Class::Address, _) = self.wrote.0[address.index()]? else {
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
        // A small number forward, so it is the same number on every word
        // and no target reads an offset back from where it starts.
        if at < 0 || by >= 1 << 14 {
            return None;
        }
        let at = at.checked_add(i32::try_from(by).ok()?)?;
        let index = rebuild.value(index);
        let base = rest.map_or(index, |rest| {
            b.binary(Binary::Add, rebuild.value(rest), index)
        });
        let base = if b.class(base) == Class::Address {
            base
        } else {
            b.convert(Class::Address, base)
        };
        Some((base, Offset::Bytes(at)))
    }

    /// A word sum as what else it adds, the rest of an inner sum, and the
    /// known number in that: `c + y` is nothing else, `y` and `c`, and
    /// `x + (c + y)`, with an inner sum nothing else reads, is `x`, `y`
    /// and `c`.
    fn known_term(&self, sum: ValueId) -> Option<OffsetTerm> {
        let (left, right) = self.word_sum(sum)?;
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
        let (first, second) = self.word_sum(inner)?;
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

    /// The operands of a word sum, which wraps at the word.
    fn word_sum(&self, value: ValueId) -> Option<(ValueId, ValueId)> {
        match self.wrote.0[value.index()]? {
            (
                Op::Binary {
                    op: Binary::Add,
                    left,
                    right,
                },
                Class::Word,
                _,
            ) => Some((left, right)),
            _ => None,
        }
    }

    /// Arithmetic whose answer is known, or is one of its operands.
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
        // What was there already, where it fits where it is read.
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
            if b.class(bounded).fits(class) {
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

    /// What `op` answers for two known numbers at `class`: modulo a word
    /// where the class is one and the program says how wide, and exactly
    /// where the class is a fit requirement the answer meets.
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

    /// A product or quotient by one moved up some places, which is its
    /// value moved that many places: where `power` was written as one
    /// moved up, `value` moved up or down by as many.
    pub(super) fn moved(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (op, value, power): (Binary, ValueId, ValueId),
        result: ValueId,
    ) -> bool {
        let Some((
            Op::Binary {
                op: Binary::ShiftUp,
                left,
                right,
            },
            ..,
        )) = self.wrote.0[power.index()]
        else {
            return false;
        };
        let class = rebuild.source().class(result);
        let by = rebuild.value(right);
        // A distance is a count of places, of whatever class: shifting
        // reads it at a width a target moves by.
        if !self.one(left) {
            return false;
        }
        // A product at a class that wraps may lose its top bits, which a
        // shift by a worked-out distance may not.
        if op == Binary::ShiftUp && class.wraps() {
            return false;
        }
        let moved = if op == Binary::ShiftDown {
            let (x, work) = self.dividend(rebuild, value, class);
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

    /// A natural sum `(x + p) + q` where `p` and `q` are numbers a word
    /// holds, widened, and nothing else reads `x + p`: `x + (p + q)`, the two
    /// small ones added in the word and widened once, so one natural sum is
    /// worked out rather than two, and what is added in is held in its word.
    pub(super) fn regrouped(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (sum, q): (ValueId, ValueId),
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        if source.class(result) != Class::Natural || self.uses[sum.index()] != 1 {
            return false;
        }
        let Some(((x, p), q)) = self
            .natural_and_small(source, sum)
            .zip(self.widened_word(source, q))
        else {
            return false;
        };
        let high = |value: ValueId| source.class(value).facts().and_then(|facts| facts.high);
        let Some(most) = high(p).zip(high(q)).and_then(|(p, q)| p.checked_add(q)) else {
            return false;
        };
        if most >= 1 << 62 {
            return false;
        }
        let bounded = Class::Bounded(Bounds {
            low: 0,
            high: Some(most),
        });
        let (p, q) = (rebuild.value(p), rebuild.value(q));
        let p = if b.class(p) == bounded {
            p
        } else {
            b.convert(bounded, p)
        };
        let q = if b.class(q) == bounded {
            q
        } else {
            b.convert(bounded, q)
        };
        let small = b.binary_at(bounded, Binary::Add, p, q);
        let small = b.convert(Class::Natural, small);
        let total = b.binary_at(Class::Natural, Binary::Add, rebuild.value(x), small);
        rebuild.stands_for(result, total);
        true
    }

    /// Of a natural sum, the natural added and the number a word holds
    /// that was widened to add to it, where it is one such.
    fn natural_and_small(&self, source: &Program, sum: ValueId) -> Option<(ValueId, ValueId)> {
        let (
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            Class::Natural,
            _,
        ) = self.wrote.0[sum.index()]?
        else {
            return None;
        };
        match (
            self.widened_word(source, left),
            self.widened_word(source, right),
        ) {
            (Some(p), None) => Some((right, p)),
            (None, Some(p)) => Some((left, p)),
            _ => None,
        }
    }

    /// The number a natural was widened from, where it is one a word holds.
    fn widened_word(&self, source: &Program, value: ValueId) -> Option<ValueId> {
        let (Op::Convert { value: from }, Class::Natural, _) = self.wrote.0[value.index()]? else {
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

    /// Whether an old value is one, written as a constant or widened from
    /// one, as a natural one is.
    pub(super) fn one(&self, value: ValueId) -> bool {
        match self.wrote.0[value.index()] {
            Some((
                Op::Convert { value: from },
                Class::Natural | Class::Word | Class::Bounded(_),
                _,
            )) => self.number(from) == Some(1),
            _ => self.number(value) == Some(1),
        }
    }

    /// The dividend a quotient or remainder is worked out on, and its class:
    /// what `value` was before it was only widened, since neither is more
    /// than the dividend, and a word is cheaper to work on than a natural.
    fn dividend(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        mut value: ValueId,
        class: Class,
    ) -> (ValueId, Class) {
        let source = rebuild.source();
        let widened = |from: Class, to: Class| {
            matches!(from, Class::Bounded(_) | Class::Word)
                && (to == Class::Natural || from.fits(to))
        };
        while let Some((Op::Convert { value: from }, to, _)) = self.wrote.0[value.index()] {
            if !widened(source.class(from), to) {
                break;
            }
            value = from;
        }
        let narrowest = source.class(value);
        let work = if widened(narrowest, class) {
            narrowest
        } else {
            class
        };
        (rebuild.value(value), work)
    }

    /// A remainder by one moved up some places is what is left of `value`
    /// once it is moved down and back up as many: `x - ((x >> k) << k)`.
    /// What goes back up is no more than `value`, so it fits wherever
    /// `value` does, and once `k` moves every bit out it is nought.
    pub(super) fn below_moved(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        power: ValueId,
        result: ValueId,
    ) -> bool {
        let Some((
            Op::Binary {
                op: Binary::ShiftUp,
                left,
                right,
            },
            ..,
        )) = self.wrote.0[power.index()]
        else {
            return false;
        };
        if !self.one(left) {
            return false;
        }
        let class = rebuild.source().class(result);
        let (x, work) = self.dividend(rebuild, value, class);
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

    /// A remainder by a power of two is the bits below it, which is what
    /// reading a value at that width already means; and so is the value
    /// masked by one less than the power, `x & 7` being `x % 8`, since a
    /// value here is never negative.
    ///
    /// This is how a language whose only number counts without a last step
    /// says a machine word. Left as a remainder it is a division: on a
    /// machine with no divide instruction, a loop over every bit of it.
    ///
    /// The power may be a natural, as a narrower word's `of_nat` divides
    /// by one, so long as it is no more than 2^64: what is kept of a
    /// natural is then a machine number, read as a natural again for
    /// whatever reads the remainder as one.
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
        // Narrower than what the remainder was worked out at, which is what
        // taking a remainder does and what anything reading it allows.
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

    /// A natural sum, difference or product read as a machine number,
    /// worked out at sixty-four bits instead.
    ///
    /// What a conversion to sixty-four bits keeps of a sum is the sum of
    /// what it keeps of each side, modulo 2^64, and the same for a product,
    /// and for a difference whose right side is never the larger. So the
    /// arithmetic under one goes to a class that [wraps](Class::wraps),
    /// down to what is already held as a machine number, what a natural
    /// conversion widened, a remainder by a power of two, which keeps the
    /// bits below it and so every bit read here where it is at least 2^64,
    /// or a natural known before the program runs. Anything else is read
    /// at sixty-four bits where it stands, which is what the conversion did
    /// to all of it.
    ///
    /// Read narrower, it is the same at sixty-four bits narrowed after. A
    /// `U32`'s arithmetic is a machine's already, worked out wide enough and
    /// narrowed after; it is only that nothing is held wider than sixty-four
    /// bits that leaves a natural, and only a natural is read this way.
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
        // Narrower, what the conversion keeps of that is what it kept of
        // the whole.
        let low = if b.class(low).fits(class) {
            low
        } else {
            b.convert(class, low)
        };
        rebuild.stands_for(result, low);
        true
    }

    /// Whether a natural was worked out by arithmetic this carries to
    /// sixty-four bits. A natural that was not is read where it stands.
    fn computed(&self, source: &Program, value: ValueId) -> bool {
        let Some((Op::Binary { op, left, right }, Class::Natural, _)) = self.wrote.0[value.index()]
        else {
            return false;
        };
        op == Binary::Mod && self.kept(source, right).is_some()
            || self.carried(source, op, left, right).is_some()
    }

    /// What a natural `op` of `left` and `right` is at a class that wraps,
    /// where it is the same there: a sum or a product, and a difference
    /// that never stops at nought.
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

    /// What `value` is modulo 2^64, as something written here: see
    /// [`Self::wrapping`]. Nothing where it is not a number. `depth` bounds
    /// how far down it looks, past which a value is read where it stands.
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
            Class::Cell | Class::Buffer | Class::Address => return None,
        }
        let stands = |b: &mut Builder| Some(b.convert(wide, rebuild.value(value)));
        let Some(depth) = depth.checked_sub(1) else {
            return stands(b);
        };
        let Some((op, ..)) = self.wrote.0[value.index()] else {
            return stands(b);
        };
        match op {
            // A machine number widened: what it was is every bit kept here.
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

    /// What a remainder of `value` by 2^`bits` is modulo 2^64: that many
    /// of the low bits of `value`, or every one of them where the power is
    /// at least 2^64.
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
        if b.class(low).fits(kept) {
            return Some(low);
        }
        Some(b.convert(kept, low))
    }

    /// Whether `left` is never less than `right`, so that a monus of them
    /// never stops at nought: where `left` is a number known before the
    /// program runs, or was written as something plus one, that is at
    /// least the most `right` can be. A word's difference from nought is
    /// the first: `0 - w` is written `(0 + 2^64) - w`, whose sum is
    /// worked out before this reads it.
    fn no_less(&self, source: &Program, left: ValueId, right: ValueId) -> bool {
        let Some(most) = self.most(source, right) else {
            return false;
        };
        if self.known(source, left).is_some_and(|known| known >= most) {
            return true;
        }
        let Some((
            Op::Binary {
                op: Binary::Add,
                left: one,
                right: other,
            },
            ..,
        )) = self.wrote.0[left.index()]
        else {
            return false;
        };
        [one, other]
            .into_iter()
            .filter_map(|side| self.known(source, side))
            .any(|added| added >= most)
    }

    /// The most a value can be, where its class or the machine number a
    /// natural widened says.
    fn most(&self, source: &Program, value: ValueId) -> Option<BigUint> {
        let bounded = match self.wrote.0[value.index()] {
            Some((Op::Convert { value: from }, Class::Natural, _)) => source.class(from),
            _ => source.class(value),
        };
        bounded.facts()?.high.map(BigUint::from)
    }

    /// The number a value is, natural or not, where it is known before the
    /// program runs.
    pub(super) fn known(&self, source: &Program, value: ValueId) -> Option<BigUint> {
        match self.wrote.0[value.index()]? {
            (Op::NaturalConstant(data), ..) => {
                Some(BigUint::from_bytes_le(source.datum_bytes(data)))
            }
            (Op::Constant { value }, ..) => Some(BigUint::from(value)),
            (Op::Convert { value: from }, Class::Natural, _) => {
                self.number(from).map(BigUint::from)
            }
            _ => self.number(value).map(BigUint::from),
        }
    }

    /// How many bits a remainder by `modulus` keeps, where it is a power of
    /// two known before the program runs: the power.
    pub(super) fn kept(&self, source: &Program, modulus: ValueId) -> Option<u64> {
        let number = self.known(source, modulus)?;
        (number.count_ones() == 1).then(|| number.bits() - 1)
    }

    /// How many bits a mask keeps, where it is one less than a power of
    /// two known before the program runs, every bit below that power set.
    pub(super) fn masked(&self, source: &Program, mask: ValueId) -> Option<u64> {
        let number = self.known(source, mask)? + 1u32;
        (number.count_ones() == 1).then(|| number.bits() - 1)
    }
}
