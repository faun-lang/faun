//! Replaces a choice between constants by an index into a table that fits in
//! one word.

use super::{
    Binary, Builder, Class, Direction, Op, RegionId, Simplify, ValueId, Wrote, rewrite, wrap,
};

impl Simplify<'_> {
    pub(super) fn lookup(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder<'_>,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let &[result] = results else { return false };
        let class = rebuild.source().class(result);
        let Some(bits) = class.width() else {
            return false;
        };
        let stride = bits.next_power_of_two();
        let Some((index, table)) =
            self.wrote
                .table(condition, arms, class, stride, self.word.bits())
        else {
            return false;
        };
        let table = b.constant(Class::Word, table);
        let index = b.convert(Class::Word, rebuild.value(index));
        let by = u16::try_from(stride.trailing_zeros()).expect("word-sized entry");
        let offset = if by == 0 {
            index
        } else {
            b.shift(Class::Word, Direction::Up, index, by)
        };
        let distance = b.convert(
            Class::fixed(u16::try_from(self.word.bits().ilog2()).expect("word bits")),
            offset,
        );
        let shifted = b.binary(Binary::ShiftDown, table, distance);
        rebuild.stands_for(result, b.convert(class, shifted));
        true
    }
}

impl Wrote<'_> {
    fn table(
        &self,
        condition: ValueId,
        mut arms: [RegionId; 2],
        class: Class,
        stride: u16,
        word: u16,
    ) -> Option<(ValueId, u64)> {
        let (index, 0) = self.equals_constant(condition)? else {
            return None;
        };
        let bits = self.source.class(index).width()?;
        // The branches must cover every value of the index, with the last one
        // as the default. A choice between two values is left to ordinary
        // branches and selects.
        if !(2..=6).contains(&bits) || stride > word >> bits {
            return None;
        }
        let last = (1u16 << bits) - 1;
        let mut table = 0;
        for slot in 0..last {
            let entry = self.number(self.definitions.just_yields(arms[0], false)?)?;
            table |= wrap(class, entry) << (slot * stride);
            if slot + 1 == last {
                let entry = self.number(self.definitions.just_yields(arms[1], false)?)?;
                table |= wrap(class, entry) << (last * stride);
                break;
            }
            let nested = self.definitions.just_yields(arms[1], true)?;
            let Op::If {
                condition,
                then_region,
                else_region,
            } = self.op(nested)?
            else {
                return None;
            };
            if self.equals_constant(condition)? != (index, u64::from(slot + 1)) {
                return None;
            }
            arms = [then_region, else_region];
        }
        Some((index, table))
    }
}
