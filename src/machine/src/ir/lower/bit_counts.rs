use super::{Binary, Class, ValueId};
use crate::ir::Builder;

#[derive(Clone, Copy)]
pub(super) struct CountPlan {
    pub(super) word: u16,
    pub(super) method: CountMethod,
}

#[derive(Clone, Copy)]
pub(super) enum CountMethod {
    Native,
    Software,
}

fn bits_of(b: &mut Builder, count: barb::BitCount, value: ValueId, plan: CountPlan) -> ValueId {
    let CountPlan { word, method } = plan;
    if matches!(method, CountMethod::Native) {
        return b.count(count, value);
    }
    let bits = count.bits;
    let ones = |b: &mut Builder, value: ValueId| ones(b, bits, value, word);
    match count.count {
        barb::Count::Ones => ones(b, value),
        barb::Count::LeadingZeros => {
            let class = Class::fixed(bits);
            let mut smeared = value;
            let mut by = 1;
            while by < bits {
                let moved = b.shift(class, crate::ir::Direction::Down, smeared, by);
                smeared = b.binary_at(class, Binary::Or, smeared, moved);
                by *= 2;
            }
            let set = ones(b, smeared);
            let most = counted_class(bits);
            let width = b.constant(most, u64::from(bits));
            b.binary_at(most, Binary::Sub, width, set)
        }
        // The mask includes every bit when the input is zero.
        barb::Count::TrailingZeros => {
            let class = Class::fixed(bits);
            let all = mask(bits);
            let less = if class.wraps() {
                let one = b.constant(class, 1);
                b.binary_at(class, Binary::Sub, value, one)
            } else {
                let wider = Class::fixed(bits + 1);
                let all_of = b.constant(wider, all);
                let more = b.binary_at(wider, Binary::Add, value, all_of);
                b.convert(class, more)
            };
            let every = b.constant(class, all);
            let unset = b.binary_at(class, Binary::Xor, value, every);
            let below = b.binary_at(class, Binary::And, unset, less);
            ones(b, below)
        }
    }
}

const fn mask(bits: u16) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

fn counted_class(bits: u16) -> Class {
    Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(u64::from(bits)),
    })
}

/// Population count from Hacker’s Delight.
/// Narrow targets add byte counts with shifts to avoid a multiply routine.
fn ones(b: &mut Builder, bits: u16, value: ValueId, word: u16) -> ValueId {
    let class = Class::fixed(bits);
    let all = mask(bits);
    let pattern = |b: &mut Builder, of: u64| b.constant(class, of & all);
    let down = |b: &mut Builder, value: ValueId, by: u16| {
        b.shift(class, crate::ir::Direction::Down, value, by)
    };
    // The count in each pair cannot borrow from its neighbor.
    let halves = down(b, value, 1);
    let odd = pattern(b, 0x5555_5555_5555_5555);
    let high = b.binary_at(class, Binary::And, halves, odd);
    let pairs = b.binary_at(class, Binary::Sub, value, high);
    let even = pattern(b, 0x3333_3333_3333_3333);
    let low = b.binary_at(class, Binary::And, pairs, even);
    let moved = down(b, pairs, 2);
    let upper = b.binary_at(class, Binary::And, moved, even);
    let nibbles = b.binary_at(class, Binary::Add, low, upper);
    let moved = down(b, nibbles, 4);
    let both = b.binary_at(class, Binary::Add, nibbles, moved);
    let nibble = pattern(b, 0x0f0f_0f0f_0f0f_0f0f);
    let mut summed = b.binary_at(class, Binary::And, both, nibble);
    let most = counted_class(bits);
    if bits > 8 && word >= 32 {
        // Multiplication modulo 64 bits sums the bytes into the highest byte.
        let wide = Class::fixed(64);
        let lowered = b.convert(wide, summed);
        let ones = b.constant(wide, 0x0101_0101_0101_0101 & all);
        let product = b.binary_at(wide, Binary::Mul, lowered, ones);
        let top = b.shift(wide, crate::ir::Direction::Down, product, bits - 8);
        let low_byte = b.constant(wide, 0xff);
        let counted = b.binary_at(wide, Binary::And, top, low_byte);
        return b.convert(most, counted);
    }
    let mut by = 8;
    while by < bits {
        let moved = down(b, summed, by);
        summed = b.binary_at(class, Binary::Add, summed, moved);
        by *= 2;
    }
    let low_byte = b.constant(class, 0xff & all);
    let counted = b.binary_at(class, Binary::And, summed, low_byte);
    b.convert(most, counted)
}

fn word_counts(
    b: &mut Builder,
    count: barb::BitCount,
    value: ValueId,
    plan: CountPlan,
) -> Vec<ValueId> {
    let word = plan.word;
    let part = barb::BitCount {
        count: count.count,
        bits: word,
    };
    // Each word is read at the count's width: a value known to fit one word
    // has no higher word to shift down within its own class.
    let whole = Class::fixed(count.bits);
    (0..count.bits / word)
        .map(|at| {
            let moved = if at == 0 {
                value
            } else {
                b.shift(whole, crate::ir::Direction::Down, value, at * word)
            };
            let piece = b.convert(Class::fixed(word), moved);
            bits_of(b, part, piece, plan)
        })
        .collect()
}

/// A zero count extends across the next word only if this word is zero.
pub(super) fn bits_counted(
    b: &mut Builder,
    count: barb::BitCount,
    value: ValueId,
    plan: CountPlan,
) -> ValueId {
    let word = plan.word;
    if count.bits <= word {
        return bits_of(b, count, value, plan);
    }
    let most = Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(u64::from(count.bits)),
    });
    let counts = word_counts(b, count, value, plan);
    let onward = |b: &mut Builder, here: ValueId, after: ValueId| {
        let class = b.class(here);
        let whole = b.shift(
            class,
            crate::ir::Direction::Down,
            here,
            u16::try_from(word.trailing_zeros()).expect("a word's width"),
        );
        let more = b.binary_at(most, Binary::Mul, whole, after);
        b.binary_at(most, Binary::Add, here, more)
    };
    match count.count {
        barb::Count::Ones => counts[1..].iter().fold(counts[0], |sum, &next| {
            b.binary_at(most, Binary::Add, sum, next)
        }),
        barb::Count::TrailingZeros => counts
            .iter()
            .rev()
            .copied()
            .reduce(|after, here| onward(b, here, after))
            .expect("a count of at least one word"),
        barb::Count::LeadingZeros => counts
            .iter()
            .copied()
            .reduce(|after, here| onward(b, here, after))
            .expect("a count of at least one word"),
    }
}

#[cfg(test)]
#[path = "bit_counts_tests.rs"]
mod tests;
