//! Shared machine-IR natural arithmetic on digits a word wide.
//!
//! A natural is held in a word. One below half a word is an immediate: the
//! word is twice the number, so its lowest bit is clear, it is no object,
//! and it holds no claim. Anything larger is an object, named by its
//! address and one: every block and constant starts on a word, so its
//! address is even and the handle naming it odd, and an object may lie
//! anywhere memory is. Numbers are the common case and objects the rare
//! one, so the tag falls where arithmetic needs no correction -- a sum of
//! immediates is the immediate of the sum, and so is a remainder -- and the
//! one taken off a handle is taken where a digit routine starts, which reads
//! the object's digits a word at a time from there. Every natural is held
//! the one way its size says, so an immediate is always the smaller of an
//! immediate and an object, and immediates are ordered as the words holding
//! them are. Most numbers a program counts with are
//! small, so most arithmetic allocates nothing: each routine answers two
//! immediates itself where the answer is one, and legalization writes that
//! case where it calls one. Otherwise an immediate operand is boxed for as
//! long as the digit routine reading it takes, and a result small enough is
//! answered as an immediate.
//!
//! Inputs are borrowed; every natural result owns a claim, which for an
//! immediate is nothing. The caller must release it. Objects have three
//! target-word headers: total block bytes, reference count, and normalized
//! digit count. Each digit is a word, and the least significant comes
//! first, so a number takes as few loop steps as a word holds it in.
//!
//! Nothing here asks a target for more than a word's arithmetic, which
//! wraps: digits are added, taken and multiplied as the `digits` module says.
//!
//! Division is Knuth's algorithm D, a digit of the quotient at a time, each
//! estimated from the top digits and corrected, the top digits read as both
//! operands scaled so the divisor's top bit is set would hold them, though
//! neither is: the remainder is what is left. By a single digit it is short division,
//! which scales the dividend as it reads it and allocates only the quotient.
//! Static objects have an all-ones count. Mortal objects live in a private,
//! reusable, coalescing heap, none of which is in the image: where it grows,
//! the target's `grow` gives it its first arena on the first allocation and
//! a new one at least as large as the heap so far (on a 16-bit target, a
//! quarter as large) each time it is full, or,
//! where that is more than the target has, as much as is wanted; where it
//! does not, it is a fixed arena in the globals. Where there is no more,
//! exhaustion exits with status two. A block comes back with its digits unwritten: every
//! routine writes each digit before it reads it, the product's first row
//! too.
//!
//! Retain requires a live borrowed object; release requires an owned claim.
//! Both reject a zero reference count with exit(2), helping expose invalid
//! lifetime schedules. This does not validate arbitrary pointers or stale
//! pointers whose storage has already been reused. They count objects --
//! cells and buffers share them -- so a natural, which may be an immediate,
//! is retained and released through `Library::retain_value` and
//! `Library::release_value`, which look first.

// The generated arithmetic follows the usual a/b, i/j, carry notation.
#![allow(clippy::many_single_char_names)]

mod runs;

mod heap;
use heap::SizeClasses;
use heap::allocation;
use heap::counting;
mod operations;
use operations::addition;
use operations::bitwise_digits;
use operations::boxing;
use operations::comparison;
use operations::digit_reader;
use operations::digits_allocation;
use operations::finishing;
use operations::first_digit;
use operations::monus;
use operations::multiplication;
use operations::shifting_digits;
use operations::trimming;
use operations::{Carry, DigitTail, carried_on};
mod division;
use division::DivisionResult;
use division::Divisions;
use division::division;

use num_bigint::BigUint;

use super::digits::mul_wide;
use super::{
    Binary, Builder, Class, DataId, Direction, FunctionId, Offset, Program, Relation, ValueId,
    Width,
};
use runs::Runs;
pub use runs::{DIGIT_RUNS, Run};

/// How the runtime allocates heap space.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeapGrowth {
    Fixed,
    Dynamic,
}

/// How reference count changes are emitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReferenceCounts {
    Calls,
    Inline,
}

#[derive(Clone, Copy, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent switches, one per choice between speed and size"
)]
pub struct Config {
    pub word_bits: u16,
    /// The first arena a heap that grows asks the target for, or all of a
    /// heap that does not, which is then in the globals. A 16-bit heap that
    /// grows counts itself this large from the start and asks for a quarter
    /// of it, or of what it has, each time it is full.
    pub heap_bytes: usize,
    /// Whether the heap asks the target for more when it is full, rather
    /// than exiting. A target whose `grow` has nothing to bound it says no.
    pub growth: HeapGrowth,
    /// Whether the case of two immediates is written where a sum, a monus
    /// or an order is asked, rather than left to the call it saves: faster
    /// wherever a count goes round a loop, and larger at every site.
    pub inline_small: bool,
    /// Whether a claim taken or given up is counted where it is asked,
    /// leaving to the call only a count that fails, an immortal's, and the
    /// last claim, which frees: faster wherever a value is shared or let
    /// go, and larger at every site.
    pub reference_counts: ReferenceCounts,
    /// Whether each layout two sequences are joined in has a routine the
    /// joins call, which also grows the second at its front where the first
    /// has no room after it: a sequence built by joining pieces before it,
    /// `[x].concat(built)`, is then copied a bounded number of times rather
    /// than at every piece. A program joining nothing is unchanged, and one
    /// that joins is larger by the routine. Its calls take six values and
    /// answer two, so a target whose calls carry fewer says no.
    pub join_routines: bool,
    /// Whether the target runs the loops over a natural's digits -- a sum
    /// or a difference of two runs, and a run times a digit, written or
    /// added or taken from another -- as routines of its own, keeping each
    /// carry where its machine keeps one, rather than having them written
    /// here a word at a time. See [`DIGIT_RUNS`].
    pub digit_runs: bool,
    /// Whether a heap that grows keeps a list of free blocks for each small
    /// size: a block whose last claim goes is put on its size's, and an
    /// allocation of that size takes it back at once rather than searching
    /// the heap, which walks every live block between where the search
    /// starts and the first free one large enough. Before the heap would
    /// grow, the lists are given back to the search, which joins them as
    /// it joins any free blocks, so they never make it grow. Faster where
    /// a program frees and allocates as it goes, and larger by the lists'
    /// routines.
    pub size_classes: bool,
}

/// One inventory for helper requests, generated handles and omission tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Helper {
    Allocate,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    /// A quotient by a divisor known to fit a word, which only short
    /// division ever answers.
    DivWord,
    /// The same, for a remainder.
    ModWord,
    Compare,
    FromWord,
    ToWord,
    And,
    Or,
    Xor,
    /// A natural moved up a worked-out number of places.
    ShiftUp,
    /// A natural moved down a worked-out number of places.
    ShiftDown,
}

impl Helper {
    pub(super) const ALL: [Self; 16] = [
        Self::Allocate,
        Self::Add,
        Self::Sub,
        Self::Mul,
        Self::Div,
        Self::Mod,
        Self::DivWord,
        Self::ModWord,
        Self::Compare,
        Self::FromWord,
        Self::ToWord,
        Self::And,
        Self::Or,
        Self::Xor,
        Self::ShiftUp,
        Self::ShiftDown,
    ];

    #[expect(
        clippy::as_conversions,
        reason = "fieldless discriminants index the helper inventory"
    )]
    const fn index(self) -> usize {
        self as usize
    }

    pub(super) const fn arithmetic(op: Binary) -> Self {
        match op {
            Binary::Add => Self::Add,
            // A natural's subtraction is already truncated.
            Binary::Sub | Binary::Monus => Self::Sub,
            Binary::Mul => Self::Mul,
            Binary::Div => Self::Div,
            Binary::Mod => Self::Mod,
            Binary::And => Self::And,
            Binary::Or => Self::Or,
            Binary::Xor => Self::Xor,
            Binary::ShiftUp => Self::ShiftUp,
            Binary::ShiftDown => Self::ShiftDown,
            Binary::MulHigh => panic!("a high product is of words, not naturals"),
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Needs([bool; Helper::ALL.len()]);

impl Needs {
    pub(super) const fn insert(&mut self, helper: Helper) {
        self.0[helper.index()] = true;
    }

    pub(super) const fn contains(self, helper: Helper) -> bool {
        self.0[helper.index()]
    }
}

impl<const N: usize> From<[Helper; N]> for Needs {
    fn from(helpers: [Helper; N]) -> Self {
        let mut needs = Self::default();
        for helper in helpers {
            needs.insert(helper);
        }
        needs
    }
}

/// Which natural operations [`Library::inline`] writes the immediate case of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Inline {
    Add,
    Monus,
}

/// Claims counted where they are taken and given up, as
/// [`Config::reference_counts`] says: the count is moved here where it stays
/// between one and the most, which is where it neither fails, nor is an
/// immortal's, nor frees what it counts, and any other is left to a call.
#[derive(Clone, Copy, Debug)]
pub(super) struct Counting {
    /// The count an immortal object holds, which no claim changes.
    immortal: u64,
}

/// Whether a claim is taken or given up.
#[derive(Clone, Copy)]
enum Claim {
    Take,
    Give,
}

impl Counting {
    /// Take another claim to the object at `at`, from one to two short of
    /// an immortal's count here, and otherwise by `retain`.
    pub(super) fn take(self, b: &mut Builder<'_>, at: ValueId, retain: FunctionId) {
        self.count(b, at, Claim::Take, retain);
    }

    /// Give up a claim to the object at `at`, from two to one short of an
    /// immortal's count here, and otherwise by `last`, which gives up what
    /// the last claim held.
    pub(super) fn give(self, b: &mut Builder<'_>, at: ValueId, last: FunctionId) {
        self.count(b, at, Claim::Give, last);
    }

    fn count(self, b: &mut Builder<'_>, at: ValueId, claim: Claim, otherwise: FunctionId) {
        self.count_through(b, at, Offset::Words(1), claim, |b| {
            b.call(otherwise, &[at]);
        });
    }

    /// Count a claim in the word at `count` from `base`, and where that
    /// count fails, is an immortal's or frees, do `otherwise`.
    fn count_through(
        self,
        b: &mut Builder<'_>,
        base: ValueId,
        count: Offset,
        claim: Claim,
        otherwise: impl FnOnce(&mut Builder<'_>),
    ) {
        let refs = b.load(Width::Word, base, count);
        let (least, then) = match claim {
            Claim::Take => (1, 2),
            Claim::Give => (2, 1),
        };
        // One unsigned comparison asks for both ends at once: a count
        // below the least wraps round past the most. The next count is
        // worked out from what it compares, which is all that is held.
        let least = number(b, least);
        let above = sub(b, refs, least);
        let span = number(b, self.immortal - 2);
        let here = lt(b, above, span);
        b.if_(
            here,
            &[],
            |b| {
                let then = number(b, then);
                let next = add(b, above, then);
                b.store(Width::Word, base, count, next);
                b.yield_(&[]);
            },
            |b| {
                otherwise(b);
                b.yield_(&[]);
            },
        );
    }
}

/// Exported handles for requested operations; dependencies stay internal.
///
/// `retain` and `release` count claims on an object: a cell's, a buffer's or
/// a natural's. A natural value may instead be an immediate, which holds no
/// claim, so a natural is retained and released through
/// [`Library::retain_value`] and [`Library::release_value`], which look first.
#[derive(Clone, Debug)]
pub(super) struct Library {
    pub retain: FunctionId,
    pub release: FunctionId,
    /// Retain a natural where it is an object: one call wherever a natural
    /// is kept, rather than the look written out at each.
    keep: FunctionId,
    /// Release a natural where it is an object.
    drop: FunctionId,
    /// Whether [`Self::inline`] writes the case of two immediates out.
    inline_small: bool,
    /// How claims are counted where they are taken and given up, where
    /// they are.
    pub counting: Option<Counting>,
    /// Where immediates begin, as [`half`] says.
    pub half: u64,
    helpers: [Option<FunctionId>; Helper::ALL.len()],
}

impl Library {
    /// The value a natural known before the program runs is held as, where
    /// it is small enough to be an immediate.
    pub(super) fn small(&self, b: &mut Builder<'_>, n: u64) -> Option<ValueId> {
        (n < self.half).then(|| small(b, n))
    }

    /// The immediate holding `n`, a word known to be below half a word.
    pub(super) fn small_word(b: &mut Builder<'_>, n: ValueId) -> ValueId {
        small_word(b, n)
    }

    /// The word `n` as a natural: an immediate here where it is below half
    /// a word, as nearly every word made a natural is, and otherwise what
    /// `from_word` makes of it; favouring size, all of it `from_word`'s.
    pub(super) fn promoted(
        &self,
        b: &mut Builder<'_>,
        from_word: FunctionId,
        n: ValueId,
    ) -> ValueId {
        if !self.inline_small {
            return b.call_one(from_word, &[n]);
        }
        let top = number(b, self.half);
        let fits = lt(b, n, top);
        b.if_(
            fits,
            &[A],
            |b| {
                let encoded = small_word(b, n);
                b.yield_(&[encoded]);
            },
            |b| {
                let out = b.call_one(from_word, &[n]);
                b.yield_(&[out]);
            },
        )[0]
    }

    /// The handle naming a natural constant laid out as an object.
    pub(super) fn constant_handle(b: &mut Builder<'_>, data: DataId) -> ValueId {
        let at = b.address_of(data);
        handle(b, at)
    }

    /// Take another claim to a natural, where it is an object.
    pub(super) fn retain_value(&self, b: &mut Builder<'_>, value: ValueId) -> ValueId {
        match self.counting {
            // Taken by the call: written out at every site where a natural is
            // kept, the count was the larger part of a program holding many,
            // for the object a natural seldom is. A claim given up is still
            // counted here, which a loop after it runs no worse for.
            Some(_) => where_named(b, value, |b| {
                let at = object(b, value);
                b.call(self.retain, &[at]);
            }),
            None => {
                b.call(self.keep, &[value]);
            }
        }
        value
    }

    /// Give up a claim to a natural, where it is an object: by a call, its
    /// tag alone looked at here. Counting it here too was more code at
    /// every claim given up than the call it saves is worth, a natural
    /// that is an object being rare.
    pub(super) fn release_value(&self, b: &mut Builder<'_>, value: ValueId) {
        match self.counting {
            Some(_) => {
                where_named(b, value, |b| {
                    let at = object(b, value);
                    b.call(self.release, &[at]);
                });
            }
            None => {
                b.call(self.drop, &[value]);
            }
        }
    }

    /// Take another claim to the object at `at`.
    pub(super) fn retain_object(&self, b: &mut Builder<'_>, at: ValueId) -> ValueId {
        let Some(counting) = self.counting else {
            return b.call_one(self.retain, &[at]);
        };
        counting.take(b, at, self.retain);
        at
    }

    /// Give up a claim to the object at `at`, which `last` gives up where
    /// it may be the last: `release` for a natural's, or what gives up
    /// those its fields or elements hold too.
    pub(super) fn release_object(&self, b: &mut Builder<'_>, at: ValueId, last: FunctionId) {
        match self.counting {
            Some(counting) => counting.give(b, at, last),
            None => {
                b.call(last, &[at]);
            }
        }
    }

    /// `a op c` for two naturals, with the case of two immediates whose
    /// answer is one written here and anything else left to the helper:
    /// a sum below half a word, or a monus.
    ///
    /// The helper answers the same where both are immediates; this is only
    /// the call it saves, which for a count in a loop is most of its work.
    pub(super) fn inline(
        &self,
        b: &mut Builder<'_>,
        op: Inline,
        a: ValueId,
        c: ValueId,
    ) -> ValueId {
        let helper = match op {
            Inline::Add => self.require(Helper::Add),
            Inline::Monus => self.require(Helper::Sub),
        };
        if !self.inline_small {
            return b.call_one(helper, &[a, c]);
        }
        let result = A;
        let objects = either_object(b, a, c);
        let called = |b: &mut Builder<'_>| {
            let out = b.call_one(helper, &[a, c]);
            b.yield_(&[out]);
        };
        b.if_(objects, &[result], called, |b| {
            // Immediates are ordered as the words holding them are, and
            // differ by what those words differ by.
            let x = b.convert(W, a);
            let y = b.convert(W, c);
            match op {
                Inline::Add => {
                    // Each holds twice its number, so their sum holds
                    // twice the sum, unless the sum reaches half a
                    // word, which is exactly where adding goes past the
                    // word's top.
                    let sum = add(b, x, y);
                    let outside = lt(b, sum, x);
                    let out = b.if_(outside, &[A], called, |b| {
                        let encoded = b.convert(A, sum);
                        b.yield_(&[encoded]);
                    })[0];
                    b.yield_(&[out]);
                }
                Inline::Monus => {
                    // Twice the difference, or nought: what holds it.
                    let rest = b.binary(Binary::Monus, x, y);
                    let encoded = b.convert(A, rest);
                    b.yield_(&[encoded]);
                }
            }
        })[0]
    }

    /// `a * c` for two naturals, one of which, `other`, is multiplied by a
    /// number `factor` known before the program runs: where `other` is an
    /// immediate no more than a word's top over `factor`, its word times
    /// `factor` holds the product, and anything else is left to the helper.
    ///
    /// An immediate holds twice its number, so that word times `factor`
    /// holds twice the product; and it fits a word exactly where the word is
    /// no more than the top over `factor`, which is one comparison.
    pub(super) fn scaled(
        &self,
        b: &mut Builder<'_>,
        (a, c): (ValueId, ValueId),
        (other, factor): (ValueId, u64),
    ) -> ValueId {
        let helper = self.require(Helper::Mul);
        if !self.inline_small || factor == 0 {
            return b.call_one(helper, &[a, c]);
        }
        let top = (self.half - 1) * 2 + 1;
        // An object's word is read as a number too, and whatever it says,
        // the helper is asked: one test and one call for both.
        let x = b.convert(W, other);
        let most = b.constant(W, top / factor);
        let over = lt(b, most, x);
        let named = is_object(b, other);
        let named = b.convert(W, named);
        let slow = add(b, named, over);
        b.if_(
            slow,
            &[A],
            |b| {
                let out = b.call_one(helper, &[a, c]);
                b.yield_(&[out]);
            },
            |b| {
                let by = b.constant(W, factor);
                let product = b.binary(Binary::Mul, x, by);
                let encoded = b.convert(A, product);
                b.yield_(&[encoded]);
            },
        )[0]
    }

    /// Whether `a` is equal to or less than `c`, as `relation` asks, for two
    /// naturals: nought or one. Two immediates are ordered as the words
    /// holding them are, so where both are, the question is one comparison
    /// of those words; anything else asks the helper for the order and
    /// compares that with the one wanted.
    ///
    /// Asking the immediates the question itself, rather than working out
    /// their order as a number and asking that, leaves a target nothing to
    /// branch on but the comparison.
    pub(super) fn compare(
        &self,
        b: &mut Builder<'_>,
        relation: Relation,
        a: ValueId,
        c: ValueId,
    ) -> ValueId {
        let helper = self.require(Helper::Compare);
        let ordered = |b: &mut Builder<'_>| {
            let order = b.call_one(helper, &[a, c]);
            let expected_order = b.constant(W, u64::from(relation == Relation::Equal));
            b.compare(Relation::Equal, order, expected_order)
        };
        if !self.inline_small {
            return ordered(b);
        }
        let objects = either_object(b, a, c);
        b.if_(
            objects,
            &[W],
            |b| {
                let result = ordered(b);
                b.yield_(&[result]);
            },
            |b| {
                let x = b.convert(W, a);
                let y = b.convert(W, c);
                let result = b.compare(relation, x, y);
                b.yield_(&[result]);
            },
        )[0]
    }

    /// A natural's quotient or remainder by a word, as `helper` answers it,
    /// with the case of an immediate dividend written here: the number it
    /// holds divided as a word, whose quotient and remainder are never more
    /// than it, and so immediates too. A word nought divides as the helper
    /// divides, a quotient nought and a remainder the dividend.
    ///
    /// A remainder is below its divisor whatever it divides, so where
    /// `remainder` names a class narrower than half a word that every
    /// divisor fits, the helper's answer is unwrapped too and both ways
    /// meet at that class, made an immediate after: what then asks whether
    /// it is an object, to release it or to read its number, is answered
    /// where it is asked.
    pub(super) fn by_word(
        &self,
        b: &mut Builder<'_>,
        (op, helper): (Binary, FunctionId),
        (a, divisor): (ValueId, ValueId),
        remainder: Option<Class>,
    ) -> ValueId {
        if !self.inline_small {
            return b.call_one(helper, &[a, divisor]);
        }
        let small_a = is_small(b, a);
        if let Some(class) = remainder {
            let remainder = b.if_(
                small_a,
                &[class],
                |b| {
                    let n = unwrapped(b, a);
                    let out = b.binary(op, n, divisor);
                    let kept = b.convert(class, out);
                    b.yield_(&[kept]);
                },
                |b| {
                    let out = b.call_one(helper, &[a, divisor]);
                    let n = unwrapped(b, out);
                    let kept = b.convert(class, n);
                    b.yield_(&[kept]);
                },
            )[0];
            let number = b.convert(W, remainder);
            return small_word(b, number);
        }
        b.if_(
            small_a,
            &[A],
            |b| {
                let n = unwrapped(b, a);
                let out = b.binary(op, n, divisor);
                let encoded = small_word(b, out);
                b.yield_(&[encoded]);
            },
            |b| {
                let out = b.call_one(helper, &[a, divisor]);
                b.yield_(&[out]);
            },
        )[0]
    }

    /// The word a natural is, modulo the word's size, as `helper` answers
    /// it, with an immediate's number unwrapped here.
    pub(super) fn narrowed(&self, b: &mut Builder<'_>, helper: FunctionId, a: ValueId) -> ValueId {
        if !self.inline_small {
            return b.call_one(helper, &[a]);
        }
        let small_a = is_small(b, a);
        b.if_(
            small_a,
            &[W],
            |b| {
                let n = unwrapped(b, a);
                b.yield_(&[n]);
            },
            |b| {
                let out = b.call_one(helper, &[a]);
                b.yield_(&[out]);
            },
        )[0]
    }

    pub(super) const fn get(&self, helper: Helper) -> Option<FunctionId> {
        self.helpers[helper.index()]
    }

    pub(super) const fn require(&self, helper: Helper) -> FunctionId {
        self.get(helper)
            .expect("requested natural helper was generated")
    }

    const fn insert(&mut self, helper: Helper, function: FunctionId) {
        self.helpers[helper.index()] = Some(function);
    }
}

const A: Class = Class::Address;
const W: Class = Class::Word;

impl Config {
    pub(super) const fn layout(self) -> super::Layout {
        super::Layout {
            word_bits: self.word_bits,
        }
    }

    fn checked(self) -> Result<(usize, u64), String> {
        if !matches!(self.word_bits, 16 | 32 | 64) {
            return Err("natural runtime needs a 16, 32, or 64 bit word".to_owned());
        }
        let bytes = usize::from(self.word_bits / 8);
        let max = u64::MAX >> (64 - self.word_bits);
        if self.heap_bytes < 4 * bytes
            || !self.heap_bytes.is_multiple_of(bytes)
            || !u64::try_from(self.heap_bytes).is_ok_and(|n| n <= max)
            || u32::try_from(self.heap_bytes).is_err()
        {
            return Err(
                "natural heap must fit a word, be word-aligned, and hold a header and digit"
                    .to_owned(),
            );
        }
        Ok((bytes, max))
    }
}

fn header(bytes: &mut [u8], at: usize, value: u64, word: usize) {
    bytes[at * word..(at + 1) * word].copy_from_slice(&value.to_le_bytes()[..word]);
}

/// Append an immortal natural in the runtime representation.
///
/// # Errors
/// If the configuration or object size does not fit the target.
pub(super) fn constant(
    program: &mut Program,
    config: Config,
    magnitude: &BigUint,
) -> Result<DataId, String> {
    let (word, max) = config.checked()?;
    let mut digits = magnitude.to_bytes_le();
    while digits.last() == Some(&0) {
        digits.pop();
    }
    // Little-endian bytes are little-endian words, the last padded out.
    let count = digits.len().div_ceil(word);
    digits.resize(count * word, 0);
    let size = count
        .checked_add(3)
        .and_then(|n| n.checked_mul(word))
        .ok_or_else(|| "natural constant is too large".to_owned())?;
    if !u64::try_from(size).is_ok_and(|n| n <= max) || u32::try_from(size).is_err() {
        return Err("natural constant does not fit the target address space".to_owned());
    }
    let padding = (word - program.data().len() % word) % word;
    if program
        .data()
        .len()
        .checked_add(padding)
        .and_then(|n| n.checked_add(size))
        .is_none_or(|n| u32::try_from(n).is_err())
    {
        return Err("natural constants exceed the data pool".to_owned());
    }
    program.bind_layout(config.layout())?;
    if padding != 0 {
        program.intern(&vec![0; padding]);
    }
    let mut bytes = vec![0; size];
    header(&mut bytes, 0, size64(size), word);
    header(&mut bytes, 1, max, word);
    header(&mut bytes, 2, size64(count), word);
    bytes[3 * word..3 * word + digits.len()].copy_from_slice(&digits);
    Ok(program.intern(&bytes))
}

fn size64(n: usize) -> u64 {
    u64::try_from(n).expect("a checked pool size fits u64")
}

fn number(b: &mut Builder<'_>, n: u64) -> ValueId {
    b.constant(W, n)
}

fn add(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    b.binary(Binary::Add, a, c)
}

fn sub(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    b.binary(Binary::Sub, a, c)
}

fn eq(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    b.compare(Relation::Equal, a, c)
}

fn lt(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    b.compare(Relation::Less, a, c)
}

fn address(b: &mut Builder<'_>, base: ValueId, offset: ValueId) -> ValueId {
    let base = b.convert(W, base);
    let at = add(b, base, offset);
    b.convert(A, at)
}

fn length(b: &mut Builder<'_>, a: ValueId) -> ValueId {
    b.load(Width::Word, a, Offset::Words(2))
}

fn set_length(b: &mut Builder<'_>, a: ValueId, n: ValueId) {
    b.store(Width::Word, a, Offset::Words(2), n);
}

fn digit_address(b: &mut Builder<'_>, a: ValueId, i: ValueId, word: usize) -> ValueId {
    let bytes = number(b, size64(word));
    let offset = b.binary(Binary::Mul, i, bytes);
    let header = number(b, size64(3 * word));
    let offset = add(b, offset, header);
    address(b, a, offset)
}

fn read_digit(b: &mut Builder<'_>, a: ValueId, i: ValueId, word: usize) -> ValueId {
    let at = digit_address(b, a, i, word);
    b.load(Width::Word, at, Offset::Bytes(0))
}

fn write_digit(b: &mut Builder<'_>, a: ValueId, i: ValueId, v: ValueId, word: usize) {
    let at = digit_address(b, a, i, word);
    b.store(Width::Word, at, Offset::Bytes(0), v);
}

/// The bits of a target's word, from its bytes.
fn word_bits(word: usize) -> u16 {
    u16::try_from(word * 8).expect("a word's bits fit u16")
}

/// A routine of this library, reached only where a natural is too large
/// for a word: so taken rarely.
fn declare(p: &mut Program, name: &str, params: &[Class], result: &[Class]) -> FunctionId {
    let f = p.declare(name, params, result);
    p.mark_cold(f);
    f
}

/// Append only the requested arithmetic families and their dependencies.
///
/// Helper calls have at most four arguments and one result; loops carry at
/// most two values, so the library also fits the narrowest target's ABI.
///
/// # Errors
/// If the heap configuration is invalid. The generated library declares
/// nonreturning `exit(word)`; the target must supply that contract.
#[expect(
    clippy::too_many_lines,
    reason = "the library is generated in the order its routines depend on one another"
)]
pub(super) fn append(
    program: &mut Program,
    config: Config,
    needs: Needs,
) -> Result<Library, String> {
    let (word, max) = config.checked()?;
    let half = half(config.word_bits);
    // What a request for no bytes is answered with. No natural is held as
    // it: nought is an immediate like every other small number.
    let empty = constant(program, config, &BigUint::default())?;
    let classes = (config.growth == HeapGrowth::Dynamic && config.size_classes)
        .then(|| SizeClasses::append(program, word, max));
    let (retain, release, fail) = claims(program, max, classes);
    let mut library = Library {
        retain,
        release,
        keep: unless_small(program, "nat.keep", retain),
        drop: unless_small(program, "nat.drop", release),
        inline_small: config.inline_small,
        counting: (config.reference_counts == ReferenceCounts::Inline)
            .then_some(Counting { immortal: max }),
        half,
        helpers: [None; Helper::ALL.len()],
    };
    let arithmetic = Helper::ALL.into_iter().any(|helper| {
        needs.contains(helper) && !matches!(helper, Helper::Compare | Helper::ToWord)
    });
    let narrow = (arithmetic || needs.contains(Helper::ToWord)).then(|| narrowing(program, word));
    let compare = (needs.contains(Helper::Compare)
        || [Helper::Sub, Helper::Div, Helper::Mod]
            .into_iter()
            .any(|h| needs.contains(h)))
    .then(|| comparison(program, word));
    if let Some(compare) = compare
        && needs.contains(Helper::Compare)
    {
        library.insert(Helper::Compare, comparing(program, compare));
    }
    if let Some(narrow) = narrow
        && needs.contains(Helper::ToWord)
    {
        library.insert(Helper::ToWord, lowering(program, narrow));
    }
    if arithmetic {
        let alloc = allocation(program, config, (word, max), (empty, fail), classes)?;
        if needs.contains(Helper::Allocate) {
            library.insert(Helper::Allocate, alloc);
        }
        // What the allocator would take, in digits: the heap less a header,
        // or, where the heap grows, a quarter of the address space.
        let most = if config.growth == HeapGrowth::Dynamic {
            max / 4
        } else {
            size64(config.heap_bytes - 3 * word)
        } / size64(word);
        let digits = digits_allocation(program, (alloc, fail), (word, most));
        let trim = trimming(program, word);
        let narrow = narrow.expect("arithmetic reads a small result back as a word");
        let finish = finishing(program, (trim, narrow), release, half);
        let boxed = boxing(program, digits, trim, word);
        let required = if config.digit_runs {
            required_runs(needs)
        } else {
            Vec::new()
        };
        let runs = Runs::append(program, &required, word);
        // Only a routine answering a new object writes an immediate into
        // one; a program asking for none keeps its globals as they were,
        // and so does one favouring room over speed, which boxes.
        let fresh = [
            Helper::Add,
            Helper::Sub,
            Helper::Mul,
            Helper::And,
            Helper::Or,
            Helper::Xor,
        ];
        let scratch = (config.inline_small && fresh.into_iter().any(|h| needs.contains(h)))
            .then(|| [(); 2].map(|()| scratch_object(program, word)));
        let storage = Storage {
            word,
            most,
            half,
            alloc: digits,
            finish,
            fail,
            boxed,
            release,
            runs,
            scratch,
        };
        storage.append(program, needs, compare, &mut library);
        storage.append_bitwise(program, needs, &mut library);
        storage.append_shifts(program, needs, &mut library);
    }
    Ok(library)
}

/// Room for an object of one digit in the globals, its header saying how
/// large it is as a free block's does. Nothing counts claims to it or
/// frees it: only its length and digit are written, each time an
/// immediate is written into it.
fn scratch_object(p: &mut Program, word: usize) -> DataId {
    let padding = (word - p.globals().len() % word) % word;
    if padding != 0 {
        p.global(&vec![0; padding]);
    }
    let mut bytes = vec![0; 4 * word];
    header(&mut bytes, 0, size64(4 * word), word);
    p.global(&bytes)
}

/// The digit runs the arithmetic `needs` asks for calls: a sum adds runs,
/// a difference takes one from another, a product multiplies a run by each
/// digit of the other, and a division scales both by a digit, takes each
/// quotient digit's multiple, and adds back one it took too many.
///
/// A product's first row is written by a run of its own only where the
/// target provides one: written here, it would be a second loop much like
/// the one adding the rows after it, so the product clears its first row
/// and adds into it instead.
fn required_runs(needs: Needs) -> Vec<Run> {
    let mut runs = Vec::new();
    for (helper, dependencies) in [
        (Helper::Add, &[Run::Add][..]),
        (Helper::Sub, &[Run::Sub]),
        (Helper::Mul, &[Run::MulAdd]),
        (Helper::Div, &[Run::MulSub, Run::Add]),
        (Helper::Mod, &[Run::MulSub, Run::Add]),
    ] {
        if needs.contains(helper) {
            runs.extend_from_slice(dependencies);
        }
    }
    // Where it is provided, it copies a long division's dividend too.
    let products = [Helper::Mul, Helper::Div, Helper::Mod];
    if products.into_iter().any(|h| needs.contains(h)) {
        runs.push(Run::Mul);
    }
    runs
}

/// Where immediates end: half a word. A number below it is held as twice
/// itself; any other is an object.
pub(super) const fn half(word_bits: u16) -> u64 {
    1 << (word_bits - 1)
}

/// The immediate holding `n`, which must be below `half`.
fn small(b: &mut Builder<'_>, n: u64) -> ValueId {
    let encoded = number(b, 2 * n);
    b.convert(A, encoded)
}

/// The immediate holding a word known to be below `half`.
fn small_word(b: &mut Builder<'_>, n: ValueId) -> ValueId {
    let doubled = b.shift(W, Direction::Up, n, 1);
    b.convert(A, doubled)
}

/// One where `value` is an immediate, nought where it names an object:
/// where its lowest bit is clear, which only a handle's is not.
fn is_small(b: &mut Builder<'_>, value: ValueId) -> ValueId {
    let encoded = b.convert(W, value);
    let bit = b.convert(Class::fixed(1), encoded);
    let zero = number(b, 0);
    eq(b, bit, zero)
}

/// One where `value` names an object, nought where it is an immediate: its
/// lowest bit, which a branch reads as it stands.
fn is_object(b: &mut Builder<'_>, value: ValueId) -> ValueId {
    let encoded = b.convert(W, value);
    b.convert(Class::fixed(1), encoded)
}

/// Nought where both `a` and `c` are immediates, and not where either names
/// an object: what a branch to their fast case asks.
fn either_object(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    let named_a = is_object(b, a);
    let named_c = is_object(b, c);
    let named_a = b.convert(W, named_a);
    add(b, named_a, named_c)
}

/// The object a handle names: its address, which is one less.
fn object(b: &mut Builder<'_>, handle: ValueId) -> ValueId {
    let encoded = b.convert(W, handle);
    let one = number(b, 1);
    let at = sub(b, encoded, one);
    b.convert(A, at)
}

/// Do `then` where a natural names an object, reaching it, if at all,
/// through the handle.
fn where_named(b: &mut Builder<'_>, value: ValueId, then: impl FnOnce(&mut Builder<'_>)) {
    let named = is_object(b, value);
    b.when(named, then);
}

/// The handle naming the object at `address`: one more.
fn handle(b: &mut Builder<'_>, address: ValueId) -> ValueId {
    let encoded = b.convert(W, address);
    let one = number(b, 1);
    let named = add(b, encoded, one);
    b.convert(A, named)
}

/// Below a power of two, an immediate handle has both its tag and every
/// bit above the doubled payload clear. Every boxed handle fails the tag test.
pub(super) fn below_power_of_two(
    b: &mut Builder<'_>,
    value: ValueId,
    limit: u64,
    bits: u16,
) -> ValueId {
    let encoded = b.convert(W, value);
    let payload = (limit - 1) << 1;
    let excluded = number(b, !payload & (u64::MAX >> (64 - bits)));
    let excess = b.binary(Binary::And, encoded, excluded);
    let zero = number(b, 0);
    eq(b, excess, zero)
}

/// The number an immediate holds.
pub(super) fn unwrapped(b: &mut Builder<'_>, value: ValueId) -> ValueId {
    let encoded = b.convert(W, value);
    b.shift(W, Direction::Down, encoded, 1)
}

/// A routine calling `count` with a natural where it is an object, and
/// doing nothing where it is an immediate, which holds no claim.
fn unless_small(program: &mut Program, name: &str, count: FunctionId) -> FunctionId {
    let f = declare(program, name, &[A], &[]);
    program.define(f, |b, args| {
        let value = args[0];
        let named = is_object(b, value);
        b.when(named, |b| {
            let at = object(b, value);
            b.call(count, &[at]);
        });
        b.ret(&[]);
    });
    f
}

fn claims(
    program: &mut Program,
    max: u64,
    classes: Option<SizeClasses>,
) -> (FunctionId, FunctionId, FunctionId) {
    let exit = program.external("exit!", &[W], super::Returns::Never);
    let fail = program.declare_never("nat.fail", &[]);
    program.define(fail, |b, _| {
        let status = number(b, 2);
        b.call(exit, &[status]);
    });
    let retain = declare(program, "nat.retain", &[A], &[A]);
    let release = declare(program, "nat.release", &[A], &[]);
    counting(program, (retain, release, fail), max, classes);
    (retain, release, fail)
}

#[derive(Clone, Copy)]
struct Storage {
    word: usize,
    /// The most digits one object is asked for: past this, a request fails
    /// before its size is worked out.
    most: u64,
    half: u64,
    /// Allocates an object for digits, in the lower half of the address
    /// space where an object has to be.
    alloc: FunctionId,
    finish: FunctionId,
    fail: FunctionId,
    /// An object holding the number an immediate holds, for a routine that
    /// reads digits.
    boxed: FunctionId,
    release: FunctionId,
    /// The loops over runs of digits the routines asked for call.
    runs: Runs,
    /// An immortal object of one digit for each operand of a routine
    /// answering a new object, which an immediate operand is written into
    /// rather than boxed: see [`Storage::through_scratch`].
    scratch: Option<[DataId; 2]>,
}

impl Storage {
    fn append(self, p: &mut Program, needs: Needs, compare: Option<FunctionId>, lib: &mut Library) {
        if needs.contains(Helper::FromWord) {
            lib.insert(Helper::FromWord, promotion(p, self));
        }
        let divides = [Helper::Div, Helper::Mod, Helper::DivWord, Helper::ModWord]
            .into_iter()
            .any(|h| needs.contains(h));
        let divisions = divides.then(|| Divisions::append(p, self));
        for (helper, result) in [
            (Helper::DivWord, DivisionResult::Quotient),
            (Helper::ModWord, DivisionResult::Remainder),
        ] {
            if needs.contains(helper) {
                let divisions = divisions.expect("a division has its short division");
                lib.insert(
                    helper,
                    Self::by_word(p, divisions.short, result, lib.retain),
                );
            }
        }
        if needs.contains(Helper::Mul) {
            let objects = multiplication(p, self);
            lib.insert(Helper::Mul, self.product(p, objects));
        }
        if [Helper::Add, Helper::Sub, Helper::Div, Helper::Mod]
            .into_iter()
            .any(|h| needs.contains(h))
        {
            if needs.contains(Helper::Add) {
                let objects = addition(p, self);
                lib.insert(Helper::Add, self.sum(p, objects));
            }
            if [Helper::Sub, Helper::Div, Helper::Mod]
                .into_iter()
                .any(|h| needs.contains(h))
            {
                let compare = compare.expect("subtraction and division compare digits");
                self.append_subdivision(p, needs, lib, compare, divisions);
            }
        }
    }

    fn append_shifts(self, p: &mut Program, needs: Needs, lib: &mut Library) {
        let shifts = [
            (Helper::ShiftUp, Direction::Up),
            (Helper::ShiftDown, Direction::Down),
        ];
        if !shifts.iter().any(|&(helper, _)| needs.contains(helper)) {
            return;
        }
        let digit = digit_reader(p, self.word);
        for (helper, direction) in shifts {
            if needs.contains(helper) {
                let objects = shifting_digits(p, self, digit, direction);
                lib.insert(helper, self.shift(p, objects, direction));
            }
        }
    }

    fn append_bitwise(self, p: &mut Program, needs: Needs, lib: &mut Library) {
        let bitwise = [
            (Helper::And, Binary::And, "and"),
            (Helper::Or, Binary::Or, "or"),
            (Helper::Xor, Binary::Xor, "xor"),
        ];
        if !bitwise.iter().any(|&(helper, ..)| needs.contains(helper)) {
            return;
        }
        let digit = digit_reader(p, self.word);
        for (helper, op, name) in bitwise {
            if needs.contains(helper) {
                let objects = bitwise_digits(p, self, digit, (op, name));
                lib.insert(helper, self.bitwise(p, objects, (op, name)));
            }
        }
    }

    fn append_subdivision(
        self,
        p: &mut Program,
        needs: Needs,
        lib: &mut Library,
        compare: FunctionId,
        divisions: Option<Divisions>,
    ) {
        if needs.contains(Helper::Sub) {
            let objects = monus(p, self, compare);
            lib.insert(Helper::Sub, self.difference(p, objects));
        }
        if needs.contains(Helper::Div) || needs.contains(Helper::Mod) {
            let divisions = divisions.expect("a division has its short division");
            let divmod = division(p, self, (compare, lib.retain), divisions);
            if needs.contains(Helper::Div) {
                lib.insert(
                    Helper::Div,
                    self.quotient(p, divmod, DivisionResult::Quotient),
                );
            }
            if needs.contains(Helper::Mod) {
                lib.insert(
                    Helper::Mod,
                    self.quotient(p, divmod, DivisionResult::Remainder),
                );
            }
        }
    }
}

/// What dividing `a` by nought answers: nought, or `a` itself, which is
/// owned where it is answered, as the `a` handed in is not.
fn divide_by_zero_result(
    b: &mut Builder<'_>,
    (a, small_a): (ValueId, ValueId),
    result: DivisionResult,
    retain: FunctionId,
) -> ValueId {
    match result {
        DivisionResult::Quotient => small(b, 0),
        DivisionResult::Remainder => {
            b.unless(small_a, |b| {
                let at = object(b, a);
                b.call(retain, &[at]);
            });
            a
        }
    }
}

/// Run `then` with the numbers `a` and `c` hold where both are immediates.
/// It ends its arm itself: answering the routine, or yielding to go on.
fn both_small(
    b: &mut Builder<'_>,
    a: ValueId,
    c: ValueId,
    then: impl FnOnce(&mut Builder<'_>, ValueId, ValueId),
) {
    let objects = either_object(b, a, c);
    b.exit_unless(objects, |b| {
        let x = unwrapped(b, a);
        let y = unwrapped(b, c);
        then(b, x, y);
    });
}

/// The order of two naturals, as the routine reading digits answers it:
/// nought for less, one for equal, two for greater. Immediates are ordered
/// as the words holding them are, and an object is more than any of them.
fn comparing(p: &mut Program, objects: FunctionId) -> FunctionId {
    let f = declare(p, "nat.compare", &[A, A], &[W]);
    p.define(f, |b, args| {
        let (a, c) = (args[0], args[1]);
        let small_a = is_small(b, a);
        let small_c = is_small(b, c);
        b.exit_if(small_a, |b| {
            b.if_(
                small_c,
                &[],
                |b| {
                    let x = b.convert(W, a);
                    let y = b.convert(W, c);
                    let less = lt(b, x, y);
                    let same = eq(b, x, y);
                    // Less is nought, equal one and greater two:
                    // one, less one where less, plus one where not
                    // equal either.
                    let one = number(b, 1);
                    let apart = b.binary(Binary::Sub, one, same);
                    let up = add(b, one, apart);
                    let order = b.binary(Binary::Sub, up, less);
                    let order = b.binary(Binary::Sub, order, less);
                    b.ret(&[order]);
                },
                |b| {
                    let less = number(b, 0);
                    b.ret(&[less]);
                },
            );
        });
        b.exit_if(small_c, |b| {
            let greater = number(b, 2);
            b.ret(&[greater]);
        });
        let named = [a, c].map(|value| object(b, value));
        let order = b.call_one(objects, &named);
        b.ret(&[order]);
    });
    f
}

/// A natural's low word: an immediate's number, or an object's low digits.
fn lowering(p: &mut Program, objects: FunctionId) -> FunctionId {
    let f = declare(p, "nat.to_word", &[A], &[W]);
    p.define(f, |b, args| {
        let a = args[0];
        let small_a = is_small(b, a);
        b.exit_if(small_a, |b| {
            let n = unwrapped(b, a);
            b.ret(&[n]);
        });
        let a = object(b, a);
        let out = b.call_one(objects, &[a]);
        b.ret(&[out]);
    });
    f
}

/// A number a word holds, as a natural: an immediate where it is small,
/// and an object where it is not.
fn promotion(p: &mut Program, storage: Storage) -> FunctionId {
    let Storage { half, boxed, .. } = storage;
    let f = declare(p, "nat.from_word", &[W], &[A]);
    p.define(f, |b, args| {
        let value = args[0];
        let top = number(b, half);
        let fits = lt(b, value, top);
        b.exit_if(fits, |b| {
            let encoded = small_word(b, value);
            b.ret(&[encoded]);
        });
        let out = b.call_one(boxed, &[value]);
        let out = handle(b, out);
        b.ret(&[out]);
    });
    f
}

fn narrowing(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.to_word_digits", &[A], &[W]);
    p.define(f, |b, args| {
        let a = args[0];
        let len = length(b, a);
        let zero = number(b, 0);
        let empty = eq(b, len, zero);
        let out = b.if_(
            empty,
            &[W],
            |b| b.yield_(&[zero]),
            |b| {
                let low = read_digit(b, a, zero, word);
                b.yield_(&[low]);
            },
        )[0];
        b.ret(&[out]);
    });
    f
}
