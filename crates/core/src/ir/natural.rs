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
        let runs = Runs::append(
            program,
            &required_runs(needs, config.digit_runs),
            config.digit_runs,
            word,
        );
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
fn required_runs(needs: Needs, provided: bool) -> Vec<Run> {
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
    if provided && products.into_iter().any(|h| needs.contains(h)) {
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

/// The entries arithmetic calls: each answers what it can from immediates
/// alone, and hands anything else to the routine reading digits, with each
/// immediate in an object of its own for as long as that takes.
impl Storage {
    fn sum(self, p: &mut Program, objects: FunctionId) -> FunctionId {
        let half = self.half;
        let f = declare(p, "nat.add", &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            both_small(b, a, c, |b, x, y| {
                // Each is below half a word, so their sum is below a word.
                let sum = add(b, x, y);
                let top = number(b, half);
                let fits = lt(b, sum, top);
                b.exit_if(fits, |b| {
                    let encoded = small_word(b, sum);
                    b.ret(&[encoded]);
                });
                b.yield_(&[]);
            });
            let out = self.through_scratch(b, objects, a, c);
            b.ret(&[out]);
        });
        f
    }

    /// A bitwise operation: of two immediates, the immediate of their
    /// numbers', which is below half a word as both are.
    fn bitwise(
        self,
        p: &mut Program,
        objects: FunctionId,
        (op, name): (Binary, &str),
    ) -> FunctionId {
        let f = declare(p, &format!("nat.{name}"), &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            both_small(b, a, c, |b, x, y| {
                let result = b.binary(op, x, y);
                let encoded = small_word(b, result);
                b.ret(&[encoded]);
            });
            let out = self.through_scratch(b, objects, a, c);
            b.ret(&[out]);
        });
        f
    }

    /// A natural moved up or down by a natural number of places. An
    /// immediate moved down, or moved up while it stays below half a word,
    /// is a shift of the word holding it; anything else is a pass over its
    /// digits, a whole digit of the distance at a time and the rest a part
    /// of each digit carried into the next. A distance no immediate holds
    /// moves every bit of any number out, down, and up asks for more
    /// digits than any request may.
    fn shift(self, p: &mut Program, objects: FunctionId, direction: Direction) -> FunctionId {
        let name = match direction {
            Direction::Up => "nat.shift_up",
            Direction::Down => "nat.shift_down",
        };
        let f = declare(p, name, &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, k) = (args[0], args[1]);
            let far = is_object(b, k);
            b.exit_if(far, |b| self.shift_far(b, direction, a));
            let k = unwrapped(b, k);
            let named = is_object(b, a);
            b.exit_unless(named, |b| {
                let x = unwrapped(b, a);
                self.shift_immediate(b, direction, x, k);
            });
            let out = self.shift_digits(b, objects, (a, named), k);
            b.ret(&[out]);
        });
        f
    }

    /// A natural moved by a distance no immediate holds: down, nought; up,
    /// nought if it is, and otherwise more digits than any request may ask
    /// for, which fails.
    fn shift_far(self, b: &mut Builder<'_>, direction: Direction, a: ValueId) {
        let zero = small(b, 0);
        if direction == Direction::Up {
            let none = eq(b, a, zero);
            b.exit_if(none, |b| b.ret(&[zero]));
            let most = number(b, u64::MAX >> (64 - word_bits(self.word)));
            let all = b.call_one(self.alloc, &[most]);
            b.ret(&[all]);
        } else {
            b.ret(&[zero]);
        }
    }

    /// `a` moved `k` places through its digits, a whole digit of `k` at a
    /// time and the rest in each digit, boxed for the routine where it is
    /// an immediate, as `named` says it is not.
    fn shift_digits(
        self,
        b: &mut Builder<'_>,
        objects: FunctionId,
        (a, named): (ValueId, ValueId),
        k: ValueId,
    ) -> ValueId {
        let bits = word_bits(self.word);
        let size = number(b, u64::from(bits));
        let whole = b.binary(Binary::Div, k, size);
        let part = b.binary(Binary::Mod, k, size);
        let part = b.convert(distance_class(bits), part);
        let encoded = b.if_(
            named,
            &[A],
            |b| {
                let at = object(b, a);
                b.yield_(&[at]);
            },
            |b| {
                let n = unwrapped(b, a);
                let at = b.call_one(self.boxed, &[n]);
                b.yield_(&[at]);
            },
        )[0];
        let out = b.call_one(objects, &[encoded, whole, part]);
        b.unless(named, |b| {
            b.call(self.release, &[encoded]);
        });
        out
    }

    /// An immediate's number `x` moved `k` places, answered where the
    /// answer is an immediate too, and left to the digits otherwise: down,
    /// always; up, while it stays below half a word, which is while `x` is
    /// no more than the most below it moved back down as far.
    fn shift_immediate(self, b: &mut Builder<'_>, direction: Direction, x: ValueId, k: ValueId) {
        let bits = word_bits(self.word);
        let narrow = distance_class(bits);
        let width = number(b, u64::from(bits));
        let near = lt(b, k, width);
        if direction == Direction::Down {
            let moved = shifted_down_within(b, x, k, (near, narrow));
            let encoded = small_word(b, moved);
            b.ret(&[encoded]);
            return;
        }
        let zero = number(b, 0);
        let none = eq(b, x, zero);
        b.exit_if(none, |b| {
            let encoded_zero = small(b, 0);
            b.ret(&[encoded_zero]);
        });
        b.exit_if(near, |b| {
            let by = b.convert(narrow, k);
            let top = number(b, self.half - 1);
            let room = b.binary(Binary::ShiftDown, top, by);
            let over = lt(b, room, x);
            b.exit_unless(over, |b| {
                let moved = b.binary(Binary::ShiftUp, x, by);
                let encoded = small_word(b, moved);
                b.ret(&[encoded]);
            });
            b.yield_(&[]);
        });
        b.yield_(&[]);
    }

    fn difference(self, p: &mut Program, objects: FunctionId) -> FunctionId {
        let f = declare(p, "nat.sub", &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            let small_a = is_small(b, a);
            b.exit_if(small_a, |b| {
                both_small(b, a, c, |b, x, y| {
                    let rest = b.binary(Binary::Monus, x, y);
                    let encoded = small_word(b, rest);
                    b.ret(&[encoded]);
                });
                // An object is more than any immediate.
                let z = small(b, 0);
                b.ret(&[z]);
            });
            let out = self.through_scratch(b, objects, a, c);
            b.ret(&[out]);
        });
        f
    }

    fn product(self, p: &mut Program, objects: FunctionId) -> FunctionId {
        let half = self.half;
        // Two numbers each below this multiply to one below half a word.
        let root = 1u64 << (half.trailing_zeros() / 2);
        let f = declare(p, "nat.mul", &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            both_small(b, a, c, |b, x, y| {
                let bound = number(b, root);
                let low_x = lt(b, x, bound);
                let both = b.both(low_x, |b| lt(b, y, bound));
                b.exit_if(both, |b| {
                    let product = b.binary(Binary::Mul, x, y);
                    let encoded = small_word(b, product);
                    b.ret(&[encoded]);
                });
                b.yield_(&[]);
            });
            // A product's rows are the first number's digits, each a call,
            // and a program writes a large number times a small one more
            // often than the other way round: the second's digits are the
            // rows, so that is a call or two of many steps.
            let out = self.through_scratch(b, objects, c, a);
            b.ret(&[out]);
        });
        f
    }

    fn quotient(self, p: &mut Program, divmod: FunctionId, result: DivisionResult) -> FunctionId {
        let (name, mode) = match result {
            DivisionResult::Quotient => ("nat.div", 0),
            DivisionResult::Remainder => ("nat.mod", 1),
        };
        let f = declare(p, name, &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            // Where the divisor is more than the dividend, the quotient is
            // nought and the remainder the dividend: an immediate divided by
            // an object, or anything by nought.
            let whole = |b: &mut Builder<'_>| {
                let out = match result {
                    DivisionResult::Quotient => small(b, 0),
                    DivisionResult::Remainder => a,
                };
                b.ret(&[out]);
            };
            let small_a = is_small(b, a);
            b.exit_if(small_a, |b| {
                both_small(b, a, c, |b, x, y| {
                    let nil = number(b, 0);
                    let divisor_is_zero = eq(b, y, nil);
                    b.exit_if(divisor_is_zero, |b| whole(b));
                    let op = match result {
                        DivisionResult::Quotient => Binary::Div,
                        DivisionResult::Remainder => Binary::Mod,
                    };
                    let out = b.binary(op, x, y);
                    let encoded = small_word(b, out);
                    b.ret(&[encoded]);
                });
                whole(b);
            });
            let mode = number(b, mode);
            let out = self.through_digits(b, divmod, a, c, &[mode]);
            b.ret(&[out]);
        });
        f
    }

    /// A quotient or remainder by `d`, a word: by nought as every division
    /// by nought answers, an immediate by the word's own division, and an
    /// object by short division. No long division is reached, so a program
    /// dividing only by words carries none.
    fn by_word(
        p: &mut Program,
        short: FunctionId,
        result: DivisionResult,
        retain: FunctionId,
    ) -> FunctionId {
        let (name, mode, op) = match result {
            DivisionResult::Quotient => ("nat.div_word", 0, Binary::Div),
            DivisionResult::Remainder => ("nat.mod_word", 1, Binary::Mod),
        };
        let f = declare(p, name, &[A, W], &[A]);
        p.define(f, |b, args| {
            let (a, d) = (args[0], args[1]);
            let zero = number(b, 0);
            let divisor_is_zero = eq(b, d, zero);
            let small_a = is_small(b, a);
            b.exit_if(divisor_is_zero, |b| {
                let out = divide_by_zero_result(b, (a, small_a), result, retain);
                b.ret(&[out]);
            });
            b.exit_if(small_a, |b| {
                let x = unwrapped(b, a);
                let out = b.binary(op, x, d);
                let encoded = small_word(b, out);
                b.ret(&[encoded]);
            });
            let mode = number(b, mode);
            let at = object(b, a);
            let out = b.call_one(short, &[at, d, mode]);
            b.ret(&[out]);
        });
        f
    }

    /// Call a routine answering a new object with `a` and `c` as objects,
    /// writing whichever is an immediate into its scratch object, which no
    /// routine answers or keeps: nothing is allocated for it, and nothing
    /// given up after.
    fn through_scratch(
        self,
        b: &mut Builder<'_>,
        objects: FunctionId,
        a: ValueId,
        c: ValueId,
    ) -> ValueId {
        let word = self.word;
        let Some(scratch) = self.scratch else {
            return self.through_digits(b, objects, a, c, &[]);
        };
        let encoded = [(a, scratch[0]), (c, scratch[1])].map(|(value, scratch)| {
            let named = is_object(b, value);
            b.if_(
                named,
                &[A],
                |b| {
                    let at = object(b, value);
                    b.yield_(&[at]);
                },
                |b| {
                    let n = unwrapped(b, value);
                    let at = b.address_of(scratch);
                    let zero = number(b, 0);
                    write_digit(b, at, zero, n, word);
                    // Nought has no digits.
                    let len = lt(b, zero, n);
                    set_length(b, at, len);
                    b.yield_(&[at]);
                },
            )[0]
        });
        b.call_one(objects, &encoded)
    }

    /// Call a routine reading digits with `a` and `c` as objects, then
    /// `rest`, boxing whichever is an immediate and releasing that box
    /// afterwards.
    fn through_digits(
        self,
        b: &mut Builder<'_>,
        objects: FunctionId,
        a: ValueId,
        c: ValueId,
        rest: &[ValueId],
    ) -> ValueId {
        let (boxed, release) = (self.boxed, self.release);
        let encoded = [a, c].map(|value| {
            let named = is_object(b, value);
            let object = b.if_(
                named,
                &[A],
                |b| {
                    let at = object(b, value);
                    b.yield_(&[at]);
                },
                |b| {
                    let n = unwrapped(b, value);
                    let object = b.call_one(boxed, &[n]);
                    b.yield_(&[object]);
                },
            )[0];
            (named, object)
        });
        let mut args = vec![encoded[0].1, encoded[1].1];
        args.extend_from_slice(rest);
        let out = b.call_one(objects, &args);
        for (named, object) in encoded {
            b.unless(named, |b| {
                b.call(release, &[object]);
            });
        }
        out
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

fn counting(
    p: &mut Program,
    (retain, release, fail): (FunctionId, FunctionId, FunctionId),
    max: u64,
    classes: Option<SizeClasses>,
) {
    p.define(retain, |b, args| {
        let a = args[0];
        let refs = live_count(b, a, fail);
        let immortal = number(b, max);
        let static_ = eq(b, refs, immortal);
        b.unless(static_, |b| {
            let limit = number(b, max - 1);
            let full = eq(b, refs, limit);
            b.fail_if(full, fail);
            let one = number(b, 1);
            let next = add(b, refs, one);
            b.store(Width::Word, a, Offset::Words(1), next);
        });
        b.ret(&[a]);
    });
    p.define(release, |b, args| {
        let a = args[0];
        let refs = live_count(b, a, fail);
        let immortal = number(b, max);
        let static_ = eq(b, refs, immortal);
        b.unless(static_, |b| {
            let one = number(b, 1);
            let next = sub(b, refs, one);
            if let Some(classes) = classes {
                let nil = number(b, 0);
                let last = eq(b, next, nil);
                b.when(last, |b| classes.put(b, a));
            }
            b.store(Width::Word, a, Offset::Words(1), next);
        });
        b.ret(&[]);
    });
}

fn live_count(b: &mut Builder<'_>, object: ValueId, fail: FunctionId) -> ValueId {
    let refs = b.load(Width::Word, object, Offset::Words(1));
    let zero = number(b, 0);
    let freed = eq(b, refs, zero);
    b.fail_if(freed, fail);
    refs
}

// The request checks and first-fit scan stay together; nested work is
// generated separately to bound the narrow target's frame pressure.
#[expect(clippy::too_many_lines)]
fn allocator(
    p: &mut Program,
    config: Config,
    word: usize,
    zero: DataId,
    fail: FunctionId,
) -> Result<FunctionId, String> {
    let padding = (word - p.globals().len() % word) % word;
    if p.globals()
        .len()
        .checked_add(padding)
        .and_then(|n| n.checked_add(config.heap_bytes))
        .is_none_or(|n| u32::try_from(n).is_err())
    {
        return Err("natural heap exceeds the globals pool".to_owned());
    }
    if padding != 0 {
        p.global(&vec![0; padding]);
    }
    let mut bytes = vec![0; config.heap_bytes];
    header(&mut bytes, 0, size64(config.heap_bytes), word);
    let heap = p.global(&bytes);
    let coalesce = coalescing(p);
    let claim = claiming(p, word);
    let allocate = declare(p, "nat.allocate", &[W], &[A]);
    p.define(allocate, |b, args| {
        let cap = args[0];
        let nil = number(b, 0);
        let empty = eq(b, cap, nil);
        b.exit_if(empty, |b| {
            let z = b.address_of(zero);
            b.ret(&[z]);
        });
        let limit = number(b, size64(config.heap_bytes - 3 * word));
        let huge = lt(b, limit, cap);
        b.fail_if(huge, fail);
        // The aligned pool fits a word, so even the rounding addition fits.
        let overhead = number(b, size64(4 * word - 1));
        let size = add(b, cap, overhead);
        let unit = number(b, size64(word));
        let units = b.binary(Binary::Div, size, unit);
        let requested = b.binary(Binary::Mul, units, unit);
        let base = b.address_of(heap);
        let pool = number(b, size64(config.heap_bytes));
        let result = b.loop_(&[nil], &[A], |b, state| {
            let offset = state[0];
            let end = eq(b, offset, pool);
            b.fail_if(end, fail);
            let at = address(b, base, offset);
            let size = b.load(Width::Word, at, Offset::Words(0));
            let refs = b.load(Width::Word, at, Offset::Words(1));
            let free = eq(b, refs, nil);
            b.if_(
                free,
                &[],
                |b| {
                    let merged = b.call_one(coalesce, &[base, offset, pool]);
                    b.store(Width::Word, at, Offset::Words(0), merged);
                    let small = lt(b, merged, requested);
                    b.if_(
                        small,
                        &[],
                        |b| {
                            let next = add(b, offset, merged);
                            b.continue_(&[next]);
                        },
                        |b| {
                            b.call(claim, &[at, requested, cap]);
                            b.break_(&[at]);
                        },
                    );
                },
                |b| {
                    let next = add(b, offset, size);
                    b.continue_(&[next]);
                },
            );
        })[0];
        b.ret(&[result]);
    });
    Ok(allocate)
}

/// The allocator the heap's configuration asks for.
fn allocation(
    program: &mut Program,
    config: Config,
    (word, max): (usize, u64),
    (zero, fail): (DataId, FunctionId),
    classes: Option<SizeClasses>,
) -> Result<FunctionId, String> {
    if config.growth == HeapGrowth::Dynamic {
        Ok(growing(program, config, (word, max), (zero, fail), classes))
    } else {
        allocator(program, config, word, zero, fail)
    }
}

/// Words at the start of every arena: the next arena, and where its blocks
/// end. A next of nought is the first arena, the one in the globals.
const ARENA_WORDS: usize = 2;

/// What a 16-bit heap grows by when it is full, as a part of what it has:
/// a quarter, so it holds at most about a quarter more than the program
/// has needed at once, and asks the target a number of times logarithmic in
/// that.
const NARROW_GROWTH: u64 = 4;

/// The allocator of a heap that grows: a ring of arenas, searched first-fit
/// from where the last allocation ended. The first is in the globals and
/// holds no blocks, so the image holds none of the heap: every other comes
/// from the target's `grow`, the first of them `heap_bytes` large, which the
/// first allocation asks for. Where no arena has room, a new one at least as
/// large as the heap so far is asked for, so the heap doubles and a program
/// asks the target a number of times logarithmic in what it holds; on a
/// 16-bit target, at least a quarter as large, so the heap grows by a
/// quarter. Where the target has not that much, it is asked for no more
/// than is wanted.
///
/// Where the search starts is kept in the globals with the number of
/// arenas and the heap's size. Every allocation moves it, so a search that
/// coalesced blocks around it never starts inside one.
#[expect(
    clippy::too_many_lines,
    reason = "the search and the growth share the state they keep"
)]
fn growing(
    p: &mut Program,
    config: Config,
    (word, max): (usize, u64),
    (zero, fail): (DataId, FunctionId),
    classes: Option<SizeClasses>,
) -> FunctionId {
    let padding = (word - p.globals().len() % word) % word;
    if padding != 0 {
        p.global(&vec![0; padding]);
    }
    let start = ARENA_WORDS * word;
    // The first arena: its header, and no blocks, since its blocks end
    // where they begin.
    let mut bytes = vec![0; start];
    header(&mut bytes, 1, size64(start), word);
    let heap = p.global(&bytes);
    // Where the search starts, as an arena (nought for the first) and an
    // offset in it; how many arenas there are; how large the heap is
    // counted as, which is what the first arena asked for is; and how many
    // arenas a search has begun, kept here rather than going round with it
    // so that a search carries two values, as the narrowest target does.
    let mut state = vec![0; 5 * word];
    header(&mut state, 1, size64(start), word);
    header(&mut state, 2, 1, word);
    header(&mut state, 3, size64(config.heap_bytes), word);
    let kept_at = p.global(&state);
    let grow = p.external("grow", &[W], super::Returns::Values(&[A]));
    let coalesce = coalescing(p);
    let claim = claiming(p, word);
    let allocate = declare(p, "nat.allocate", &[W], &[A]);
    p.define(allocate, |b, args| {
        let cap = args[0];
        let nil = number(b, 0);
        let empty = eq(b, cap, nil);
        b.exit_if(empty, |b| {
            let z = b.address_of(zero);
            b.ret(&[z]);
        });
        // Far below what could wrap: no request that large is met.
        let limit = number(b, max / 4);
        let huge = lt(b, limit, cap);
        b.fail_if(huge, fail);
        let overhead = number(b, size64(4 * word - 1));
        let size = add(b, cap, overhead);
        let unit = number(b, size64(word));
        let units = b.binary(Binary::Div, size, unit);
        let requested = b.binary(Binary::Mul, units, unit);
        if let Some(classes) = classes {
            classes.take(b, (requested, cap), claim);
        }
        let first = b.address_of(heap);
        let kept = b.address_of(kept_at);
        // An arena named by a word, where nought is the first.
        let arena_at = |b: &mut Builder<'_>, named: ValueId| {
            let nil = number(b, 0);
            let is_first = eq(b, named, nil);
            b.if_(
                is_first,
                &[A],
                |b| {
                    let first = b.address_of(heap);
                    b.yield_(&[first]);
                },
                |b| {
                    let at = b.convert(A, named);
                    b.yield_(&[at]);
                },
            )[0]
        };
        let rover = b.load(Width::Word, kept, Offset::Words(0));
        let arena = arena_at(b, rover);
        let offset = b.load(Width::Word, kept, Offset::Words(1));
        let arenas = b.load(Width::Word, kept, Offset::Words(2));
        b.store(Width::Word, kept, Offset::Words(4), nil);
        let found = b.loop_(&[arena, offset], &[A, W], |b, state| {
            let (arena, offset) = (state[0], state[1]);
            let end = b.load(Width::Word, arena, Offset::Words(1));
            let at_end = eq(b, offset, end);
            b.exit_if(at_end, |b| {
                // On to the next arena, having begun as many as there
                // are after the one the search began part way through.
                let kept = b.address_of(kept_at);
                let starts = b.load(Width::Word, kept, Offset::Words(4));
                let one = number(b, 1);
                let more = add(b, starts, one);
                b.store(Width::Word, kept, Offset::Words(4), more);
                let done = lt(b, arenas, more);
                b.exit_if(done, |b| {
                    let nil = number(b, 0);
                    let first = b.address_of(heap);
                    b.break_(&[first, nil]);
                });
                let next = b.load(Width::Word, arena, Offset::Words(0));
                let next = arena_at(b, next);
                let start = number(b, size64(start));
                b.continue_(&[next, start]);
            });
            let at = address(b, arena, offset);
            let size = b.load(Width::Word, at, Offset::Words(0));
            let refs = b.load(Width::Word, at, Offset::Words(1));
            let nil = number(b, 0);
            let free = eq(b, refs, nil);
            b.if_(
                free,
                &[],
                |b| {
                    let merged = b.call_one(coalesce, &[arena, offset, end]);
                    b.store(Width::Word, at, Offset::Words(0), merged);
                    let small = lt(b, merged, requested);
                    b.if_(
                        small,
                        &[],
                        |b| {
                            let next = add(b, offset, merged);
                            b.continue_(&[arena, next]);
                        },
                        |b| {
                            b.call(claim, &[at, requested, cap]);
                            let taken = b.load(Width::Word, at, Offset::Words(0));
                            let after = add(b, offset, taken);
                            let named = b.convert(W, arena);
                            let kept = b.address_of(kept_at);
                            b.store(Width::Word, kept, Offset::Words(0), named);
                            b.store(Width::Word, kept, Offset::Words(1), after);
                            let one = number(b, 1);
                            b.break_(&[at, one]);
                        },
                    );
                },
                |b| {
                    let next = add(b, offset, size);
                    b.continue_(&[arena, next]);
                },
            );
        });
        let (block, met) = (found[0], found[1]);
        let one = number(b, 1);
        let met = eq(b, met, one);
        b.exit_if(met, |b| b.ret(&[block]));
        // Nothing had room. Blocks kept on the size lists go back to the
        // search first, which looks again, joining them with what lies
        // around them; the lists are then empty, so it looks again once.
        if let Some(classes) = classes {
            let given = b.call_one(classes.flush, &[]);
            b.exit_if(given, |b| {
                // The search went round every arena, joining free blocks
                // as it went, and may have joined the one it began at into
                // the block before it: where it began is then inside a
                // block, at a header no longer true. It looks again from
                // the first block of the first arena.
                let kept = b.address_of(kept_at);
                let nil = number(b, 0);
                let start = number(b, size64(start));
                b.store(Width::Word, kept, Offset::Words(0), nil);
                b.store(Width::Word, kept, Offset::Words(1), start);
                let again = b.call_one(allocate, &[cap]);
                b.ret(&[again]);
            });
        }
        // Nothing had room: a new arena, at least as large as the heap.
        let total = b.load(Width::Word, kept, Offset::Words(3));
        let header_bytes = number(b, size64(start));
        let least = add(b, requested, header_bytes);
        // A 16-bit heap grows by a quarter of itself rather than doubling:
        // it searches on from its last allocation, so it writes through
        // all it has before coming back to what was freed, and on a
        // 64 KiB machine that is what it holds.
        let step = if word == 2 {
            // In whole words, as every block is.
            let by = number(b, NARROW_GROWTH * size64(word));
            let words = b.binary(Binary::Div, total, by);
            let unit = number(b, size64(word));
            b.binary(Binary::Mul, words, unit)
        } else {
            total
        };
        let smaller = lt(b, least, step);
        let chunk = b.if_(smaller, &[W], |b| b.yield_(&[step]), |b| b.yield_(&[least]))[0];
        // A target that has no more answers an address the chunk would run
        // past the end of the address space from. Refused as much as the
        // heap so far, it is asked for as much as is wanted.
        let growth_failed = |b: &mut Builder<'_>, page: ValueId, chunk: ValueId| {
            let top = number(b, max);
            let room = sub(b, top, chunk);
            let from = b.convert(W, page);
            lt(b, room, from)
        };
        let page = b.call_one(grow, &[chunk]);
        let initial_growth_failed = growth_failed(b, page, chunk);
        let got = b.if_(
            initial_growth_failed,
            &[A, W],
            |b| {
                let page = b.call_one(grow, &[least]);
                b.yield_(&[page, least]);
            },
            |b| b.yield_(&[page, chunk]),
        );
        let (page, chunk) = (got[0], got[1]);
        let growth_failed = growth_failed(b, page, chunk);
        b.fail_if(growth_failed, fail);
        let from = b.convert(W, page);
        let after_first = b.load(Width::Word, first, Offset::Words(0));
        let grown = add(b, total, chunk);
        b.store(Width::Word, kept, Offset::Words(3), grown);
        // Where the target hands out memory in one run, what it grants
        // begins where the latest arena ends, and that arena is made longer
        // rather than a new one begun: blocks either side of where they
        // met are then one run, which a later search joins.
        let latest = b.convert(A, after_first);
        let any = lt(b, nil, after_first);
        let extends = b.if_(
            any,
            &[W],
            |b| {
                let end = b.load(Width::Word, latest, Offset::Words(1));
                let ends_at = add(b, after_first, end);
                let joins = eq(b, ends_at, from);
                b.yield_(&[joins]);
            },
            |b| b.yield_(&[nil]),
        )[0];
        b.exit_if(extends, |b| {
            let end = b.load(Width::Word, latest, Offset::Words(1));
            let longer = add(b, end, chunk);
            b.store(Width::Word, latest, Offset::Words(1), longer);
            let nil = number(b, 0);
            b.store(Width::Word, page, Offset::Words(0), chunk);
            b.store(Width::Word, page, Offset::Words(1), nil);
            b.call(claim, &[page, requested, cap]);
            let taken = b.load(Width::Word, page, Offset::Words(0));
            let after = add(b, end, taken);
            let kept = b.address_of(kept_at);
            b.store(Width::Word, kept, Offset::Words(0), after_first);
            b.store(Width::Word, kept, Offset::Words(1), after);
            b.ret(&[page]);
        });
        b.store(Width::Word, page, Offset::Words(0), after_first);
        b.store(Width::Word, first, Offset::Words(0), from);
        b.store(Width::Word, page, Offset::Words(1), chunk);
        let at = address(b, page, header_bytes);
        let blocks = sub(b, chunk, header_bytes);
        let nil = number(b, 0);
        b.store(Width::Word, at, Offset::Words(0), blocks);
        b.store(Width::Word, at, Offset::Words(1), nil);
        let one = number(b, 1);
        let arenas = add(b, arenas, one);
        b.store(Width::Word, kept, Offset::Words(2), arenas);
        b.call(claim, &[at, requested, cap]);
        let taken = b.load(Width::Word, at, Offset::Words(0));
        let after = add(b, header_bytes, taken);
        b.store(Width::Word, kept, Offset::Words(0), from);
        b.store(Width::Word, kept, Offset::Words(1), after);
        b.ret(&[at]);
    });
    allocate
}

/// The size of the smallest block, in words: a header of three and a word
/// of digits or fields.
const SMALLEST_BLOCK: u64 = 4;

/// How many sizes of block, a word apart from the smallest, keep a list of
/// their free blocks.
const SIZE_CLASSES: u64 = 32;

/// Lists of free blocks, one for each small size, kept in the globals as
/// the first block of each. A block on a list says where the next is in
/// its third word, which a live block holds its length in, and holds a
/// count of one short of an immortal's, so the heap's search, which takes
/// only blocks counting nought, passes over it.
#[derive(Clone, Copy)]
struct SizeClasses {
    heads: DataId,
    word: usize,
    /// The count a block on a list holds.
    listed: u64,
    /// Gives every listed block back to the search, and answers whether
    /// there were any.
    flush: FunctionId,
}

impl SizeClasses {
    fn append(p: &mut Program, word: usize, max: u64) -> Self {
        let padding = (word - p.globals().len() % word) % word;
        if padding != 0 {
            p.global(&vec![0; padding]);
        }
        let classes = usize::try_from(SIZE_CLASSES).expect("a few classes");
        let heads = p.global(&vec![0; classes * word]);
        let flush = Self::flushing(p, heads, word);
        Self {
            heads,
            word,
            listed: max - 1,
            flush,
        }
    }

    /// The routine giving every listed block back to the search.
    fn flushing(p: &mut Program, heads: DataId, word: usize) -> FunctionId {
        let flush = declare(p, "nat.flush", &[], &[W]);
        p.define(flush, |b, _| {
            let nil = number(b, 0);
            let given = b.loop_(&[nil, nil], &[W], |b, state| {
                let (class, any) = (state[0], state[1]);
                let all = number(b, SIZE_CLASSES);
                let done = eq(b, class, all);
                b.exit_if(done, |b| b.break_(&[any]));
                let slot = Self::slot(b, heads, class, word);
                let first = b.load(Width::Word, slot, Offset::Words(0));
                let nil = number(b, 0);
                b.store(Width::Word, slot, Offset::Words(0), nil);
                let any = b.loop_(&[first, any], &[W], |b, state| {
                    let (listed, any) = (state[0], state[1]);
                    let nil = number(b, 0);
                    let end = eq(b, listed, nil);
                    b.exit_if(end, |b| b.break_(&[any]));
                    let block = b.convert(A, listed);
                    let next = b.load(Width::Word, block, Offset::Words(2));
                    b.store(Width::Word, block, Offset::Words(1), nil);
                    let one = number(b, 1);
                    b.continue_(&[next, one]);
                })[0];
                let one = number(b, 1);
                let class = add(b, class, one);
                b.continue_(&[class, any]);
            })[0];
            b.ret(&[given]);
        });
        flush
    }

    /// The word holding the first block of `class`'s list.
    fn slot(b: &mut Builder<'_>, heads: DataId, class: ValueId, word: usize) -> ValueId {
        let base = b.address_of(heads);
        let bytes = number(b, size64(word));
        let offset = b.binary(Binary::Mul, class, bytes);
        address(b, base, offset)
    }

    /// The list a block of `size` bytes is kept on, and whether it is kept
    /// on one: a size below the smallest wraps past the last class.
    fn class(self, b: &mut Builder<'_>, size: ValueId) -> (ValueId, ValueId) {
        let unit = number(b, size64(self.word));
        let words = b.binary(Binary::Div, size, unit);
        let smallest = number(b, SMALLEST_BLOCK);
        let class = sub(b, words, smallest);
        let classes = number(b, SIZE_CLASSES);
        let kept = lt(b, class, classes);
        (class, kept)
    }

    /// Put the block at `block`, whose last claim is going, on its size's
    /// list, and return, where it has one.
    fn put(self, b: &mut Builder<'_>, block: ValueId) {
        let size = b.load(Width::Word, block, Offset::Words(0));
        let (class, kept) = self.class(b, size);
        b.exit_if(kept, |b| {
            let slot = Self::slot(b, self.heads, class, self.word);
            let first = b.load(Width::Word, slot, Offset::Words(0));
            b.store(Width::Word, block, Offset::Words(2), first);
            let named = b.convert(W, block);
            b.store(Width::Word, slot, Offset::Words(0), named);
            let listed = number(b, self.listed);
            b.store(Width::Word, block, Offset::Words(1), listed);
            b.ret(&[]);
        });
    }

    /// Answer a block of `requested` bytes from its size's list, claimed for
    /// `cap` bytes, where the list has one.
    fn take(self, b: &mut Builder<'_>, (requested, cap): (ValueId, ValueId), claim: FunctionId) {
        let (class, kept) = self.class(b, requested);
        b.when(kept, |b| {
            let slot = Self::slot(b, self.heads, class, self.word);
            let first = b.load(Width::Word, slot, Offset::Words(0));
            let nil = number(b, 0);
            let any = lt(b, nil, first);
            b.exit_if(any, |b| {
                let block = b.convert(A, first);
                let next = b.load(Width::Word, block, Offset::Words(2));
                b.store(Width::Word, slot, Offset::Words(0), next);
                b.call(claim, &[block, requested, cap]);
                b.ret(&[block]);
            });
        });
    }
}

fn coalescing(p: &mut Program) -> FunctionId {
    let f = declare(p, "nat.coalesce", &[A, W, W], &[W]);
    p.define(f, |b, args| {
        let base = args[0];
        let offset = args[1];
        let pool = args[2];
        let at = address(b, base, offset);
        let size = b.load(Width::Word, at, Offset::Words(0));
        let nil = number(b, 0);
        let merged = b.loop_(&[size], &[W], |b, state| {
            let size = state[0];
            let next = add(b, offset, size);
            let end = eq(b, next, pool);
            b.exit_if(end, |b| b.break_(&[size]));
            let after = address(b, base, next);
            let refs = b.load(Width::Word, after, Offset::Words(1));
            let free = eq(b, refs, nil);
            b.if_(
                free,
                &[],
                |b| {
                    let more = b.load(Width::Word, after, Offset::Words(0));
                    let total = add(b, size, more);
                    b.continue_(&[total]);
                },
                |b| b.break_(&[size]),
            );
        })[0];
        b.ret(&[merged]);
    });
    f
}

fn claiming(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.claim", &[A, W, W], &[]);
    p.define(f, |b, args| {
        let at = args[0];
        let requested = args[1];
        let cap = args[2];
        let merged = b.load(Width::Word, at, Offset::Words(0));
        let rest = sub(b, merged, requested);
        let minimum = number(b, size64(4 * word));
        let tiny = lt(b, rest, minimum);
        let nil = number(b, 0);
        let one = number(b, 1);
        b.unless(tiny, |b| {
            let tail = address(b, at, requested);
            b.store(Width::Word, tail, Offset::Words(0), rest);
            b.store(Width::Word, tail, Offset::Words(1), nil);
            b.store(Width::Word, tail, Offset::Words(2), nil);
            b.store(Width::Word, at, Offset::Words(0), requested);
        });
        b.store(Width::Word, at, Offset::Words(1), one);
        set_length(b, at, cap);
        b.ret(&[]);
    });
    f
}

fn digit_reader(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.digit", &[A, W], &[W]);
    p.define(f, |b, args| {
        let len = length(b, args[0]);
        let inside = lt(b, args[1], len);
        let value = b.if_(
            inside,
            &[W],
            |b| {
                let digit = read_digit(b, args[0], args[1], word);
                b.yield_(&[digit]);
            },
            |b| {
                let zero = number(b, 0);
                b.yield_(&[zero]);
            },
        )[0];
        b.ret(&[value]);
    });
    f
}

fn trimming(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.trim", &[A], &[]);
    p.define(f, |b, args| {
        let a = args[0];
        let len = length(b, a);
        let zero = number(b, 0);
        let one = number(b, 1);
        let n = b.loop_(&[len], &[W], |b, state| {
            let n = state[0];
            let empty = eq(b, n, zero);
            b.exit_if(empty, |b| b.break_(&[n]));
            let last = sub(b, n, one);
            let digit = read_digit(b, a, last, word);
            let empty = eq(b, digit, zero);
            b.if_(empty, &[], |b| b.continue_(&[last]), |b| b.break_(&[n]));
        })[0];
        set_length(b, a, n);
        b.ret(&[]);
    });
    f
}

/// Trim an object a routine has written, and answer the value it holds:
/// the object itself, or the immediate its number is where it is small.
fn finishing(
    p: &mut Program,
    (trim, narrow): (FunctionId, FunctionId),
    release: FunctionId,
    half: u64,
) -> FunctionId {
    let f = declare(p, "nat.finish", &[A], &[A]);
    p.define(f, |b, args| {
        let a = args[0];
        b.call(trim, &[a]);
        let len = length(b, a);
        // Two digits is more than half a word holds.
        let one = number(b, 1);
        let wide = lt(b, one, len);
        b.exit_if(wide, |b| {
            let named = handle(b, a);
            b.ret(&[named]);
        });
        let value = b.call_one(narrow, &[a]);
        let top = number(b, half);
        let fits = lt(b, value, top);
        b.exit_if(fits, |b| {
            b.call(release, &[a]);
            let encoded = small_word(b, value);
            b.ret(&[encoded]);
        });
        let named = handle(b, a);
        b.ret(&[named]);
    });
    f
}

/// Allocate an object for `count` digits. Its address is even, as every
/// block's is, so it is never taken for an immediate.
fn digits_allocation(
    p: &mut Program,
    (alloc, fail): (FunctionId, FunctionId),
    (word, most): (usize, u64),
) -> FunctionId {
    let f = declare(p, "nat.digits", &[W], &[A]);
    p.define(f, |b, args| {
        let count = args[0];
        let limit = number(b, most);
        let huge = lt(b, limit, count);
        b.fail_if(huge, fail);
        let bytes = number(b, size64(word));
        let bytes = b.binary(Binary::Mul, count, bytes);
        let out = b.call_one(alloc, &[bytes]);
        // No request is for none, which would be the shared empty object.
        set_length(b, out, count);
        b.ret(&[out]);
    });
    f
}

/// An object holding a word, trimmed but never read back as an immediate,
/// for a routine that reads digits of a number an immediate holds.
fn boxing(p: &mut Program, digits: FunctionId, trim: FunctionId, word: usize) -> FunctionId {
    let f = declare(p, "nat.box", &[W], &[A]);
    p.define(f, |b, args| {
        let one = number(b, 1);
        let out = b.call_one(digits, &[one]);
        let nil = number(b, 0);
        write_digit(b, out, nil, args[0], word);
        b.call(trim, &[out]);
        b.ret(&[out]);
    });
    f
}

fn comparison(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.compare_digits", &[A, A], &[W]);
    p.define(f, |b, args| {
        let a = args[0];
        let c = args[1];
        let la = length(b, a);
        let lc = length(b, c);
        let zero = number(b, 0);
        let one = number(b, 1);
        let two = number(b, 2);
        let less = lt(b, la, lc);
        b.exit_if(less, |b| b.ret(&[zero]));
        let greater = lt(b, lc, la);
        b.exit_if(greater, |b| b.ret(&[two]));
        let order = b.loop_(&[la], &[W], |b, state| {
            let n = state[0];
            let empty = eq(b, n, zero);
            b.exit_if(empty, |b| b.break_(&[one]));
            let i = sub(b, n, one);
            let x = read_digit(b, a, i, word);
            let y = read_digit(b, c, i, word);
            let less = lt(b, x, y);
            b.exit_if(less, |b| b.break_(&[zero]));
            let greater = lt(b, y, x);
            b.if_(greater, &[], |b| b.break_(&[two]), |b| b.continue_(&[i]));
        })[0];
        b.ret(&[order]);
    });
    f
}

/// The longer of `a` and `c`, then the other.
fn longer_first(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> [ValueId; 2] {
    let la = length(b, a);
    let lc = length(b, c);
    let less = lt(b, la, lc);
    let pair = b.if_(less, &[A, A], |b| b.yield_(&[c, a]), |b| b.yield_(&[a, c]));
    [pair[0], pair[1]]
}

/// Where the first digit of the object at `a` lies.
fn first_digit(b: &mut Builder<'_>, a: ValueId, word: usize) -> ValueId {
    let header = number(b, size64(3 * word));
    address(b, a, header)
}

/// Digits `from` up to `len` of `a` written to `out`, `carry` added to the
/// first and what that carries to the next, and what carries out of the
/// last: the rest of a sum past the shorter operand. A borrow taken
/// likewise where `borrows` says, for the rest of a difference.
fn carried_on(
    b: &mut Builder<'_>,
    (out, a): (ValueId, ValueId),
    (from, len, carry): (ValueId, ValueId, ValueId),
    borrows: bool,
    word: usize,
) -> ValueId {
    let one = number(b, 1);
    b.loop_(&[from, carry], &[W], |b, state| {
        let (i, carry) = (state[0], state[1]);
        let done = eq(b, i, len);
        b.exit_if(done, |b| b.break_(&[carry]));
        let x = read_digit(b, a, i, word);
        let (digit, carry) = if borrows {
            (sub(b, x, carry), lt(b, x, carry))
        } else {
            let sum = add(b, x, carry);
            (sum, lt(b, sum, carry))
        };
        write_digit(b, out, i, digit, word);
        let next = add(b, i, one);
        b.continue_(&[next, carry]);
    })[0]
}

/// `long ± short` written to `out`, as `run` says, as many digits as
/// `long` has: what carries out of the last. Where the target provides the
/// run, it takes the digits both have, and the carry is carried on through
/// the rest; otherwise one loop reads a digit of `short` or nought past
/// its last, which is less to write than a loop and another after it.
fn paired(
    b: &mut Builder<'_>,
    (runs, run): (Runs, Run),
    (out, long, short): (ValueId, ValueId, ValueId),
    word: usize,
) -> ValueId {
    let len = length(b, long);
    let common = length(b, short);
    let borrows = run == Run::Sub;
    if runs.provided(run).is_some() {
        let at = [out, long, short].map(|v| first_digit(b, v, word));
        let carry = runs.call(b, run, [at[0], at[1], at[2], common]);
        return carried_on(b, (out, long), (common, len, carry), borrows, word);
    }
    let (zero, one) = (number(b, 0), number(b, 1));
    b.loop_(&[zero, zero], &[W], |b, state| {
        let (i, carry) = (state[0], state[1]);
        let done = eq(b, i, len);
        b.exit_if(done, |b| b.break_(&[carry]));
        let x = read_digit(b, long, i, word);
        let inside = lt(b, i, common);
        let y = b.if_(
            inside,
            &[W],
            |b| {
                let y = read_digit(b, short, i, word);
                b.yield_(&[y]);
            },
            |b| b.yield_(&[zero]),
        )[0];
        let (digit, carry) = if borrows {
            super::digits::sub_borrow(b, x, y, carry)
        } else {
            super::digits::add_carry(b, x, y, carry)
        };
        write_digit(b, out, i, digit, word);
        let next = add(b, i, one);
        b.continue_(&[next, carry]);
    })[0]
}

fn addition(p: &mut Program, storage: Storage) -> FunctionId {
    let Storage {
        alloc,
        finish,
        fail,
        most,
        word,
        runs,
        ..
    } = storage;
    let f = declare(p, "nat.add_digits", &[A, A], &[A]);
    p.define(f, |b, args| {
        let [long, short] = longer_first(b, args[0], args[1]);
        let len = length(b, long);
        let limit = number(b, most);
        let fits = lt(b, len, limit);
        b.fail_unless(fits, fail);
        let one = number(b, 1);
        let cap = add(b, len, one);
        let out = b.call_one(alloc, &[cap]);
        let carry = paired(b, (runs, Run::Add), (out, long, short), word);
        write_digit(b, out, len, carry, word);
        let result = b.call_one(finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// A bitwise operation on two objects, a digit of each at a time: as many
/// digits as the longer has, since a digit past the shorter's last is
/// nought, and trimmed after, since an and or an exclusive or may clear the
/// top ones.
fn bitwise_digits(
    p: &mut Program,
    storage: Storage,
    digit: FunctionId,
    (op, name): (Binary, &str),
) -> FunctionId {
    let Storage {
        alloc,
        finish,
        word,
        ..
    } = storage;
    let f = declare(p, &format!("nat.{name}_digits"), &[A, A], &[A]);
    p.define(f, |b, args| {
        let a = args[0];
        let c = args[1];
        let la = length(b, a);
        let lc = length(b, c);
        let less = lt(b, la, lc);
        let len = b.if_(less, &[W], |b| b.yield_(&[lc]), |b| b.yield_(&[la]))[0];
        let one = number(b, 1);
        let zero = number(b, 0);
        // A digit more than the answer needs, nought, as a sum's carry
        // is: an operand may be a nought with no digits, and no request
        // is for none.
        let cap = add(b, len, one);
        let out = b.call_one(alloc, &[cap]);
        b.loop_(&[zero], &[], |b, state| {
            let i = state[0];
            let done = eq(b, i, len);
            b.exit_if(done, |b| b.break_(&[]));
            let x = b.call_one(digit, &[a, i]);
            let y = b.call_one(digit, &[c, i]);
            let result = b.binary(op, x, y);
            write_digit(b, out, i, result, word);
            let next = add(b, i, one);
            b.continue_(&[next]);
        });
        write_digit(b, out, len, zero, word);
        let result = b.call_one(finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// `x` moved down `k` places where `near` says `k` is below the word, read
/// at `narrow`; nought where it is not.
fn shifted_down_within(
    b: &mut Builder<'_>,
    x: ValueId,
    k: ValueId,
    (near, narrow): (ValueId, Class),
) -> ValueId {
    b.if_(
        near,
        &[W],
        |b| {
            let by = b.convert(narrow, k);
            let moved = b.binary(Binary::ShiftDown, x, by);
            b.yield_(&[moved]);
        },
        |b| {
            let zero = number(b, 0);
            b.yield_(&[zero]);
        },
    )[0]
}

/// `count` noughts written from the start of `out`.
fn write_zeros(b: &mut Builder<'_>, out: ValueId, count: ValueId, word: usize) {
    let (one, zero) = (number(b, 1), number(b, 0));
    b.loop_(&[zero], &[], |b, state| {
        let i = state[0];
        let done = eq(b, i, count);
        b.exit_if(done, |b| b.break_(&[]));
        write_digit(b, out, i, zero, word);
        let next = add(b, i, one);
        b.continue_(&[next]);
    });
}

/// The class of a distance below a word of `bits`: as few bits as hold
/// every one, so that a target shifts by it in one instruction.
fn distance_class(bits: u16) -> Class {
    let needed = (u16::BITS - (bits - 1).leading_zeros()).max(1);
    Class::fixed(u16::try_from(needed).expect("a word's bits"))
}

/// An object's digits moved `whole` digits and `part` bits, up or down:
/// up, each digit's low bits go up `part` places and its high bits carry
/// into the next digit; down, each digit is the one `whole` above it moved
/// down `part` places, with the low bits of the one above that carried in.
/// No distance is ever the word or more, which a machine takes modulo it.
fn shifting_digits(
    p: &mut Program,
    storage: Storage,
    digit: FunctionId,
    direction: Direction,
) -> FunctionId {
    let bits = word_bits(storage.word);
    let narrow = distance_class(bits);
    let name = match direction {
        Direction::Up => "nat.shift_up_digits",
        Direction::Down => "nat.shift_down_digits",
    };
    let f = declare(p, name, &[A, W, narrow], &[A]);
    p.define(f, |b, args| {
        let moved = Moved {
            storage,
            digit,
            a: args[0],
            whole: args[1],
            part: args[2],
        };
        let out = match direction {
            Direction::Up => moved.up(b),
            Direction::Down => moved.down(b),
        };
        let result = b.call_one(storage.finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// An object's digits being moved, and how far.
#[derive(Clone, Copy)]
struct Moved {
    storage: Storage,
    digit: FunctionId,
    a: ValueId,
    whole: ValueId,
    part: ValueId,
}

impl Moved {
    /// How far the bits carried between digits move: the rest of the word
    /// less one, after one place moved first, so that no distance is the
    /// word; and a distance of one.
    fn rest(self, b: &mut Builder<'_>) -> (ValueId, ValueId) {
        let narrow = distance_class(word_bits(self.storage.word));
        let top = b.constant(narrow, u64::from(word_bits(self.storage.word) - 1));
        let rest = b.binary_at(narrow, Binary::Sub, top, self.part);
        (rest, b.constant(narrow, 1))
    }

    /// The digits moved up, `whole` noughts below them, as an object of
    /// digits not yet trimmed.
    fn up(self, b: &mut Builder<'_>) -> ValueId {
        let Self {
            storage,
            digit,
            a,
            whole,
            part,
        } = self;
        let word = storage.word;
        let (rest, single) = self.rest(b);
        let la = length(b, a);
        let (one, zero) = (number(b, 1), number(b, 0));
        let len = add(b, la, whole);
        let cap = add(b, len, one);
        let out = b.call_one(storage.alloc, &[cap]);
        write_zeros(b, out, whole, word);
        let all = number(b, u64::MAX >> (64 - word_bits(word)));
        let low = b.binary(Binary::ShiftDown, all, part);
        let carry = b.loop_(&[zero, zero], &[W], |b, state| {
            let (i, carry) = (state[0], state[1]);
            let done = eq(b, i, la);
            b.exit_if(done, |b| b.break_(&[carry]));
            let x = b.call_one(digit, &[a, i]);
            let kept = b.binary(Binary::And, x, low);
            let moved = b.binary(Binary::ShiftUp, kept, part);
            let result = b.binary(Binary::Or, moved, carry);
            let at = add(b, i, whole);
            write_digit(b, out, at, result, word);
            let halved = b.binary(Binary::ShiftDown, x, single);
            let carried = b.binary(Binary::ShiftDown, halved, rest);
            let next = add(b, i, one);
            b.continue_(&[next, carried]);
        })[0];
        write_digit(b, out, len, carry, word);
        out
    }

    /// The digits moved down, those below `whole` gone, as an object of
    /// digits not yet trimmed; nought where every digit is gone.
    fn down(self, b: &mut Builder<'_>) -> ValueId {
        let Self {
            storage,
            digit,
            a,
            whole,
            part,
        } = self;
        let word = storage.word;
        let (rest, single) = self.rest(b);
        let la = length(b, a);
        let (one, zero) = (number(b, 1), number(b, 0));
        let gone = lt(b, whole, la);
        b.exit_unless(gone, |b| {
            let zero = small(b, 0);
            b.ret(&[zero]);
        });
        let len = sub(b, la, whole);
        let cap = add(b, len, one);
        let out = b.call_one(storage.alloc, &[cap]);
        let power = b.binary(Binary::ShiftUp, one, part);
        let below = sub(b, power, one);
        b.loop_(&[zero], &[], |b, state| {
            let i = state[0];
            let done = eq(b, i, len);
            b.exit_if(done, |b| b.break_(&[]));
            let at = add(b, i, whole);
            let x = b.call_one(digit, &[a, at]);
            let moved = b.binary(Binary::ShiftDown, x, part);
            let above = add(b, at, one);
            let y = b.call_one(digit, &[a, above]);
            let kept = b.binary(Binary::And, y, below);
            let lifted = b.binary(Binary::ShiftUp, kept, single);
            let lifted = b.binary(Binary::ShiftUp, lifted, rest);
            let result = b.binary(Binary::Or, moved, lifted);
            write_digit(b, out, i, result, word);
            let next = add(b, i, one);
            b.continue_(&[next]);
        });
        write_digit(b, out, len, zero, word);
        out
    }
}

/// `a - c` where `a` is the greater, or nought where it is not: the
/// shorter run taken from as much of the longer, then the borrow carried
/// on through the rest.
fn monus(p: &mut Program, storage: Storage, compare: FunctionId) -> FunctionId {
    let Storage {
        alloc,
        finish,
        word,
        runs,
        ..
    } = storage;
    let f = declare(p, "nat.sub_digits", &[A, A], &[A]);
    p.define(f, |b, args| {
        let a = args[0];
        let c = args[1];
        let order = b.call_one(compare, &[a, c]);
        let two = number(b, 2);
        let greater = eq(b, order, two);
        b.exit_unless(greater, |b| {
            let z = small(b, 0);
            b.ret(&[z]);
        });
        let len = length(b, a);
        let out = b.call_one(alloc, &[len]);
        paired(b, (runs, Run::Sub), (out, a, c), word);
        let result = b.call_one(finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// The product of two objects, a row for each digit of the shorter: the
/// first row writes the longer times its digit, and each after it adds
/// the longer times its digit into what the rows before wrote, from one
/// digit further up.
fn multiplication(p: &mut Program, storage: Storage) -> FunctionId {
    let Storage {
        alloc,
        finish,
        fail,
        most,
        word,
        runs,
        ..
    } = storage;
    let f = declare(p, "nat.mul_digits", &[A, A], &[A]);
    p.define(f, |b, args| {
        let [long, short] = longer_first(b, args[0], args[1]);
        let ll = length(b, long);
        let ls = length(b, short);
        let nil = number(b, 0);
        // The shorter is no longer than the longer, so one empty is enough.
        let empty = eq(b, ls, nil);
        b.exit_if(empty, |b| {
            let z = small(b, 0);
            b.ret(&[z]);
        });
        // Check each component before addition, including large static inputs.
        let limit = number(b, most);
        let huge = lt(b, limit, ll);
        b.fail_if(huge, fail);
        let room = sub(b, limit, ll);
        let huge = lt(b, room, ls);
        b.fail_if(huge, fail);
        let cap = add(b, ll, ls);
        let out = b.call_one(alloc, &[cap]);
        rows(b, runs, (out, long, short), word);
        let result = b.call_one(finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// Each row of a product into `out`: the longer times each digit of the
/// shorter, the first written, or added into nought where there is no run
/// writing it, and each after added in a digit further up, and what
/// carries out of each the digit past it.
fn rows(
    b: &mut Builder<'_>,
    runs: Runs,
    (out, long, short): (ValueId, ValueId, ValueId),
    word: usize,
) {
    let ll = length(b, long);
    let ls = length(b, short);
    let nil = number(b, 0);
    let one = number(b, 1);
    let from = first_digit(b, long, word);
    let to = first_digit(b, out, word);
    let first = if let Some(mul) = runs.provided(Run::Mul) {
        let x = read_digit(b, short, nil, word);
        let carry = b.call_one(mul, &[to, from, ll, x]);
        write_digit(b, out, ll, carry, word);
        one
    } else {
        write_zeros(b, out, ll, word);
        nil
    };
    b.loop_(&[first], &[], |b, state| {
        let i = state[0];
        let done = eq(b, i, ls);
        b.exit_if(done, |b| b.break_(&[]));
        let x = read_digit(b, short, i, word);
        let to = digit_address(b, out, i, word);
        let carry = runs.call(b, Run::MulAdd, [to, from, ll, x]);
        let top = add(b, i, ll);
        write_digit(b, out, top, carry, word);
        let next = add(b, i, one);
        b.continue_(&[next]);
    });
}

/// The quotient of the two digits `high:low` by `divisor`, whose top bit
/// is set and which is more than `high`, so that the quotient is a digit:
/// Hacker's Delight's `divlu`, a half digit at a time, so that nothing it
/// divides or multiplies is wider than a word.
fn dividing_word(p: &mut Program, word: usize) -> FunctionId {
    let bits = u16::try_from(word * 4).expect("half a word's bits fit u16");
    let f = declare(p, "nat.divide_word", &[W, W, W], &[W]);
    p.define(f, |b, args| {
        let (high, low, divisor) = (args[0], args[1], args[2]);
        let base = number(b, 1 << bits);
        let upper = b.shift(W, Direction::Down, divisor, bits);
        let lower = b.binary(Binary::Mod, divisor, base);
        let first = b.shift(W, Direction::Down, low, bits);
        let second = b.binary(Binary::Mod, low, base);
        let halves = (upper, lower);
        let q1 = half_quotient(b, (high, first), halves, bits);
        // What is left is less than the divisor, so the word it wraps to
        // is exactly it.
        let lifted = b.shift(W, Direction::Up, high, bits);
        let lifted = add(b, lifted, first);
        let taken = b.binary(Binary::Mul, q1, divisor);
        let rest = sub(b, lifted, taken);
        let q0 = half_quotient(b, (rest, second), halves, bits);
        let q = b.shift(W, Direction::Up, q1, bits);
        let q = add(b, q, q0);
        b.ret(&[q]);
    });
    f
}

/// One half digit of `divlu`'s quotient: `high` and the next half digit
/// `next`, divided by the divisor's halves. The estimate from the upper
/// half alone is too big by two at most, and is brought down while it is
/// at least a half digit's base or its product with the lower half passes
/// what is left.
fn half_quotient(
    b: &mut Builder<'_>,
    (high, next): (ValueId, ValueId),
    (upper, lower): (ValueId, ValueId),
    bits: u16,
) -> ValueId {
    let base = number(b, 1 << bits);
    let guess = b.binary(Binary::Div, high, upper);
    let product = b.binary(Binary::Mul, guess, upper);
    let rest = sub(b, high, product);
    b.loop_(&[guess, rest], &[W], |b, state| {
        let (q, r) = (state[0], state[1]);
        let most = number(b, (1 << bits) - 1);
        let wide = lt(b, most, q);
        let over = b.if_(
            wide,
            &[W],
            |b| {
                let yes = number(b, 1);
                b.yield_(&[yes]);
            },
            |b| {
                // `r` is below the base here, so this is a word.
                let product = b.binary(Binary::Mul, q, lower);
                let lifted = b.shift(W, Direction::Up, r, bits);
                let lifted = add(b, lifted, next);
                let over = lt(b, lifted, product);
                b.yield_(&[over]);
            },
        )[0];
        let one = number(b, 1);
        let fine = lt(b, over, one);
        b.exit_if(fine, |b| b.break_(&[q]));
        let q = sub(b, q, one);
        let r = add(b, r, upper);
        let small = lt(b, r, base);
        b.if_(small, &[], |b| b.continue_(&[q, r]), |b| b.break_(&[q]));
    })[0]
}

/// The power of two taking `top`, a digit that is not nought, to one whose
/// top bit is set: what both operands of a division are scaled by.
fn normalizing(p: &mut Program, half: u64) -> FunctionId {
    let f = declare(p, "nat.normal", &[W], &[W]);
    p.define(f, |b, args| {
        let one = number(b, 1);
        let two = number(b, 2);
        let pow = b.loop_(&[one, args[0]], &[W], |b, state| {
            let (pow, x) = (state[0], state[1]);
            let below = number(b, half - 1);
            let set = lt(b, below, x);
            b.exit_if(set, |b| b.break_(&[pow]));
            let pow = b.binary(Binary::Mul, pow, two);
            let x = b.binary(Binary::Mul, x, two);
            b.continue_(&[pow, x]);
        })[0];
        b.ret(&[pow]);
    });
    f
}

/// Knuth's estimate of the quotient digit at `j`: the top two digits there
/// of the remainder `u`, divided by the divisor `v`'s top digit, then
/// brought down while its product with `v`'s next digit passes what the
/// three top digits of `u` leave. It is then at most one too big. Each
/// digit is read as the digit of the number scaled by `pow`, the power of
/// two setting `v`'s top bit, which is what makes the estimate close; the
/// numbers themselves are left as they are, as what is taken from one
/// scaled is what is taken from it unscaled, scaled.
fn estimating(p: &mut Program, divide: FunctionId, half: u64, word: usize) -> FunctionId {
    let f = declare(p, "nat.estimate", &[A, A, W, W], &[W]);
    p.define(f, |b, args| {
        let (u, v, j, pow) = (args[0], args[1], args[2], args[3]);
        let worth = worth(b, half, pow);
        let scaled = |b: &mut Builder<'_>, x, i| scaled_digit(b, (x, i), (pow, worth), word);
        let n = length(b, v);
        let one = number(b, 1);
        let at = add(b, j, n);
        let u2 = scaled(b, u, at);
        let at = sub(b, at, one);
        let u1 = scaled(b, u, at);
        let top = sub(b, n, one);
        let v1 = scaled(b, v, top);
        let [q, r, over] = first_estimate(b, divide, (u2, u1, v1), word);
        // A remainder past a digit, or no next digit, settles it.
        let two = number(b, 2);
        let short = lt(b, n, two);
        let settled = add(b, over, short);
        let zero = number(b, 0);
        let open = eq(b, settled, zero);
        b.exit_unless(open, |b| b.ret(&[q]));
        let next = sub(b, top, one);
        let v2 = scaled(b, v, next);
        let at = sub(b, at, one);
        let u0 = scaled(b, u, at);
        let q = corrected(b, [q, r], (v1, v2, u0));
        b.ret(&[q]);
    });
    f
}

/// The estimate from the top two digits `u2:u1` of what is left and the
/// top digit `v1` of the divisor, the remainder it leaves, and one where
/// that remainder is past a digit. The top digit of what is left is at most
/// the divisor's; where it is the divisor's, the quotient digit is the
/// largest there is.
fn first_estimate(
    b: &mut Builder<'_>,
    divide: FunctionId,
    (u2, u1, v1): (ValueId, ValueId, ValueId),
    word: usize,
) -> [ValueId; 3] {
    let below = lt(b, u2, v1);
    // Two values cross the edge, which is all the narrowest target carries.
    let start = b.if_(
        below,
        &[W, W],
        |b| {
            let q = b.call_one(divide, &[u2, u1, v1]);
            let taken = b.binary(Binary::Mul, q, v1);
            let r = sub(b, u1, taken);
            b.yield_(&[q, r]);
        },
        |b| {
            let q = number(b, u64::MAX >> (64 - 8 * word));
            let r = add(b, u1, v1);
            b.yield_(&[q, r]);
        },
    );
    let (q, r) = (start[0], start[1]);
    // Only the largest estimate's remainder can pass a digit: `u1 + v1`
    // wrapping, which leaves less than `u1`.
    let wrapped = lt(b, r, u1);
    let one = number(b, 1);
    let largest = sub(b, one, below);
    let over = b.binary(Binary::Mul, wrapped, largest);
    [q, r, over]
}

/// The estimate, and `r` it leaves, as `start` holds them, brought down while its product with the
/// divisor's next digit `v2` passes `r` and the next digit `u0` of what is
/// left, or until `r` passes a digit. Twice at most.
fn corrected(
    b: &mut Builder<'_>,
    start: [ValueId; 2],
    (v1, v2, u0): (ValueId, ValueId, ValueId),
) -> ValueId {
    b.loop_(&start, &[W], |b, state| {
        let (q, r) = (state[0], state[1]);
        let (low, high) = mul_wide(b, q, v2);
        let past = lt(b, r, high);
        let level = eq(b, high, r);
        let low_past = lt(b, u0, low);
        let level_past = b.binary(Binary::Mul, level, low_past);
        let over = add(b, past, level_past);
        let one = number(b, 1);
        let fine = lt(b, over, one);
        b.exit_if(fine, |b| b.break_(&[q]));
        let q = sub(b, q, one);
        let grown = add(b, r, v1);
        let wrapped = lt(b, grown, r);
        b.if_(
            wrapped,
            &[],
            |b| b.break_(&[q]),
            |b| b.continue_(&[q, grown]),
        );
    })[0]
}

/// The routines one quotient digit of a long division calls.
#[derive(Clone, Copy)]
struct Steps {
    estimate: FunctionId,
    runs: Runs,
}

/// The quotient digit at `j` of dividing `u` by `v`, whose digits are
/// read scaled by `pow`, taking that many `v` from `u`, as Knuth's
/// algorithm D does.
fn quotient_digit(
    b: &mut Builder<'_>,
    steps: Steps,
    (u, v, j, pow): (ValueId, ValueId, ValueId, ValueId),
    word: usize,
) -> ValueId {
    let q = b.call_one(steps.estimate, &[u, v, j, pow]);
    let n = length(b, v);
    let at = digit_address(b, u, j, word);
    let from = first_digit(b, v, word);
    let carry = steps.runs.call(b, Run::MulSub, [at, from, n, q]);
    let top = add(b, j, n);
    let x = read_digit(b, u, top, word);
    let rest = sub(b, x, carry);
    write_digit(b, u, top, rest, word);
    // Taking too much leaves the top digit short; the estimate was one too
    // big, and one `v` goes back.
    let short = lt(b, x, carry);
    b.if_(
        short,
        &[W],
        |b| {
            let carry = steps.runs.call(b, Run::Add, [at, at, from, n]);
            let x = read_digit(b, u, top, word);
            let x = add(b, x, carry);
            write_digit(b, u, top, x, word);
            let one = number(b, 1);
            let q = sub(b, q, one);
            b.yield_(&[q]);
        },
        |b| b.yield_(&[q]),
    )[0]
}

/// What every division shares: dividing two digits by one, the power of
/// two that sets a digit's top bit, and short division by one digit.
#[derive(Clone, Copy)]
struct Divisions {
    two_by_one: FunctionId,
    normal: FunctionId,
    short: FunctionId,
}

impl Divisions {
    fn append(p: &mut Program, storage: Storage) -> Self {
        let two_by_one = dividing_word(p, storage.word);
        let normal = normalizing(p, storage.half);
        Self {
            two_by_one,
            normal,
            short: short_division(p, storage, (normal, two_by_one)),
        }
    }
}

/// Division by one digit, `d`, a digit of the quotient at a time from the
/// top: the dividend is scaled as it is read, each digit from itself and
/// the one below, so nothing but the quotient is allocated, and nothing at
/// all for a remainder. This is what writing a number in decimal asks.
fn short_division(
    p: &mut Program,
    storage: Storage,
    (normal, divide): (FunctionId, FunctionId),
) -> FunctionId {
    let Storage {
        alloc,
        finish,
        word,
        half,
        ..
    } = storage;
    let from_word = promotion(p, storage);
    let f = declare(p, "nat.divide_short", &[A, W, W], &[A]);
    p.define(f, |b, args| {
        let (a, d, remainder) = (args[0], args[1], args[2]);
        zero_if_empty(b, a);
        let pow = b.call_one(normal, &[d]);
        let q = quotient_room(b, alloc, (a, remainder));
        let short = Shortened {
            a,
            q,
            remainder,
            pow,
            worth: worth(b, half, pow),
            divisor: b.binary(Binary::Mul, d, pow),
        };
        let r = short_digits(b, short, divide, word);
        let out = b.if_(
            remainder,
            &[A],
            |b| {
                // What is left, scaled back: a word, held as a natural.
                let r = b.binary(Binary::Div, r, pow);
                let out = b.call_one(from_word, &[r]);
                b.yield_(&[out]);
            },
            |b| {
                let out = b.call_one(finish, &[q]);
                b.yield_(&[out]);
            },
        )[0];
        b.ret(&[out]);
    });
    f
}

/// Answer nought where `a` is an object with no digits, which is nought,
/// and so is all it divides to.
fn zero_if_empty(b: &mut Builder<'_>, a: ValueId) {
    let len = length(b, a);
    let zero = number(b, 0);
    let empty = eq(b, len, zero);
    b.exit_if(empty, |b| {
        let none = small(b, 0);
        b.ret(&[none]);
    });
}

/// Room for the quotient of dividing `a`, as many digits as it has, where
/// more than the `remainder` is wanted; otherwise an immediate nothing
/// writes to.
fn quotient_room(
    b: &mut Builder<'_>,
    alloc: FunctionId,
    (a, remainder): (ValueId, ValueId),
) -> ValueId {
    b.if_(
        remainder,
        &[A],
        |b| {
            let none = small(b, 0);
            b.yield_(&[none]);
        },
        |b| {
            let len = length(b, a);
            let q = b.call_one(alloc, &[len]);
            b.yield_(&[q]);
        },
    )[0]
}

/// What a short division's loop reads and writes: the dividend `a`, the quotient
/// `q` it writes unless it wants only the `remainder`, the power `pow` the
/// digit was scaled by, what a digit is `worth` in the next one up, and the
/// scaled `divisor`.
#[derive(Clone, Copy)]
struct Shortened {
    a: ValueId,
    q: ValueId,
    remainder: ValueId,
    pow: ValueId,
    worth: ValueId,
    divisor: ValueId,
}

/// A short division's digits, from the top: what is left of the scaled
/// dividend at the end.
fn short_digits(b: &mut Builder<'_>, short: Shortened, divide: FunctionId, word: usize) -> ValueId {
    let Shortened {
        a,
        q,
        remainder,
        pow,
        worth,
        divisor,
    } = short;
    let len = length(b, a);
    let zero = number(b, 0);
    let one = number(b, 1);
    let last = sub(b, len, one);
    let x = read_digit(b, a, last, word);
    let first = b.binary(Binary::Div, x, worth);
    b.loop_(&[len, first], &[W], |b, state| {
        let (n, r) = (state[0], state[1]);
        let done = eq(b, n, zero);
        b.exit_if(done, |b| b.break_(&[r]));
        let i = sub(b, n, one);
        let digit = scaled_digit(b, (a, i), (pow, worth), word);
        let quotient = b.call_one(divide, &[r, digit, divisor]);
        let taken = b.binary(Binary::Mul, quotient, divisor);
        let r = sub(b, digit, taken);
        b.unless(remainder, |b| {
            write_digit(b, q, i, quotient, word);
        });
        b.continue_(&[i, r]);
    })[0]
}

/// Digit `i` of `a` scaled by `pow`: its own bits moved up, and the top
/// bits of the digit below moved in, which dividing that by `worth` gives.
fn scaled_digit(
    b: &mut Builder<'_>,
    (a, i): (ValueId, ValueId),
    (pow, worth): (ValueId, ValueId),
    word: usize,
) -> ValueId {
    let x = read_digit(b, a, i, word);
    let moved = b.binary(Binary::Mul, x, pow);
    let zero = number(b, 0);
    let bottom = eq(b, i, zero);
    let below = b.if_(
        bottom,
        &[W],
        |b| b.yield_(&[zero]),
        |b| {
            let one = number(b, 1);
            let lower = sub(b, i, one);
            let y = read_digit(b, a, lower, word);
            let up = b.binary(Binary::Div, y, worth);
            b.yield_(&[up]);
        },
    )[0];
    add(b, moved, below)
}

/// What a digit is worth in the one below it once both are scaled by
/// `pow`, a power of two: the base over `pow`. Where `pow` is one that is
/// the base, which wraps to nought, and a quotient by nought is nought, so
/// nothing moves between digits, as nothing should.
fn worth(b: &mut Builder<'_>, half: u64, pow: ValueId) -> ValueId {
    let top = number(b, half);
    let two = number(b, 2);
    let worth = b.binary(Binary::Div, top, pow);
    b.binary(Binary::Mul, worth, two)
}

/// Long division a digit at a time, each quotient digit estimated from the
/// top digits of both operands as scaled by the power of two setting the
/// divisor's top bit, and taken from what is left of the dividend as it
/// is: so the divisor is read where it lies, and what is left at the end
/// is the remainder.
#[expect(
    clippy::too_many_lines,
    reason = "one generated div/mod routine and its scratch lifetimes"
)]
fn division(
    p: &mut Program,
    storage: Storage,
    (compare, retain): (FunctionId, FunctionId),
    divisions: Divisions,
) -> FunctionId {
    let Storage {
        alloc,
        finish,
        word,
        half,
        release,
        ..
    } = storage;
    let Divisions {
        two_by_one,
        normal,
        short,
    } = divisions;
    let steps = Steps {
        estimate: estimating(p, two_by_one, half, word),
        runs: storage.runs,
    };
    let f = declare(p, "nat.divmod", &[A, A, W], &[A]);
    p.define(f, |b, args| {
        let a = args[0];
        let c = args[1];
        let remainder = args[2];
        let la = length(b, a);
        let lc = length(b, c);
        let nil = number(b, 0);
        let one = number(b, 1);
        let empty = eq(b, lc, nil);
        let order = b.call_one(compare, &[a, c]);
        let less = eq(b, order, nil);
        // Both trivial paths borrow `a` and must create an owned result.
        for trivial in [empty, less] {
            b.exit_if(trivial, |b| {
                let result = b.if_(
                    remainder,
                    &[A],
                    |b| {
                        let kept = b.call_one(retain, &[a]);
                        let kept = handle(b, kept);
                        b.yield_(&[kept]);
                    },
                    |b| {
                        let z = small(b, 0);
                        b.yield_(&[z]);
                    },
                )[0];
                b.ret(&[result]);
            });
        }
        let last = sub(b, lc, one);
        let top = read_digit(b, c, last, word);
        let single = eq(b, lc, one);
        b.exit_if(single, |b| {
            let out = b.call_one(short, &[a, top, remainder]);
            b.ret(&[out]);
        });
        let pow = b.call_one(normal, &[top]);
        // What is left of `a`, with a digit past its own, nought, for the
        // digit scaling moves its top bits into.
        // `la+1` cannot overflow: a valid object also has its header.
        let cap = add(b, la, one);
        let u = b.call_one(alloc, &[cap]);
        copied(b, storage.runs, (u, a), word);
        write_digit(b, u, la, nil, word);
        let v = c;
        let count = sub(b, la, lc);
        let count = add(b, count, one);
        let q = b.call_one(alloc, &[count]);
        b.loop_(&[count], &[], |b, state| {
            let n = state[0];
            let done = eq(b, n, nil);
            b.exit_if(done, |b| b.break_(&[]));
            let j = sub(b, n, one);
            let digit = quotient_digit(b, steps, (u, v, j, pow), word);
            write_digit(b, q, j, digit, word);
            b.continue_(&[j]);
        });
        let out = b.if_(
            remainder,
            &[A],
            |b| {
                b.call(release, &[q]);
                set_length(b, u, lc);
                let out = b.call_one(finish, &[u]);
                b.yield_(&[out]);
            },
            |b| {
                b.call(release, &[u]);
                let out = b.call_one(finish, &[q]);
                b.yield_(&[out]);
            },
        )[0];
        b.ret(&[out]);
    });
    f
}

/// The digits of `a` written to `out`: by the run writing a product, times
/// one, where the target provides it, and a digit a step otherwise.
fn copied(b: &mut Builder<'_>, runs: Runs, (out, a): (ValueId, ValueId), word: usize) {
    let len = length(b, a);
    let nil = number(b, 0);
    if let Some(mul) = runs.provided(Run::Mul) {
        let one = number(b, 1);
        let [to, from] = [out, a].map(|x| first_digit(b, x, word));
        b.call(mul, &[to, from, len, one]);
    } else {
        carried_on(b, (out, a), (nil, len, nil), false, word);
    }
}

#[derive(Clone, Copy)]
enum DivisionResult {
    Quotient,
    Remainder,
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
