//! Splitting numbers wider than a word into words.
//!
//! Before a target is chosen, a number known to fit sixty-four bits is a
//! fixed width however wide its target's word is, since what a word holds is
//! the target's to say. A target whose word is narrower holds each such
//! number as as many words as it needs, the least significant first: here
//! every value, parameter, result and field of one becomes that many words,
//! and every instruction reading or writing one does so a word at a time.
//! Nothing is put on the heap, and a number that fits a word is untouched.
//!
//! A sum and a difference go word to word, carrying; a product is the
//! schoolbook one, kept to as many words as the result is known to need, and
//! in one routine where the target asks for it; an order is decided from the most
//! significant word down; a shift moves whole words and the bits between
//! them. A quotient and a remainder by a divisor that fits half a word are
//! short division, and by one that fits a 16-bit word long division; by a
//! wider one they go through a natural and back.
//!
//! A routine passed or answering a number wider than a word is passed or
//! answers it as words, the least significant first, as anything else here
//! holds one: a 64-bit clock reading on the 32-bit Thumb is two words,
//! which its target fills. The logical entry is passed what fits its word,
//! so what a target hands it is never split.
//!
//! A target may hold a number wider than its word whole, as wasm32 holds
//! 64 bits in an `i64`. Such a number is split nowhere, but is converted to
//! and from a natural as its words, since a natural is made of words.
//! Where code has room, a natural small enough for its lowest word is
//! converted as that word alone, and a number whose words above the lowest
//! are zero becomes that word's natural: a list of naturals read and written
//! as 64-bit numbers on a 32-bit target would otherwise multiply and divide
//! by the base for each. Where code is scarce, as on the 6502, the test
//! costs more room than its time is worth.

use std::cell::RefCell;
use std::collections::BTreeMap;

use super::{BufferMove, BufferPosition, BufferSlice};
use num_bigint::BigUint;

use barb::index::append_range;

use super::digits::{CarriedDigit, WideProduct, add_carry, mul_halves, sub_borrow};
use super::rewrite::{self, Declarations, Rebuild};
use super::{
    Binary, Builder, Class, Direction, Exit, FunctionId, Op, Program, Range, Relation, ShapeId,
    Terminator, ValueId,
};

const W: Class = Class::Word;

/// The widest word that long division divides a bit at a time. On a 32-bit
/// word the loop is twice as long, and wasm32 ran a fifth more fuel in the
/// `sort` probes than it does through a natural.
const LONGEST_DIVIDED_BY_BITS: u16 = 16;

/// Rebuild `source` so that nothing is held wider than `widest_bits`, as
/// words of `word_bits`. A program with nothing wider than a word is
/// returned as it stands.
///
/// # Panics
/// If `source` was lowered for another word.
#[must_use]
pub fn split(source: &Program, word_bits: u16, widest_bits: u16) -> Program {
    bind(
        words_of(source, word_bits, widest_bits, true, None).unwrap_or_else(|| source.clone()),
        word_bits,
    )
}

/// As [`split`], converting a small natural by its low word alone only
/// where `quick`: that saves time and costs code. A product that takes more
/// than `written_products` products of words, where there is such a number,
/// calls a routine.
pub(crate) fn split_owned(
    source: Program,
    word_bits: u16,
    widest_bits: u16,
    quick: bool,
    written_products: Option<usize>,
) -> Program {
    bind(
        words_of(&source, word_bits, widest_bits, quick, written_products).unwrap_or(source),
        word_bits,
    )
}

fn bind(mut split: Program, word_bits: u16) -> Program {
    split
        .bind_word(super::WordWidth::new(word_bits))
        .unwrap_or_else(|error| panic!("split for another target: {error}"));
    split
}

fn words_of(
    source: &Program,
    word_bits: u16,
    widest_bits: u16,
    quick: bool,
    written_products: Option<usize>,
) -> Option<Program> {
    let widths = Widths {
        word_bits,
        widest_bits,
    };
    let wide = |class: &Class| widths.pieces(*class) > 1;
    // A list can be of a shape wider than a word while every value put in
    // it is one word.
    let wide_shape = || {
        source
            .shape_ids()
            .any(|shape| source.shaped(shape).iter().any(wide))
    };
    if !source.classes.iter().any(wide) && !source.signature.iter().any(wide) && !wide_shape() {
        return None;
    }
    let declared = declarations(source, widths);
    let mut pass = Split {
        widths,
        quick,
        wide: vec![None; source.values_count()],
        from_word: vec![false; source.values_count()],
        naturals: vec![None; source.values_count()],
        narrowed_only: narrowed_only(source, widths),
        written_products,
        products: RefCell::default(),
        yields: Vec::new(),
        loops: Vec::new(),
        returns: Vec::new(),
    };
    Some(rewrite::rebuild_declared(source, declared, &mut pass))
}

/// How many words a target of `word_bits`, holding numbers of up to
/// `widest_bits` whole, holds each class in.
#[derive(Clone, Copy)]
struct Widths {
    word_bits: u16,
    widest_bits: u16,
}

impl Widths {
    /// One, but for a fixed width wider than the widest held whole: as
    /// many words as it needs.
    fn words(self, class: Class) -> usize {
        if self.is_held_whole(class) {
            1
        } else {
            self.pieces(class)
        }
    }

    /// How many words a number of `class` is made of, held whole or not.
    fn pieces(self, class: Class) -> usize {
        match class {
            Class::Bounded(_) => class
                .width()
                .filter(|&bits| bits > self.word_bits)
                .map_or(1, |bits| usize::from(bits.div_ceil(self.word_bits))),
            _ => 1,
        }
    }

    /// Whether `class` is wider than a word and held whole all the same.
    fn is_held_whole(self, class: Class) -> bool {
        matches!(class, Class::Bounded(_))
            && class
                .width()
                .is_some_and(|bits| bits > self.word_bits && bits <= self.widest_bits)
    }

    /// `classes`, each wide one as its words.
    fn expanded(self, classes: &[Class]) -> Vec<Class> {
        classes
            .iter()
            .flat_map(|&class| match self.words(class) {
                1 => vec![class],
                n => vec![W; n],
            })
            .collect()
    }
}

/// Which values of `source` are read only by conversions to a word or
/// less, each of which reads only a word of what it converts.
fn narrowed_only(source: &Program, widths: Widths) -> Vec<bool> {
    let mut narrowed = vec![0; source.values_count()];
    for body in source.functions().iter().filter_map(super::Function::body) {
        for (op, results) in source.walk_within(body) {
            let &Op::Convert { value } = op else {
                continue;
            };
            let class = source.class(results[0]);
            if class != Class::Natural && widths.pieces(class) == 1 {
                narrowed[value.index()] += 1;
            }
        }
    }
    let uses = source.use_counts();
    uses.iter()
        .zip(narrowed)
        .map(|(&uses, narrowed)| uses == narrowed)
        .collect()
}

struct CallSite {
    function: FunctionId,
    args: Range,
}

struct SplitShape {
    shape: ShapeId,
    starts: Vec<u32>,
}

struct DivisionWords {
    result: usize,
    operands: usize,
    top: TopWord,
}

/// What is known of a dividend's most significant word.
#[derive(Clone, Copy)]
enum TopWord {
    Any,
    /// Below every value the divisor can be, so it is what is left of
    /// itself and its quotient is zero.
    BelowDivisor,
}

struct ShortDivision {
    quotient: Vec<ValueId>,
    remainder: ValueId,
}

struct WordDivision {
    quotient: ValueId,
    remainder: ValueId,
}

/// A divisor as one word, by how much of a word it is known to fit.
enum Divisor {
    HalfWord(ValueId),
    Word(ValueId),
    Wide,
}

/// A sum, a difference or a monus of the words `x` and `y`, word to word,
/// carrying or borrowing. A monus is zero where the right was the larger:
/// every word times one where nothing was left owing.
fn carried(b: &mut Builder, op: Binary, x: &[ValueId], y: &[ValueId]) -> Vec<ValueId> {
    let mut carry = b.constant(W, 0);
    let mut out = Vec::with_capacity(x.len());
    for (&x, &y) in x.iter().zip(y) {
        let CarriedDigit {
            digit: word,
            carry: next,
        } = if op == Binary::Add {
            add_carry(b, x, y, carry)
        } else {
            sub_borrow(b, x, y, carry)
        };
        out.push(word);
        carry = next;
    }
    if op == Binary::Monus {
        let one = b.constant(W, 1);
        let kept = b.binary(Binary::Sub, one, carry);
        out = out
            .into_iter()
            .map(|word| b.binary(Binary::Mul, word, kept))
            .collect();
    }
    out
}

/// Every declaration, with every function's wide parameters and results
/// as their words. The pools are written afresh.
fn declarations(source: &Program, widths: Widths) -> Declarations {
    let mut declared = Declarations::of(source);
    declared.signature.clear();
    declared.parameters.clear();
    for id in source.functions.ids() {
        let function = &mut declared.functions[id];
        let params = source.signature(function.params);
        let names = &source.parameters[function.parameters.range()];
        let (classes, names): (Vec<_>, Vec<_>) = params
            .iter()
            .zip(names)
            .flat_map(|(&class, &name)| {
                let n = widths.words(class);
                let class = if n == 1 { class } else { W };
                std::iter::repeat_n((class, name), n)
            })
            .unzip();
        function.params = append_range(&mut declared.signature, &classes);
        function.parameters = append_range(&mut declared.parameters, &names);
        if let super::Returns::Values(returns) = function.returns {
            let returns = source.signature(returns);
            let returns = widths.expanded(returns);
            function.returns =
                super::Returns::Values(append_range(&mut declared.signature, &returns));
        }
    }
    declared
}

struct Split {
    widths: Widths,
    /// Whether a small natural is converted to and from a wide number by
    /// its lowest word alone, which saves time where code has room for it.
    quick: bool,
    /// The words each wide value of the old program is, least significant
    /// first. The first also stands for it, for whatever copies an
    /// instruction naming it, which is never one reading all of it.
    wide: Vec<Option<Vec<ValueId>>>,
    /// Which wide values were converted from one word, so that every word
    /// of theirs above the first is zero.
    from_word: Vec<bool>,
    /// The natural each number held whole was converted from, so that a
    /// word of it reads the natural's low word rather than all its words.
    naturals: Vec<Option<ValueId>>,
    /// Which values are read only by conversions to a word or less.
    narrowed_only: Vec<bool>,
    /// See [`Tuning::written_products`](crate::targets::Tuning).
    written_products: Option<usize>,
    /// The routine for a product of each number of words that calls one.
    products: RefCell<BTreeMap<usize, FunctionId>>,
    /// The classes each enclosing `if`'s arms yield, innermost last.
    yields: Vec<Vec<Class>>,
    /// The classes each enclosing loop continues and breaks with.
    loops: Vec<(Vec<Class>, Vec<Class>)>,
    /// The classes the function being rebuilt answers.
    returns: Vec<Class>,
}

impl Split {
    const fn word_bits(&self) -> u16 {
        self.widths.word_bits
    }

    /// Say that the old value `old` is the words `words`.
    fn put(&mut self, rebuild: &Rebuild<'_>, old: ValueId, words: Vec<ValueId>) {
        rebuild.stands_for(old, words[0]);
        self.wide[old.index()] = Some(words);
    }

    /// Say that each of `olds`, at `classes`, is what `fresh` holds in turn:
    /// one value, or a wide one's words.
    fn grouped(
        &mut self,
        rebuild: &Rebuild<'_>,
        olds: &[ValueId],
        classes: &[Class],
        fresh: &[ValueId],
    ) {
        let mut at = 0;
        for (&old, &class) in olds.iter().zip(classes) {
            let n = self.widths.words(class);
            if n == 1 {
                rebuild.stands_for(old, fresh[at]);
            } else {
                self.put(rebuild, old, fresh[at..at + n].to_vec());
            }
            at += n;
        }
    }

    /// What stands for each of `olds` where a region opens with `fresh`,
    /// recording each wide one's words.
    fn opened(&mut self, olds: &[ValueId], classes: &[Class], fresh: &[ValueId]) -> Vec<ValueId> {
        let mut at = 0;
        let mut standing = Vec::with_capacity(olds.len());
        for (&old, &class) in olds.iter().zip(classes) {
            let n = self.widths.words(class);
            if n > 1 {
                self.wide[old.index()] = Some(fresh[at..at + n].to_vec());
            }
            standing.push(fresh[at]);
            at += n;
        }
        standing
    }

    /// The old value `old` as `n` words: its own words, or the one value it
    /// is, each padded with zeros or cut to `n`.
    fn words(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        old: ValueId,
        n: usize,
    ) -> Vec<ValueId> {
        let mut words = self.wide[old.index()].clone().unwrap_or_else(|| {
            let value = rebuild.value(old);
            let class = b.class(value);
            if self.widths.is_held_whole(class) {
                return self.taken_apart(b, value);
            }
            let word = if class == W {
                value
            } else {
                b.convert(W, value)
            };
            vec![word]
        });
        words.truncate(n);
        while words.len() < n {
            words.push(b.constant(W, 0));
        }
        words
    }

    /// What `values` become where they go to `classes`: each wide one's
    /// words, and each other as it is, at the class it goes to where that
    /// differs, as a loop's first state is.
    fn crossing(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        values: &[ValueId],
        classes: &[Class],
    ) -> Vec<ValueId> {
        let mut out = Vec::new();
        for (&old, &class) in values.iter().zip(classes) {
            match self.widths.words(class) {
                1 => out.push(self.narrow(rebuild, old)),
                n => out.extend(self.words(rebuild, b, old, n)),
            }
        }
        out
    }

    fn wide(&self, rebuild: &Rebuild<'_>, value: ValueId) -> bool {
        self.widths.words(rebuild.source().class(value)) > 1
    }

    /// That `op` is copied as it stands, which reads a word of each operand.
    fn copied(&self, rebuild: &Rebuild<'_>, op: Op) -> bool {
        let source = rebuild.source();
        assert!(
            matches!(op, Op::Keep { .. }) || !source.operands(&op).any(|v| self.wide(rebuild, v)),
            "a number wider than a word is read as one word, unconverted"
        );
        false
    }

    /// The old value `old`, which goes where one word does. A number wider
    /// than a word gets there only by a conversion, which says which word.
    fn narrow(&self, rebuild: &Rebuild<'_>, old: ValueId) -> ValueId {
        assert!(
            !self.wide(rebuild, old),
            "a number wider than a word goes where one word does, unconverted"
        );
        rebuild.value(old)
    }

    /// A wide value held as a natural, most significant word first. Where
    /// no word is set above the lowest, the lowest word's own natural,
    /// without the products a wider one is put together with.
    fn natural(&self, b: &mut Builder, words: &[ValueId]) -> ValueId {
        let Some((&low, above)) = words
            .split_first()
            .filter(|(_, above)| self.quick && !above.is_empty())
        else {
            return self.natural_of_words(b, words);
        };
        let mut high = b.constant(W, 0);
        for &word in above {
            high = b.binary(Binary::Or, high, word);
        }
        let zero = b.constant(W, 0);
        let small = b.compare(Relation::Equal, high, zero);
        b.if_(
            small,
            &[Class::Natural],
            |b| {
                let n = b.convert(Class::Natural, low);
                b.yield_(&[n]);
            },
            |b| {
                let n = self.natural_of_words(b, words);
                b.yield_(&[n]);
            },
        )[0]
    }

    /// Words put together as a natural, the most significant first.
    fn natural_of_words(&self, b: &mut Builder, words: &[ValueId]) -> ValueId {
        let base = b.natural(&(BigUint::from(1u8) << usize::from(self.word_bits())));
        let (last, rest) = words.split_last().expect("a wide value has words");
        let mut n = b.convert(Class::Natural, *last);
        for &word in rest.iter().rev() {
            n = b.binary(Binary::Mul, n, base);
            let word = b.convert(Class::Natural, word);
            n = b.binary(Binary::Add, n, word);
        }
        n
    }

    /// The low `count` words of a natural. One below a quarter of a word's
    /// range is its lowest word, and the words above it are zero, without
    /// dividing.
    fn natural_words(&self, b: &mut Builder, natural: ValueId, count: usize) -> Vec<ValueId> {
        if count < 2 || !self.quick {
            return self.divided_words(b, natural, count);
        }
        let limit = b.constant(W, 1 << (self.word_bits() - 2));
        let limit = b.convert(Class::Natural, limit);
        let small = b.compare(Relation::Less, natural, limit);
        b.if_(
            small,
            &vec![W; count],
            |b| {
                let mut words = vec![b.convert(W, natural)];
                words.resize_with(count, || b.constant(W, 0));
                b.yield_(&words);
            },
            |b| {
                let words = self.divided_words(b, natural, count);
                b.yield_(&words);
            },
        )
    }

    /// The low `count` words of a natural: each its low word, then the rest
    /// divided by the base, in two divisions by words so each is short.
    fn divided_words(&self, b: &mut Builder, natural: ValueId, count: usize) -> Vec<ValueId> {
        let half = b.constant(W, 1 << (self.word_bits() - 1));
        let half = b.convert(Class::Natural, half);
        let two = b.constant(W, 2);
        let two = b.convert(Class::Natural, two);
        let mut rest = natural;
        let mut words = Vec::with_capacity(count);
        for at in 0..count {
            words.push(b.convert(W, rest));
            if at + 1 < count {
                rest = b.binary(Binary::Div, rest, half);
                rest = b.binary(Binary::Div, rest, two);
            }
        }
        words
    }

    /// Words, as a value of `class`: its words where it is wide, them put
    /// together where it is held whole, and otherwise the lowest, which is
    /// all of it.
    fn result(&self, b: &mut Builder, words: &[ValueId], class: Class) -> Vec<ValueId> {
        if self.widths.is_held_whole(class) {
            return vec![self.put_together(b, words, class)];
        }
        match self.widths.words(class) {
            1 if class == W => vec![words[0]],
            1 => vec![b.convert(class, words[0])],
            n => words[..n].to_vec(),
        }
    }

    /// The words of a number held whole, least significant first. Each is
    /// read at a word's width first, which says that the bits above go.
    fn taken_apart(&self, b: &mut Builder, value: ValueId) -> Vec<ValueId> {
        let class = b.class(value);
        (0..self.widths.pieces(class))
            .map(|at| {
                let by = self.word_bits() * u16::try_from(at).expect("few words");
                let moved = if by == 0 {
                    value
                } else {
                    b.shift(class, Direction::Down, value, by)
                };
                let word = b.convert(Class::fixed(self.word_bits()), moved);
                b.convert(W, word)
            })
            .collect()
    }

    /// `words`, least significant first, as one number of `class`.
    fn put_together(&self, b: &mut Builder, words: &[ValueId], class: Class) -> ValueId {
        let pieces = &words[..self.widths.pieces(class)];
        let mut whole = b.convert(class, pieces[0]);
        for (at, &word) in pieces.iter().enumerate().skip(1) {
            let by = self.word_bits() * u16::try_from(at).expect("few words");
            let word = b.convert(class, word);
            let moved = b.shift(class, Direction::Up, word, by);
            whole = b.binary_at(class, Binary::Or, whole, moved);
        }
        whole
    }

    fn binary(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        op: Binary,
        left: ValueId,
        right: ValueId,
        class: Class,
    ) -> Vec<ValueId> {
        let source = rebuild.source();
        let own = self.widths.words(class);
        let all = own
            .max(self.widths.words(source.class(left)))
            .max(self.widths.words(source.class(right)));
        // A result is known to fit its class, so a sum, a difference and a
        // product need only its words; a monus asks which is larger first.
        let n = if op == Binary::Monus { all } else { own };
        let words = match op {
            Binary::Add | Binary::Sub | Binary::Monus => {
                let x = self.words(rebuild, b, left, n);
                let y = self.words(rebuild, b, right, n);
                carried(b, op, &x, &y)
            }
            Binary::Mul => {
                let x = self.words(rebuild, b, left, n);
                let y = self.words(rebuild, b, right, n);
                self.product(b, &x, &y)
            }
            Binary::Div | Binary::Mod => {
                let x = self.words(rebuild, b, left, all);
                let words = DivisionWords {
                    result: own,
                    operands: all,
                    top: self.top_word(source.class(left), source.class(right), all),
                };
                self.divided(rebuild, b, op, &x, right, words)
            }
            Binary::MulHigh => unreachable!("a high product is of words, never split"),
            Binary::ShiftUp | Binary::ShiftDown => {
                unreachable!("a shift wider than a word is expanded before splitting")
            }
            // Each word of the result is the same words' answer.
            Binary::And | Binary::Or | Binary::Xor => {
                let x = self.words(rebuild, b, left, n);
                let y = self.words(rebuild, b, right, n);
                x.iter()
                    .zip(&y)
                    .map(|(&x, &y)| b.binary(op, x, y))
                    .collect()
            }
        };
        self.result(b, &words, class)
    }

    /// `x` divided by `right`, the quotient or remainder `op` asks, as `own`
    /// words: by short division where the divisor fits half a word, by long
    /// division where it fits a 16-bit word, and otherwise through a natural.
    fn divided(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        op: Binary,
        x: &[ValueId],
        right: ValueId,
        DivisionWords {
            result: own,
            operands: all,
            top,
        }: DivisionWords,
    ) -> Vec<ValueId> {
        let d = match self.divisor(rebuild, b, right) {
            Divisor::HalfWord(d) => (d, true),
            Divisor::Word(d) => (d, false),
            Divisor::Wide => {
                let y = self.words(rebuild, b, right, all);
                if self.past_word(rebuild.source().class(right)) {
                    return self.through_natural(b, op, x, &y, own);
                }
                return self.wide_divided(b, op, x, &y, own);
            }
        };
        let words = x.len();
        if matches!(top, TopWord::BelowDivisor) {
            return self.by_word(b, op, x, d, top);
        }
        let mut high = b.constant(W, 0);
        for &word in &x[1..] {
            high = b.binary(Binary::Or, high, word);
        }
        let zero = b.constant(W, 0);
        let small = b.compare(Relation::Equal, high, zero);
        // Where no word is set above the lowest, the lowest word's own.
        b.if_(
            small,
            &vec![W; words],
            |b| {
                let mut answer = vec![b.binary(op, x[0], d.0)];
                answer.resize_with(words, || b.constant(W, 0));
                b.yield_(&answer);
            },
            |b| {
                let mut answer = self.by_word(b, op, x, d, top);
                answer.resize_with(words, || b.constant(W, 0));
                b.yield_(&answer);
            },
        )
    }

    /// `x` divided by the word `d`, by short division where it fits half a
    /// word and by long division otherwise.
    fn by_word(
        &self,
        b: &mut Builder,
        op: Binary,
        x: &[ValueId],
        (d, half): (ValueId, bool),
        top: TopWord,
    ) -> Vec<ValueId> {
        let ShortDivision {
            quotient,
            remainder: left,
        } = if half {
            self.short(b, x, d)
        } else {
            self.long(b, x, d, top)
        };
        if op == Binary::Div {
            return quotient;
        }
        // What is left fits a word, but by zero it is all of `x`, as a
        // remainder by zero is.
        let zero = b.constant(W, 0);
        let by_zero = b.compare(Relation::Equal, d, zero);
        let one = b.constant(W, 1);
        let by_some = b.binary(Binary::Sub, one, by_zero);
        x.iter()
            .enumerate()
            .map(|(at, &word)| {
                let whole = b.binary(Binary::Mul, word, by_zero);
                if at == 0 {
                    let kept = b.binary(Binary::Mul, left, by_some);
                    b.binary(Binary::Add, kept, whole)
                } else {
                    whole
                }
            })
            .collect()
    }

    /// `x` divided by `y`, both as words: where no word of either is set
    /// above its lowest, the lowest words' own quotient or remainder, by
    /// zero as a word's is, and otherwise through a natural.
    fn wide_divided(
        &self,
        b: &mut Builder,
        op: Binary,
        x: &[ValueId],
        y: &[ValueId],
        own: usize,
    ) -> Vec<ValueId> {
        let mut high = b.constant(W, 0);
        for &word in x[1..].iter().chain(&y[1..]) {
            high = b.binary(Binary::Or, high, word);
        }
        let zero = b.constant(W, 0);
        let small = b.compare(Relation::Equal, high, zero);
        b.if_(
            small,
            &vec![W; own],
            |b| {
                let answer = b.binary(op, x[0], y[0]);
                let mut words = vec![answer];
                words.resize_with(own, || b.constant(W, 0));
                b.yield_(&words);
            },
            |b| {
                let words = self.through_natural(b, op, x, y, own);
                b.yield_(&words);
            },
        )
    }

    fn through_natural(
        &self,
        b: &mut Builder,
        op: Binary,
        x: &[ValueId],
        y: &[ValueId],
        own: usize,
    ) -> Vec<ValueId> {
        let x = self.natural(b, x);
        let y = self.natural(b, y);
        let result = b.binary(op, x, y);
        self.natural_words(b, result, own)
    }

    /// Whether every value of `class` sets a word above its lowest.
    fn past_word(&self, class: Class) -> bool {
        class
            .facts()
            .and_then(|facts| facts.low.checked_shr(self.word_bits().into()))
            .is_some_and(|high| high != 0)
    }

    /// What a number or shaped instruction touching a wide value becomes,
    /// or nothing where none is wide.
    fn rewritten(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> Option<Vec<ValueId>> {
        self.note_from_word(rebuild, op, results);
        if let Op::Convert { value } = op {
            let source = rebuild.source();
            let class = source.class(results[0]);
            if source.class(value) == Class::Natural && self.widths.is_held_whole(class) {
                self.naturals[results[0].index()] = Some(value);
                // Nothing reads all of it, so its words are never made.
                if self.narrowed_only[results[0].index()] {
                    return Some(vec![b.constant(class, 0)]);
                }
            }
            if let Some(natural) = self.naturals[value.index()]
                && self.widths.pieces(class) == 1
                && class != Class::Natural
            {
                return Some(vec![b.convert(class, rebuild.value(natural))]);
            }
        }
        self.numeric(rebuild, b, op, results)
            .or_else(|| self.shaped(rebuild, b, op, results))
    }

    fn note_from_word(&mut self, rebuild: &Rebuild<'_>, op: Op, results: &[ValueId]) {
        if let Op::Convert { value } = op
            && self.wide(rebuild, results[0])
        {
            self.from_word[results[0].index()] =
                rebuild.source().class(value) != Class::Natural && !self.wide(rebuild, value);
        }
    }

    fn top_word(&self, dividend: Class, divisor: Class, words: usize) -> TopWord {
        let below = u16::try_from(words - 1).expect("few words") * self.word_bits();
        let most = dividend.facts().and_then(|facts| facts.high);
        let least = divisor.facts().map(|facts| facts.low);
        match (most, least) {
            (Some(most), Some(least)) if most >> below < least => TopWord::BelowDivisor,
            _ => TopWord::Any,
        }
    }

    fn divisor(&self, rebuild: &Rebuild<'_>, b: &mut Builder, right: ValueId) -> Divisor {
        let word = match &self.wide[right.index()] {
            None => {
                let d = rebuild.value(right);
                if b.class(d) == W { d } else { b.convert(W, d) }
            }
            Some(words) if self.from_word[right.index()] => words[0],
            Some(_) => return Divisor::Wide,
        };
        let bits = rebuild.source().class(right).width();
        if bits.is_some_and(|bits| bits <= self.word_bits() / 2) {
            Divisor::HalfWord(word)
        } else if self.word_bits() <= LONGEST_DIVIDED_BY_BITS {
            Divisor::Word(word)
        } else {
            Divisor::Wide
        }
    }

    /// The words of `x` divided by `d`, which fits half a word, and what is
    /// left: half a word at a time from the top, so each step divides what
    /// is left, below `d`, and the next half word, which together fit a
    /// word. By zero each step answers zero, as a word's quotient does,
    /// and what is left is not the remainder, which the caller makes `x`.
    fn short(&self, b: &mut Builder, x: &[ValueId], d: ValueId) -> ShortDivision {
        let bits = self.word_bits() / 2;
        let base = b.constant(W, 1 << bits);
        let mut left = b.constant(W, 0);
        let mut quotient = vec![left; x.len()];
        for (at, &word) in x.iter().enumerate().rev() {
            let high = b.shift(W, Direction::Down, word, bits);
            let low = b.binary(Binary::Mod, word, base);
            let mut halves = [left; 2];
            for (half, part) in [(1, high), (0, low)] {
                let lifted = b.shift(W, Direction::Up, left, bits);
                let current = b.binary(Binary::Add, lifted, part);
                halves[half] = b.binary(Binary::Div, current, d);
                left = b.binary(Binary::Mod, current, d);
            }
            let upper = b.shift(W, Direction::Up, halves[1], bits);
            quotient[at] = b.binary(Binary::Add, upper, halves[0]);
        }
        ShortDivision {
            quotient,
            remainder: left,
        }
    }

    /// The words of `x` divided by the word `d`, and what is left: the top
    /// word by a word's own division, then a word at a time, each with what
    /// is left above it. By zero the quotient is zero, and what is left is
    /// not the remainder, which the caller makes `x`.
    fn long(&self, b: &mut Builder, x: &[ValueId], d: ValueId, top: TopWord) -> ShortDivision {
        let (&first, below) = x.split_last().expect("a wide value has words");
        let zero = b.constant(W, 0);
        let by_zero = b.compare(Relation::Equal, d, zero);
        let one = b.constant(W, 1);
        let unless_zero = b.binary(Binary::Sub, by_zero, one);
        let (mut quotient, mut left) = match top {
            TopWord::BelowDivisor => (vec![zero], first),
            TopWord::Any => (
                vec![b.binary(Binary::Div, first, d)],
                b.binary(Binary::Mod, first, d),
            ),
        };
        for &word in below.iter().rev() {
            let step = self.long_step(b, [left, word], d);
            quotient.push(b.binary(Binary::And, step.quotient, unless_zero));
            left = step.remainder;
        }
        quotient.reverse();
        ShortDivision {
            quotient,
            remainder: left,
        }
    }

    /// The two words `left` and `word` divided by `d`, where `left` is
    /// below `d`, so that the quotient is a word: a bit at a time from the
    /// top, the quotient's bits taking the places `word` leaves.
    fn long_step(&self, b: &mut Builder, [left, word]: [ValueId; 2], d: ValueId) -> WordDivision {
        let bits = b.constant(W, u64::from(self.word_bits()));
        let stepped = b.loop_(&[left, word, bits], &[W, W], |b, state| {
            let [left, word, bits] = [state[0], state[1], state[2]];
            let zero = b.constant(W, 0);
            let done = b.compare(Relation::Equal, bits, zero);
            b.exit_if(done, |b| b.break_(&[word, left]));
            // Doubling a word carries where the sum wraps to less.
            let moved = b.binary(Binary::Add, word, word);
            let next = b.compare(Relation::Less, moved, word);
            let doubled = b.binary(Binary::Add, left, left);
            let carried = b.compare(Relation::Less, doubled, left);
            let current = b.binary(Binary::Add, doubled, next);
            // A carry is a bit above the word, which `d` is always below.
            let below = b.compare(Relation::Less, current, d);
            let kept = b.compare(Relation::Less, carried, below);
            let one = b.constant(W, 1);
            let bits = b.binary(Binary::Sub, bits, one);
            b.exit_if(kept, |b| b.continue_(&[current, moved, bits]));
            let left = b.binary(Binary::Sub, current, d);
            let word = b.binary(Binary::Add, moved, one);
            b.continue_(&[left, word, bits]);
        });
        WordDivision {
            quotient: stepped[0],
            remainder: stepped[1],
        }
    }

    /// The low `x.len()` words of `x * y`: written where it is needed, or
    /// from one routine for each width where it takes more products of words
    /// than the target writes out.
    fn product(&self, b: &mut Builder, x: &[ValueId], y: &[ValueId]) -> Vec<ValueId> {
        let n = x.len();
        let [x_words, y_words] = [x, y].map(|words| {
            let set = words.iter().rposition(|&v| b.known_number(v) != Some(0));
            set.map_or(0, |last| last + 1)
        });
        let products: usize = (0..x_words).map(|at| y_words.min(n - at)).sum();
        if self.written_products.is_none_or(|most| products <= most) {
            return self.written_product(b, x, y);
        }
        let known = self.products.borrow().get(&n).copied();
        let routine = known.unwrap_or_else(|| {
            let routine =
                b.define_routine("wide.product", &vec![W; 2 * n], &vec![W; n], |b, args| {
                    let product = self.written_product(b, &args[..n], &args[n..]);
                    b.ret(&product);
                });
            self.products.borrow_mut().insert(n, routine);
            routine
        });
        b.call(routine, &[x, y].concat())
    }

    /// The low `x.len()` words of `x * y`, the schoolbook way.
    fn written_product(&self, b: &mut Builder, x: &[ValueId], y: &[ValueId]) -> Vec<ValueId> {
        let n = x.len();
        let zero = b.constant(W, 0);
        let mut out = vec![zero; n];
        for (i, &xi) in x.iter().enumerate() {
            let mut carry = zero;
            for (j, &yj) in y.iter().enumerate().take(n - i) {
                let WideProduct { low, high } = mul_halves(b, xi, yj, self.word_bits());
                let CarriedDigit {
                    digit: sum,
                    carry: carried,
                } = add_carry(b, out[i + j], low, carry);
                out[i + j] = sum;
                carry = b.binary(Binary::Add, high, carried);
            }
        }
        out
    }

    fn compare(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        relation: Relation,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        let source = rebuild.source();
        let n = self
            .widths
            .words(source.class(left))
            .max(self.widths.words(source.class(right)));
        let x = self.words(rebuild, b, left, n);
        let y = self.words(rebuild, b, right, n);
        let mut result = b.constant(W, u64::from(relation == Relation::Equal));
        for (&x, &y) in x.iter().zip(&y) {
            let same = b.compare(Relation::Equal, x, y);
            result = match relation {
                Relation::FloatNotAbove(_) => unreachable!("float operands fit a native word"),
                // Equal where every word is.
                Relation::Equal => b.binary(Binary::Mul, result, same),
                // Less where this word is, or where it is the same and what
                // is below it is: words taken from the least up.
                Relation::Less => {
                    let less = b.compare(Relation::Less, x, y);
                    let below = b.binary(Binary::Mul, same, result);
                    b.binary(Binary::Add, less, below)
                }
            };
        }
        result
    }

    fn shift(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        direction: Direction,
        value: ValueId,
        by: u16,
        class: Class,
    ) -> Vec<ValueId> {
        let bits = self.word_bits();
        let from = self.widths.words(rebuild.source().class(value));
        let own = self.widths.words(class);
        let words = self.words(rebuild, b, value, from);
        let (whole, part) = (usize::from(by / bits), by % bits);
        let word = |b: &mut Builder, at: Option<usize>| {
            at.and_then(|at| words.get(at).copied())
                .unwrap_or_else(|| b.constant(W, 0))
        };
        let out: Vec<_> = (0..own)
            .map(|i| {
                let (near, far) = match direction {
                    Direction::Up => (i.checked_sub(whole), i.checked_sub(whole + 1)),
                    Direction::Down => (Some(i + whole), Some(i + whole + 1)),
                };
                let near = word(b, near);
                if part == 0 {
                    return near;
                }
                let far = word(b, far);
                let (near, far) = match direction {
                    Direction::Up => (
                        b.shift(W, Direction::Up, near, part),
                        b.shift(W, Direction::Down, far, bits - part),
                    ),
                    Direction::Down => (
                        b.shift(W, Direction::Down, near, part),
                        b.shift(W, Direction::Up, far, bits - part),
                    ),
                };
                b.binary(Binary::Add, near, far)
            })
            .collect();
        self.result(b, &out, class)
    }

    fn convert(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        class: Class,
    ) -> Vec<ValueId> {
        let from = rebuild.source().class(value);
        let own = self.widths.pieces(class);
        if class == Class::Natural {
            let n = self.widths.pieces(from);
            let words = self.words(rebuild, b, value, n);
            return vec![self.natural(b, &words)];
        }
        let mut words = if from == Class::Natural {
            self.natural_words(b, rebuild.value(value), own)
        } else {
            self.words(rebuild, b, value, own)
        };
        // Read at a narrower width, a number is what that width holds of
        // it: the top word keeps only the bits the class has.
        if own > 1
            && let Some(bits) = class.width()
        {
            let top_bits = bits - u16::try_from(own - 1).expect("few words") * self.word_bits();
            if top_bits < self.word_bits() {
                let mask = b.constant(W, (1 << top_bits) - 1);
                words[own - 1] = b.binary(Binary::And, words[own - 1], mask);
            }
        }
        self.result(b, &words, class)
    }

    /// `shape` with each wide leaf as its words, and where each old leaf
    /// begins in it; nothing where no leaf is wide.
    fn shape(&self, b: &mut Builder, source: &Program, shape: ShapeId) -> Option<SplitShape> {
        let classes = source.shaped(shape);
        if classes.iter().all(|&class| self.widths.words(class) == 1) {
            return None;
        }
        let mut starts = Vec::with_capacity(classes.len());
        let mut at = 0u32;
        for &class in classes {
            starts.push(at);
            at += u32::try_from(self.widths.words(class)).expect("few words");
        }
        Some(SplitShape {
            shape: b.shape(&self.widths.expanded(classes)),
            starts,
        })
    }

    /// A field of an object or element of `shape` as `read` answers each
    /// leaf of its split shape: one value, or a wide one's words.
    fn field(
        &self,
        class: Class,
        index: u32,
        starts: &[u32],
        mut read: impl FnMut(Class, u32) -> ValueId,
    ) -> Vec<ValueId> {
        let start = starts[usize::try_from(index).expect("an index fits")];
        match self.widths.words(class) {
            1 => vec![read(class, start)],
            n => (start..).take(n).map(|at| read(W, at)).collect(),
        }
    }

    /// The fields passed to an object or element of `shape`, each wide one
    /// as its words.
    fn fields(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        fields: &[ValueId],
        shape: ShapeId,
    ) -> Vec<ValueId> {
        let classes = rebuild.source().shaped(shape).to_vec();
        self.crossing(rebuild, b, fields, &classes)
    }

    /// A known object with each wide leaf, and each in what it names, as
    /// its words, least significant first; nothing where none is wide.
    fn known(
        &self,
        b: &mut Builder,
        source: &Program,
        id: super::KnownId,
    ) -> Option<super::KnownId> {
        let known = source.known(id);
        let split = self.shape(b, source, known.shape);
        let mut changed = split.is_some();
        let classes = source.shaped(known.shape);
        let mut leaves = Vec::with_capacity(known.leaves.len());
        for (at, leaf) in known.leaves.iter().enumerate() {
            let class = classes[at % classes.len()];
            match leaf {
                super::KnownLeaf::Object(object) => match self.known(b, source, object) {
                    Some(object) => {
                        changed = true;
                        leaves.push(super::KnownLeaf::Object(object));
                    }
                    None => leaves.push(super::KnownLeaf::Object(object)),
                },
                super::KnownLeaf::Number(value) if self.widths.words(class) > 1 => {
                    for word in 0..self.widths.words(class) {
                        let shift = u32::from(self.word_bits()) * u32::try_from(word).expect("few");
                        let piece = value.checked_shr(shift).unwrap_or(0)
                            & (u64::MAX >> (64 - self.word_bits()));
                        leaves.push(super::KnownLeaf::Number(piece));
                    }
                }
                leaf => leaves.push(leaf),
            }
        }
        changed.then(|| {
            b.known_object(super::Known {
                tag: known.tag,
                shape: split.map_or(known.shape, |split| split.shape),
                count: known.count,
                leaves: super::KnownLeaves::new(leaves),
            })
        })
    }

    /// An instruction holding a shape with a wide leaf, written with its
    /// split shape: what it answers, or nothing where no leaf is wide.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per instruction holding a shape"
    )]
    fn shaped(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> Option<Vec<ValueId>> {
        let source = rebuild.source();
        let v = |old| self.narrow(rebuild, old);
        let split = |b: &mut Builder, shape| self.shape(b, source, shape);
        Some(match op {
            Op::Cell { tag, fields, shape } => {
                let split = split(b, shape)?.shape;
                let fields = self.fields(rebuild, b, source.values(fields), shape);
                vec![b.cell(rebuild.object_type(results[0]), tag, split, &fields)]
            }
            Op::CellField { cell, index, shape } => {
                let SplitShape {
                    shape: split,
                    starts,
                } = split(b, shape)?;
                let cell = v(cell);
                let class = leaf_class(source, shape, index, results[0]);
                self.field(class, index, &starts, |bounded, at| {
                    b.cell_field(bounded, split, cell, at)
                })
            }
            Op::BufferField {
                buffer,
                start,
                index,
                shape,
            } => {
                let SplitShape {
                    shape: split,
                    starts,
                } = split(b, shape)?;
                let at_buffer = BufferPosition::new(v(buffer), v(start));
                let class = leaf_class(source, shape, index, results[0]);
                self.field(class, index, &starts, |bounded, at| {
                    b.buffer_field(bounded, split, at_buffer, at)
                })
            }
            Op::BufferPush { operands, shape } => {
                let split = split(b, shape)?.shape;
                let operands = source.values(operands);
                let (sequence, fields) = operands.split_at(3);
                let fields = self.fields(rebuild, b, fields, shape);
                b.buffer_push(
                    BufferSlice::new(v(sequence[0]), v(sequence[1]), v(sequence[2])),
                    split,
                    &fields,
                )
                .to_vec()
            }
            Op::BufferAppend { operands, shape } => {
                let split = split(b, shape)?.shape;
                let operands = source.values(operands);
                let (sequence, fields) = operands.split_at(3);
                let fields = self.fields(rebuild, b, fields, shape);
                b.buffer_append(
                    BufferSlice::new(v(sequence[0]), v(sequence[1]), v(sequence[2])),
                    split,
                    &fields,
                )
                .to_vec()
            }
            Op::BufferReplace { operands, shape } => {
                let split = split(b, shape)?.shape;
                let operands = source.values(operands);
                let (sequence, fields) = operands.split_at(4);
                let fields = self.fields(rebuild, b, fields, shape);
                b.buffer_replace(
                    BufferSlice::new(v(sequence[0]), v(sequence[1]), v(sequence[2])),
                    v(sequence[3]),
                    split,
                    &fields,
                )
                .to_vec()
            }
            Op::BufferMove { operands, shape } => {
                let split = split(b, shape)?.shape;
                let o = rebuild.args(operands);
                b.buffer_move(
                    BufferSlice::new(o[0], o[1], o[2]),
                    BufferMove::new(o[3], o[4], o[5]),
                    split,
                )
                .to_vec()
            }
            Op::BufferEmpty { shape } => {
                let split = split(b, shape)?.shape;
                vec![b.buffer_empty(rebuild.object_type(results[0]), split)]
            }
            Op::Known(id) => {
                let class = source.class(results[0]);
                let split = self.known(b, source, id)?;
                vec![b.push_known(split, class)]
            }
            Op::BufferPrepend { operands, shape } | Op::BufferExtend { operands, shape } => {
                let split = split(b, shape)?.shape;
                let o = rebuild.args(operands);
                let first = BufferSlice::new(o[0], o[1], o[2]);
                let then = BufferSlice::new(o[3], o[4], o[5]);
                let returned = if matches!(op, Op::BufferPrepend { .. }) {
                    b.buffer_prepend(first, then, split)
                } else {
                    b.buffer_extend(first, then, split)
                };
                returned.to_vec()
            }
            Op::BufferReserve { operands, shape } => {
                let split = split(b, shape)?.shape;
                let o = rebuild.args(operands);
                b.buffer_reserve(BufferSlice::new(o[0], o[1], o[2]), o[3], split)
                    .to_vec()
            }
            Op::BufferConcat {
                operands,
                shape,
                format,
            } => {
                let shape = split(b, shape)?.shape;
                let operands = rebuild.args(operands);
                let parts: Vec<_> = operands
                    .as_chunks::<3>()
                    .0
                    .iter()
                    .map(|part| BufferSlice::read(part))
                    .collect();
                vec![b.buffer_concat(&parts, shape, format)]
            }
            Op::BufferRepeat { operands, shape } => {
                let split = split(b, shape)?.shape;
                let operands = source.values(operands);
                let fields = self.fields(rebuild, b, &operands[1..], shape);
                let ty = rebuild.object_type(results[0]);
                vec![b.buffer_repeat(ty, v(operands[0]), &fields, split)]
            }
            Op::BufferRoom { count, shape } => {
                let split = split(b, shape)?.shape;
                vec![b.buffer_room(rebuild.object_type(results[0]), v(count), split)]
            }
            Op::BufferAt {
                buffer,
                start,
                shape,
            } => {
                let split = split(b, shape)?.shape;
                vec![b.buffer_at(BufferPosition::new(v(buffer), v(start)), split)]
            }
            Op::BufferDifference { operands, shape } => {
                let split = split(b, shape)?.shape;
                let o = rebuild.args(operands);
                let runs = [
                    BufferSlice::new(o[0], o[1], o[2]),
                    BufferSlice::new(o[3], o[4], o[5]),
                ];
                vec![b.buffer_difference(runs, split)]
            }
            _ => return None,
        })
    }

    /// A constant as `n` words.
    fn constant(&self, b: &mut Builder, value: u64, n: usize) -> Vec<ValueId> {
        let bits = self.word_bits();
        (0..n)
            .map(|at| {
                let shift = u32::from(bits) * u32::try_from(at).expect("few words");
                let word = value.checked_shr(shift).unwrap_or(0);
                b.constant(W, word & (u64::MAX >> (64 - bits)))
            })
            .collect()
    }

    /// A number instruction reading or writing a wide value, a word at a
    /// time: what it answers, or nothing where none is wide.
    fn numeric(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> Option<Vec<ValueId>> {
        let source = rebuild.source();
        let result_class = results.first().map(|&result| source.class(result));
        let wide_result = results.iter().any(|&result| self.wide(rebuild, result));
        Some(match op {
            Op::Constant { value } if wide_result => {
                let n = self.widths.words(source.class(results[0]));
                self.constant(b, value, n)
            }
            Op::Convert { value }
                if wide_result
                    || self.wide(rebuild, value)
                    || self.converts_held_natural(source.class(value), result_class) =>
            {
                let class = result_class.expect("a conversion must have a result class");
                self.convert(rebuild, b, value, class)
            }
            Op::Binary { op, left, right }
                if wide_result || self.wide(rebuild, left) || self.wide(rebuild, right) =>
            {
                let class = result_class.expect("arithmetic must have a result class");
                self.binary(rebuild, b, op, left, right, class)
            }
            Op::Compare {
                relation,
                left,
                right,
            } if self.wide(rebuild, left) || self.wide(rebuild, right) => {
                vec![self.compare(rebuild, b, relation, left, right)]
            }
            Op::Shift {
                direction,
                value,
                by,
            } if wide_result || self.wide(rebuild, value) => {
                let class = result_class.expect("a shift must have a result class");
                self.shift(rebuild, b, direction, value, by, class)
            }
            _ => return None,
        })
    }

    /// Whether a conversion is between a natural and a number held whole
    /// wider than a word, which a natural's runtime cannot read or answer.
    fn converts_held_natural(&self, from: Class, to: Option<Class>) -> bool {
        let to = to.expect("a conversion must have a result class");
        match (from, to) {
            (Class::Natural, other) | (other, Class::Natural) => self.widths.is_held_whole(other),
            _ => false,
        }
    }

    /// Whether a call is rebuilt in words: every call to a defined
    /// function, and a call to a routine passed or answering something
    /// wider than a word. A call to a routine with nothing that wide is left
    /// as it stands.
    fn splits_call(
        &self,
        rebuild: &Rebuild<'_>,
        CallSite { function, args }: CallSite,
        results: &[ValueId],
    ) -> bool {
        let source = rebuild.source();
        source.function(function).external().is_none()
            || results.iter().any(|&result| self.wide(rebuild, result))
            || source.values(args).iter().any(|&v| self.wide(rebuild, v))
    }

    fn call(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        CallSite { function, args }: CallSite,
        results: &[ValueId],
    ) {
        let source = rebuild.source();
        let declared = source.function(function);
        let params = source.signature(declared.params).to_vec();
        let args = self.crossing(rebuild, b, source.values(args), &params);
        let returned = b.call(function, &args);
        let classes = declared.returns.classes();
        let classes = source.signature(classes).to_vec();
        self.grouped(rebuild, results, &classes, &returned);
    }

    fn if_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        [then_region, else_region]: [super::RegionId; 2],
        results: &[ValueId],
    ) {
        let classes = rebuild.classes(results);
        self.yields.push(classes.clone());
        let expanded = self.widths.expanded(&classes);
        let condition = self.narrow(rebuild, condition);
        let returned = {
            let pass = RefCell::new(&mut *self);
            b.if_(
                condition,
                &expanded,
                |b| rebuild.region(b, then_region, &[], &mut **pass.borrow_mut()),
                |b| rebuild.region(b, else_region, &[], &mut **pass.borrow_mut()),
            )
        };
        self.yields.pop();
        self.grouped(rebuild, results, &classes, &returned);
    }

    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: super::RegionId,
        results: &[ValueId],
    ) {
        let source = rebuild.source();
        let olds = source.values(source.region(body).params).to_vec();
        let state: Vec<_> = olds.iter().map(|&param| source.class(param)).collect();
        let mut start = Vec::new();
        let mut carried = Vec::new();
        for (&value, &class) in source.values(initial).iter().zip(&state) {
            match self.widths.words(class) {
                // A loop iterates at the classes it was written with.
                1 => {
                    let value = self.narrow(rebuild, value);
                    start.push(if b.class(value) == class {
                        value
                    } else {
                        b.convert(class, value)
                    });
                    carried.push(class);
                }
                n => {
                    let words = self.words(rebuild, b, value, n);
                    carried.extend(words.iter().map(|&word| b.class(word)));
                    start.extend(words);
                }
            }
        }
        let classes = rebuild.classes(results);
        self.loops.push((state.clone(), classes.clone()));
        let returned = b.loop_carrying(
            &carried,
            &start,
            &self.widths.expanded(&classes),
            |b, params| {
                let standing = self.opened(&olds, &state, params);
                rebuild.region(b, body, &standing, self);
            },
        );
        self.loops.pop();
        self.grouped(rebuild, results, &classes, &returned);
    }
}

impl rewrite::Pass for Split {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let source = rebuild.source();
        let wide_result = results.iter().any(|&result| self.wide(rebuild, result));
        let fresh = match op {
            // Every region is walked here, so each exit knows where it goes.
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.if_(rebuild, b, condition, [then_region, else_region], results);
                return true;
            }
            Op::Loop { initial, body } => {
                self.loop_(rebuild, b, initial, body, results);
                return true;
            }
            Op::Call { function, args, .. }
                if self.splits_call(rebuild, CallSite { function, args }, results) =>
            {
                self.call(rebuild, b, CallSite { function, args }, results);
                return true;
            }
            Op::Load { .. }
            | Op::Store { .. }
            | Op::Float { .. }
            | Op::Count { .. }
            | Op::Truncate { .. } => {
                assert!(
                    !wide_result && !source.operands(&op).any(|v| self.wide(rebuild, v)),
                    "nothing wider than a word is loaded, stored, computed as a float or counted"
                );
                return false;
            }
            _ => match self.rewritten(rebuild, b, op, results) {
                Some(fresh) => fresh,
                None => return self.copied(rebuild, op),
            },
        };
        let classes = rebuild.classes(results);
        self.grouped(rebuild, results, &classes, &fresh);
        true
    }

    fn enter(
        &mut self,
        rebuild: &Rebuild<'_>,
        _b: &mut Builder,
        function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        let source = rebuild.source();
        let declared = source.function(function);
        let body = declared.body().expect("a function entered has a body");
        let olds = source.values(source.region(body).params).to_vec();
        let classes = source.signature(declared.params).to_vec();
        self.returns = source.signature(declared.returns.classes()).to_vec();
        self.yields.clear();
        self.loops.clear();
        self.opened(&olds, &classes, params)
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let classes = match terminator.exit {
            Exit::Return => self.returns.clone(),
            Exit::TailCall(function) => {
                let source = rebuild.source();
                source.signature(source.function(function).params).to_vec()
            }
            Exit::Yield => self.yields.last().cloned().unwrap_or_default(),
            Exit::Continue => self
                .loops
                .last()
                .map(|(state, _)| state.clone())
                .unwrap_or_default(),
            Exit::Break => self
                .loops
                .last()
                .map(|(_, out)| out.clone())
                .unwrap_or_default(),
        };
        let values = rebuild.source().values(terminator.values).to_vec();
        let values = self.crossing(rebuild, b, &values, &classes);
        b.leave_as(terminator, &values);
        true
    }
}

/// The class a read of leaf `index` of `shape` returns: the shape's, or the
/// type of the cell or buffer `result` is.
fn leaf_class(source: &Program, shape: ShapeId, index: u32, result: ValueId) -> Class {
    let class = source.shaped(shape)[usize::try_from(index).expect("an index fits")];
    if class.is_object() {
        source.class(result)
    } else {
        class
    }
}
