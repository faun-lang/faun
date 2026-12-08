//! Runtime support for immutable algebraic cells.
//!
//! A cell shares the natural runtime's allocation header and heap: total
//! bytes and reference count, then its constructor tag where a natural keeps
//! its digit count, and where its fields' descriptor lies, as [`Header`]
//! says. The fields follow, laid out as [`super::packing`] says. The
//! generic release reads the descriptor, so it walks only the fields
//! holding a claim and needs no code per shape.
//! Scalars need no action; naturals, cells and sequence buffers release
//! through their respective helpers.

use super::natural::{Counting, Helper, Library as NaturalLibrary};
use super::packing::{BUFFER, CELL, HeldKinds, NATURAL};
use super::{Binary, Builder, Class, FunctionId, Offset, Program, Relation, ValueId, Width};

/// The words of a cell between its count and its fields: its tag, then
/// how many bytes into the program's cell descriptors its own lies, zero
/// where no field holds a claim. Each takes half a word where every tag
/// and distance of the program fits one, so the two share a word, and a
/// word of its own otherwise.
#[derive(Clone, Copy, Debug)]
pub(super) struct Header {
    word_bits: u16,
    part: Width,
}

impl Header {
    /// The header of a program whose greatest tag or descriptor distance
    /// is `most`.
    pub(super) const fn of(word_bits: u16, most: u64) -> Self {
        let half = match word_bits {
            64 => Width::Bits32,
            32 => Width::Bits16,
            _ => Width::Byte,
        };
        let fits = most >> (word_bits / 2) == 0;
        Self {
            word_bits,
            part: if fits { half } else { Width::Word },
        }
    }

    pub(super) const fn word_bits(self) -> u16 {
        self.word_bits
    }

    fn word_bytes(self) -> u64 {
        u64::from(self.word_bits / 8)
    }

    fn part_bytes(self) -> u64 {
        u64::from(self.part.bytes(self.word_bits))
    }

    fn at(bytes: u64) -> Offset {
        Offset::Bytes(i32::try_from(bytes).expect("a header is a few words"))
    }

    /// Where a cell's fields begin, in bytes from its start.
    pub(super) fn fields(self) -> u64 {
        2 * self.word_bytes() + 2 * self.part_bytes()
    }

    pub(super) fn tag(self, b: &mut Builder<'_>, object: ValueId) -> ValueId {
        b.load(self.part, object, Self::at(2 * self.word_bytes()))
    }

    fn descriptor(self, b: &mut Builder<'_>, object: ValueId) -> ValueId {
        let at = Self::at(2 * self.word_bytes() + self.part_bytes());
        b.load(self.part, object, at)
    }

    /// Store a cell's tag and its descriptor's distance: in one word where
    /// they share it.
    pub(super) fn store(self, b: &mut Builder<'_>, object: ValueId, tag: u32, descriptor: u64) {
        let tag_at = 2 * self.word_bytes();
        if self.part == Width::Word {
            let tag = number(b, u64::from(tag));
            b.store(Width::Word, object, Self::at(tag_at), tag);
            let descriptor = number(b, descriptor);
            let at = Self::at(tag_at + self.part_bytes());
            b.store(Width::Word, object, at, descriptor);
        } else {
            let both = number(b, u64::from(tag) | descriptor << (self.word_bits / 2));
            b.store(Width::Word, object, Self::at(tag_at), both);
        }
    }

    /// The bytes of a cell laid out before the program runs, from its
    /// start to its fields. It is immortal: nothing counts claims to it or
    /// frees it, so it names no descriptor.
    pub(super) fn known(self, tag: u32) -> Vec<u8> {
        let word = usize::from(self.word_bits / 8);
        let immortal = u64::MAX >> (64 - self.word_bits);
        let mut bytes: Vec<u8> = [0, immortal, u64::from(tag)]
            .iter()
            .flat_map(|value| value.to_le_bytes()[..word].to_vec())
            .collect();
        bytes.resize(usize::try_from(self.fields()).expect("a few words"), 0);
        bytes
    }
}

/// What the generic release reads to find a cell's descriptor.
#[derive(Clone, Copy)]
pub(super) struct Descriptors {
    pub header: Header,
    /// Every cell shape's descriptor, end to end.
    pub data: super::DataId,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Library {
    pub release: FunctionId,
    pub allocate: FunctionId,
}

const A: Class = Class::Address;
const W: Class = Class::Word;

/// What takes and gives up a claim of each kind, for walking what an object
/// holds.
#[derive(Clone, Copy)]
pub(super) struct Claims {
    pub word_bits: u16,
    pub retain: FunctionId,
    pub naturals: FunctionId,
    pub cells: FunctionId,
    /// Only a program holding sequences has buffers to release.
    pub buffers: Option<FunctionId>,
    /// How a claim is counted where it is taken or given up, where it is.
    pub counting: Option<Counting>,
    pub held: HeldKinds,
}

impl Claims {
    /// Give up a claim of `kind`, known before the program runs.
    pub(super) fn release(self, b: &mut Builder<'_>, kind: u64, value: ValueId) {
        let function = match kind {
            NATURAL => {
                let small = Self::small(b, value);
                b.unless(small, |b| {
                    // A handle names its object one past it.
                    let claim = b.convert(W, value);
                    let one = number(b, 1);
                    let at = b.binary(Binary::Sub, claim, one);
                    let at = b.convert(A, at);
                    self.give(b, at, self.naturals);
                });
                return;
            }
            CELL => self.cells,
            BUFFER => self
                .buffers
                .expect("a buffer is released only where there are any"),
            _ => return,
        };
        let value = b.convert(A, value);
        self.give(b, value, function);
    }

    /// Give up a claim to the object at `at`, which `last` gives up where
    /// it may be the last.
    fn give(self, b: &mut Builder<'_>, at: ValueId, last: FunctionId) {
        match self.counting {
            Some(counting) => counting.give(b, at, last),
            None => {
                b.call(last, &[at]);
            }
        }
    }

    /// Give up a claim of a kind read while the program runs, which a
    /// descriptor lists and so is never a scalar's.
    pub(super) fn release_by_kind(self, b: &mut Builder<'_>, kind: ValueId, value: ValueId) {
        let kinds: Vec<u64> = self.held.iter().collect();
        self.choose(b, kind, value, &kinds);
    }

    fn choose(self, b: &mut Builder<'_>, kind: ValueId, value: ValueId, kinds: &[u64]) {
        let Some((&expected, rest)) = kinds.split_first() else {
            return;
        };
        if rest.is_empty() {
            self.release(b, expected, value);
            return;
        }
        let tag = number(b, expected);
        let this = b.compare(Relation::Equal, kind, tag);
        b.if_(
            this,
            &[],
            |b| {
                self.release(b, expected, value);
                b.yield_(&[]);
            },
            |b| {
                self.choose(b, kind, value, rest);
                b.yield_(&[]);
            },
        );
    }

    /// Take another claim to what a leaf of `kind` holds, known or read
    /// while the program runs: none for an immediate natural.
    pub(super) fn claim(self, b: &mut Builder<'_>, kind: ValueId, value: ValueId) {
        let natural = number(b, NATURAL);
        let is_natural = b.compare(Relation::Equal, kind, natural);
        let immediate = b.both(is_natural, |b| Self::small(b, value));
        b.unless(immediate, |b| {
            // A natural's handle names its object one past it; any
            // other claim is the object's address itself.
            let claim = b.convert(W, value);
            let at = b.binary(Binary::Sub, claim, is_natural);
            let at = b.convert(A, at);
            match self.counting {
                Some(counting) => counting.take(b, at, self.retain),
                None => {
                    b.call(self.retain, &[at]);
                }
            }
        });
    }

    /// One where a word holds an immediate natural rather than a handle:
    /// where its lowest bit is clear, which a handle's is not.
    fn small(b: &mut Builder<'_>, value: ValueId) -> ValueId {
        let claim = b.convert(Class::Word, value);
        let bit = b.convert(Class::fixed(1), claim);
        let zero = number(b, 0);
        b.compare(Relation::Equal, bit, zero)
    }

    /// Do `each` for every claim the descriptor at `descriptor` lists, of
    /// the object or element whose leaves begin at `at`: with the claim's
    /// kind and what the leaf holds.
    pub(super) fn each(
        self,
        b: &mut Builder<'_>,
        descriptor: ValueId,
        at: ValueId,
        each: &mut dyn FnMut(&mut Builder<'_>, ValueId, ValueId),
    ) {
        let bytes = u64::from(self.word_bits / 8);
        let count = b.load(Width::Word, descriptor, Offset::Words(0));
        let zero = number(b, 0);
        b.loop_(&[zero], &[], |b, state| {
            let claim = state[0];
            let done = b.compare(Relation::Equal, claim, count);
            b.exit_if(done, |b| b.break_(&[]));
            let two = number(b, 2);
            let pair = b.binary(Binary::Mul, claim, two);
            let entry = offset(b, descriptor, pair, bytes);
            let leaf = b.load(Width::Word, entry, Offset::Words(1));
            let kind = b.load(Width::Word, entry, Offset::Words(2));
            let place = byte_offset(b, at, leaf);
            let value = b.load(Width::Word, place, Offset::Words(0));
            each(b, kind, value);
            let one = number(b, 1);
            let next = b.binary(Binary::Add, claim, one);
            b.continue_(&[next]);
        });
    }
}

/// Append the cell routines. `buffers` releases a sequence buffer held in a
/// field, and may be declared but not yet defined.
pub(super) fn append(
    program: &mut Program,
    naturals: &NaturalLibrary,
    buffers: Option<FunctionId>,
    word_bits: u16,
    held: HeldKinds,
    claimed: Release<'_>,
) -> Library {
    let release = program.declare("cell.release", &[A], &[]);
    let library = Library {
        release,
        allocate: naturals.require(Helper::Allocate),
    };
    let claims = Claims {
        word_bits,
        retain: naturals.retain,
        naturals: naturals.release,
        cells: release,
        buffers,
        counting: naturals.counting,
        held,
    };
    let block = naturals.release;
    match claimed {
        Release::Described(descriptors) if !held.is_empty() => {
            define_release(program, library, block, claims, descriptors);
        }
        Release::Described(Descriptors { header, .. }) => {
            let fixed = Fixed {
                header,
                fields: &[],
            };
            define_fixed_release(program, library, block, claims, fixed);
        }
        Release::Fixed(Fixed { header, fields }) => {
            let fields = if held.is_empty() { &[] } else { fields };
            define_fixed_release(program, library, block, claims, Fixed { header, fields });
        }
    }
    library
}

/// How the generic release finds the claims a cell holds.
#[derive(Clone, Copy)]
pub(super) enum Release<'a> {
    Fixed(Fixed<'a>),
    /// Each cell names its descriptor.
    Described(Descriptors),
}

/// Every cell the program allocates holds claims at the same offsets,
/// each with its kind.
#[derive(Clone, Copy)]
pub(super) struct Fixed<'a> {
    pub header: Header,
    pub fields: &'a [(u64, u64)],
}

pub(super) fn number(b: &mut Builder<'_>, value: u64) -> ValueId {
    b.constant(W, value)
}

/// The address `words` words past `object`, the count evaluated while the
/// program runs.
pub(super) fn offset(b: &mut Builder<'_>, object: ValueId, words: ValueId, bytes: u64) -> ValueId {
    let bytes = number(b, bytes);
    let distance = b.binary(Binary::Mul, words, bytes);
    byte_offset(b, object, distance)
}

/// The address `bytes` bytes past `object`.
pub(super) fn byte_offset(b: &mut Builder<'_>, object: ValueId, bytes: ValueId) -> ValueId {
    let base = b.convert(W, object);
    let address = b.binary(Binary::Add, base, bytes);
    b.convert(A, address)
}

/// Region cells never enter this destructor. If all ordinary allocated
/// cells have the same owned fields, only those offsets need visiting.
/// Static nullary cells never take the last-claim branch.
fn define_fixed_release(
    p: &mut Program,
    library: Library,
    block: FunctionId,
    claims: Claims,
    Fixed { header, fields }: Fixed<'_>,
) {
    p.define(library.release, |b, args| {
        let object = args[0];
        if fields.is_empty() {
            b.call(block, &[object]);
            b.ret(&[]);
            return;
        }
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = number(b, 1);
        let last = b.compare(Relation::Equal, refs, one);
        b.when(last, |b| {
            for &(offset, kind) in fields {
                let at = header.fields() + offset;
                let value = b.load(
                    Width::Word,
                    object,
                    Offset::Bytes(i32::try_from(at).expect("checked object layout")),
                );
                claims.release(b, kind, value);
            }
        });
        b.call(block, &[object]);
        b.ret(&[]);
    });
}

/// Where the last claim goes, every field the descriptor lists gives up
/// what it holds, then the block goes.
fn define_release(
    program: &mut Program,
    library: Library,
    block: FunctionId,
    claims: Claims,
    Descriptors { header, data }: Descriptors,
) {
    program.define(library.release, |b, args| {
        let object = args[0];
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = number(b, 1);
        let last = b.compare(Relation::Equal, refs, one);
        b.when(last, |b| {
            let distance = header.descriptor(b, object);
            let zero = number(b, 0);
            let none = b.compare(Relation::Equal, distance, zero);
            b.unless(none, |b| {
                let descriptors = b.address_of(data);
                let descriptor = byte_offset(b, descriptors, distance);
                let fields = number(b, header.fields());
                let fields = byte_offset(b, object, fields);
                claims.each(b, descriptor, fields, &mut |b, kind, value| {
                    claims.release_by_kind(b, kind, value);
                });
            });
        });
        b.call(block, &[object]);
        b.ret(&[]);
    });
}

#[cfg(test)]
mod tests {
    use super::Header;

    #[test]
    fn header_is_three_words_where_tags_and_distances_fit_half_a_word() {
        let cases = [
            (64, 5, 24),
            (64, u64::from(u32::MAX), 24),
            (64, 1 << 32, 32),
            (32, 65_535, 12),
            (32, 65_536, 16),
            (16, 255, 6),
            (16, 256, 8),
        ];
        for (word_bits, most, fields) in cases {
            assert_eq!(Header::of(word_bits, most).fields(), fields);
        }
    }
}
