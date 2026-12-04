//! Objects known whole before the program runs, laid out in the image.
//!
//! Every [`Op::Known`] a program holds, and every object one names, is laid
//! out end to end in one writable datum, the arena, exactly as the runtime
//! would have built it: a cell as its header and packed fields, a buffer as
//! its header and elements, a natural too wide to be held in place as its
//! digits. Each is immortal, so nothing counts claims to it, writes it or
//! frees it, and a copy of one is made the way a copy of anything shared
//! is.
//!
//! An object holding another holds its address, which no target knows
//! before the program is loaded: one is loaded wherever its loader puts it.
//! So the arena holds each such address as how far into the arena it lies,
//! and a table in the data lists where each one is held. The entry adds the
//! arena's address to each before anything else runs: a loop over the
//! table, and nothing at all where no object holds another.

use std::collections::HashMap;

use num_bigint::BigUint;

use super::natural;
use super::packing::Packed;
use super::{
    Binary, Builder, Class, DataId, Known, KnownId, KnownLeaf, Offset, Op, Program, Relation,
    ValueId, Width,
};

/// Where the known objects lie, and what the entry patches.
#[derive(Default)]
pub(super) struct Statics {
    arena: Option<DataId>,
    /// Where each object lies, in bytes into the arena.
    offsets: HashMap<KnownId, u64>,
    /// The table of places holding an address, each `entry` wide, and how
    /// many there are.
    table: Option<(DataId, Width, u64)>,
}

impl Statics {
    /// Every known object `source` holds, laid out in `output`.
    pub(super) fn lay_out(
        source: &Program,
        output: &mut Program,
        packed: &[Packed],
        word_bits: u16,
    ) -> Result<Self, String> {
        let (order, mut offsets) = reached(source);
        if order.is_empty() {
            return Ok(Self::default());
        }
        let word = u64::from(word_bits / 8);
        let mut laying = Laying {
            source,
            packed,
            word_bits,
            word,
            bytes: Vec::new(),
            places: Vec::new(),
            naturals: HashMap::new(),
        };
        // Where each lies first, since one may name any other.
        let mut end = 0u64;
        for &id in &order {
            offsets.insert(id, end);
            end += laying.size(source.known(id));
        }
        laying.bytes = vec![0; usize::try_from(end).expect("an arena fits the host")];
        for &id in &order {
            let at = offsets[&id];
            laying.object(source.known(id), at, &offsets);
        }
        let Laying { bytes, places, .. } = laying;
        if u32::try_from(bytes.len()).is_err() {
            return Err("the known objects do not fit the target".into());
        }
        // The arena starts on a word, as every object in it does.
        let globals = output.globals().len();
        let padding = globals.next_multiple_of(usize::try_from(word).expect("few")) - globals;
        if padding != 0 {
            output.global(&vec![0; padding]);
        }
        let arena = output.global(&bytes);
        let table = (!places.is_empty()).then(|| table(output, &places, word_bits));
        Ok(Self {
            arena: Some(arena),
            offsets,
            table,
        })
    }

    /// Where the known object `id` lies.
    pub(super) fn address(&self, b: &mut Builder, id: KnownId) -> ValueId {
        let arena = b.address_of(self.arena.expect("a known object is laid out"));
        let offset = self.offsets[&id];
        if offset == 0 {
            return arena;
        }
        let base = b.convert(Class::Word, arena);
        let offset = b.constant(Class::Word, offset);
        let at = b.binary(Binary::Add, base, offset);
        b.convert(Class::Address, at)
    }

    /// Add the arena's address to every address an object holds, before
    /// anything reads one: once, as the program starts.
    pub(super) fn relocate(&self, b: &mut Builder) {
        let (Some(arena), Some((table, entry, count))) = (self.arena, self.table) else {
            return;
        };
        let arena = b.address_of(arena);
        let base = b.convert(Class::Word, arena);
        let table = b.address_of(table);
        let table = b.convert(Class::Word, table);
        let step = b.constant(Class::Word, u64::from(entry.bytes(64)));
        let end = b.constant(Class::Word, count * u64::from(entry.bytes(64)));
        let end = b.binary(Binary::Add, table, end);
        b.loop_(&[table], &[], |b, state| {
            let at = state[0];
            let more = b.compare(Relation::Less, at, end);
            b.leave_unless(more, |b| b.break_(&[]));
            let entry_at = b.convert(Class::Address, at);
            let place = b.load(entry, entry_at, Offset::Bytes(0));
            let place = b.binary(Binary::Add, base, place);
            let place = b.convert(Class::Address, place);
            let held = b.load(Width::Word, place, Offset::Bytes(0));
            let held = b.binary(Binary::Add, held, base);
            b.store(Width::Word, place, Offset::Bytes(0), held);
            let next = b.binary(Binary::Add, at, step);
            b.continue_(&[next]);
        });
    }
}

/// Every known object `source` names, and everything each names, each
/// once, in the order first reached.
fn reached(source: &Program) -> (Vec<KnownId>, HashMap<KnownId, u64>) {
    let mut order = Vec::new();
    let mut seen = HashMap::new();
    for body in source.functions().iter().filter_map(super::Function::body) {
        for op in source.every(body) {
            if let Op::Known(id) = *op {
                reach(source, id, &mut order, &mut seen);
            }
        }
    }
    (order, seen)
}

/// The table of places in the arena holding an address, in the data, each
/// entry as narrow as an arena can be long: its datum, how wide each entry
/// is, and how many there are.
fn table(output: &mut Program, places: &[u64], word_bits: u16) -> (DataId, Width, u64) {
    let entry = if word_bits == 16 {
        Width::Bits16
    } else {
        Width::Bits32
    };
    let size = usize::from(entry.bytes(word_bits));
    let laid: Vec<u8> = places
        .iter()
        .flat_map(|place| place.to_le_bytes()[..size].to_vec())
        .collect();
    (
        output.intern(&laid),
        entry,
        u64::try_from(places.len()).expect("a count fits"),
    )
}

/// `id` and everything it names, each once, in the order first reached.
fn reach(
    source: &Program,
    id: KnownId,
    order: &mut Vec<KnownId>,
    seen: &mut HashMap<KnownId, u64>,
) {
    let mut pending = vec![id];
    while let Some(id) = pending.pop() {
        if seen.insert(id, 0).is_some() {
            continue;
        }
        order.push(id);
        for leaf in source.known(id).leaves.iter().rev() {
            if let KnownLeaf::Object(object) = *leaf {
                pending.push(object);
            }
        }
    }
}

struct Laying<'a> {
    source: &'a Program,
    packed: &'a [Packed],
    word_bits: u16,
    word: u64,
    bytes: Vec<u8>,
    /// Where each address an object holds lies, in bytes into the arena.
    places: Vec<u64>,
    /// Each natural too wide to be held in place, laid out once, by its
    /// magnitude.
    naturals: HashMap<Vec<u8>, u64>,
}

impl Laying<'_> {
    /// How many bytes `known` takes, rounded to a word.
    fn size(&self, known: &Known) -> u64 {
        let packed = &self.packed[known.shape.index()];
        let laid = match known.tag {
            Some(_) => u64::from(super::cell::FIELDS.unsigned_abs()) * self.word + packed.size,
            None => super::sequence::ELEMENTS * self.word + u64::from(known.count) * packed.size,
        };
        laid.next_multiple_of(self.word)
    }

    fn words(&mut self, at: u64, words: &[u64]) {
        let word = usize::try_from(self.word).expect("few");
        let mut at = usize::try_from(at).expect("an offset fits");
        for value in words {
            self.bytes[at..at + word].copy_from_slice(&value.to_le_bytes()[..word]);
            at += word;
        }
    }

    /// Lay `known` out at `at`, each object it names where `offsets` says.
    fn object(&mut self, known: &Known, at: u64, offsets: &HashMap<KnownId, u64>) {
        let immortal = u64::MAX >> (64 - self.word_bits);
        let all = self.packed;
        let packed = &all[known.shape.index()];
        let (payload, stride) = if let Some(tag) = known.tag {
            self.words(at, &[0, immortal, u64::from(tag), 0]);
            let fields = u64::from(super::cell::FIELDS.unsigned_abs());
            (at + fields * self.word, 0)
        } else {
            let count = u64::from(known.count);
            // A buffer held in the image names no descriptor: nothing reads
            // one from a buffer nothing else holds alone, and a copy takes
            // its elements' from their shape.
            self.words(at, &[0, immortal, count, 0, count, packed.size, 0]);
            (at + super::sequence::ELEMENTS * self.word, packed.size)
        };
        let source = self.source;
        let classes = source.shaped(known.shape);
        let per = classes.len();
        if per == 0 {
            return;
        }
        for (index, element) in known.leaves.chunks(per).enumerate() {
            let start = payload + u64::try_from(index).expect("few") * stride;
            let values: Vec<u64> = element
                .iter()
                .zip(classes)
                .zip(&packed.leaves)
                .map(|((leaf, &class), laid)| {
                    let (value, address) = self.leaf(leaf, class, offsets);
                    if address {
                        self.places.push(start + laid.offset);
                    }
                    value
                })
                .collect();
            let laid = packed.lay(&values, self.word_bits);
            let from = usize::try_from(start).expect("an offset fits");
            self.bytes[from..from + laid.len()].copy_from_slice(&laid);
        }
    }

    /// What one leaf of `class` holds, and whether that is an address into
    /// the arena, which the entry patches.
    fn leaf(
        &mut self,
        leaf: &KnownLeaf,
        class: Class,
        offsets: &HashMap<KnownId, u64>,
    ) -> (u64, bool) {
        match leaf {
            KnownLeaf::Object(id) => (offsets[id], true),
            KnownLeaf::Number(n) if class == Class::Natural => {
                if *n < natural::half(self.word_bits) {
                    (n * 2, false)
                } else {
                    (self.natural(&n.to_le_bytes()) + 1, true)
                }
            }
            KnownLeaf::Number(n) => (*n, false),
            KnownLeaf::Natural(magnitude) => (self.natural(magnitude) + 1, true),
        }
    }

    /// Where the natural of `magnitude` lies, laid out after everything
    /// else the first time it is asked for: immortal, as the natural
    /// runtime lays out any constant it holds.
    fn natural(&mut self, magnitude: &[u8]) -> u64 {
        let digits = BigUint::from_bytes_le(magnitude).to_bytes_le();
        if let Some(&at) = self.naturals.get(&digits) {
            return at;
        }
        let word = usize::try_from(self.word).expect("few");
        let count = digits.len().div_ceil(word);
        let at = u64::try_from(self.bytes.len()).expect("an offset fits");
        let immortal = u64::MAX >> (64 - self.word_bits);
        let size = (u64::try_from(count).expect("few") + 3) * self.word;
        self.bytes
            .resize(self.bytes.len() + usize::try_from(size).expect("fits"), 0);
        self.words(at, &[size, immortal, u64::try_from(count).expect("few")]);
        let from = usize::try_from(at).expect("fits") + 3 * word;
        self.bytes[from..from + digits.len()].copy_from_slice(&digits);
        self.naturals.insert(digits, at);
        at
    }
}
