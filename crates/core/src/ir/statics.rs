//! Objects known whole before the program runs, laid out in the image.
//!
//! Every [`Op::Known`] a program holds, and every object one names, is laid
//! out exactly as the runtime would have built it: a cell as its header and
//! packed fields, a buffer as its header and elements, a natural too wide
//! to be held in place as its digits. Each is immortal, so nothing counts
//! claims to it, writes it or frees it, and a copy of one is made the way a
//! copy of anything shared is.
//!
//! An object holding no address, as a string or a table of numbers holds
//! none, is laid out in the data, which a target may map read-only, so a
//! write to one faults rather than goes unseen. One holding the address of
//! another, which no target knows before the program is loaded, is laid
//! out in one writable datum, the arena, with everything it reaches: the
//! arena holds each such address as how far into the arena it lies, and a
//! table in the data lists where each one is held. The entry adds the
//! arena's address to each before anything else runs: a loop over the
//! table, and nothing at all where no object holds another.

use std::collections::{HashMap, HashSet};

use num_bigint::BigUint;

use super::natural;
use super::packing::Packed;
use super::{
    Binary, Builder, Class, DataId, Known, KnownId, KnownLeaf, KnownLeaves, Offset, Op, Origin,
    Program, Relation, ValueId, Width,
};

/// Where the known objects lie, and what the entry patches.
#[derive(Default)]
pub(super) struct Statics {
    /// Where each object lies: the datum, the arena or the data's, and how
    /// many bytes into it.
    places: HashMap<KnownId, StaticLocation>,
    /// The table of places holding an address, each `entry` wide, and how
    /// many there are.
    relocation: Option<Relocation>,
}

#[derive(Clone, Copy)]
struct StaticLocation {
    datum: DataId,
    offset: u64,
}

#[derive(Clone, Copy)]
struct Relocation {
    arena: DataId,
    datum: DataId,
    entry: Width,
    count: u64,
}

#[derive(Default)]
struct Reached {
    order: Vec<KnownId>,
    seen: HashSet<KnownId>,
}

enum EncodedLeaf {
    Bits(u64),
    Relocation(u64),
}

struct ObjectLayout {
    bytes: Vec<u8>,
    offsets: HashMap<KnownId, u64>,
    addresses: Vec<u64>,
}

/// Where each object lies, as its address is held: with its code, where
/// it is a cell whose address holds one.
fn locations(
    source: &Program,
    header: super::cell::Header,
    datum: DataId,
    offsets: HashMap<KnownId, u64>,
) -> impl Iterator<Item = (KnownId, StaticLocation)> + '_ {
    offsets.into_iter().map(move |(id, offset)| {
        let offset = offset + code(source, header, id);
        (id, StaticLocation { datum, offset })
    })
}

/// The code the address of the known object `id` holds.
fn code(source: &Program, header: super::cell::Header, id: KnownId) -> u64 {
    source
        .known(id)
        .tag
        .and_then(|tag| header.code(tag, 0))
        .unwrap_or(0)
}

impl Statics {
    /// Every known object `source` holds, laid out in `output`.
    pub(super) fn lay_out(
        source: &Program,
        output: &mut Program,
        packed: &[Packed],
        header: super::cell::Header,
        compact_buffers: bool,
    ) -> Result<Self, String> {
        let word_bits = header.word_bits();
        let order = reached(source);
        if order.is_empty() {
            return Ok(Self::default());
        }
        let arena_objects = arena_objects(source, &order, word_bits);
        let plain: Vec<_> = order
            .iter()
            .copied()
            .filter(|id| !arena_objects.seen.contains(id))
            .collect();
        let mut places = HashMap::new();
        if !plain.is_empty() {
            let ObjectLayout { bytes, offsets, .. } =
                lay(source, packed, header, &plain, compact_buffers);
            pad(output, Origin::Data, word_bits);
            let datum = output.intern(&bytes);
            places.extend(locations(source, header, datum, offsets));
        }
        if arena_objects.order.is_empty() {
            return Ok(Self {
                places,
                ..Self::default()
            });
        }
        let layout = lay(
            source,
            packed,
            header,
            &arena_objects.order,
            compact_buffers,
        );
        Self::with_arena(source, output, header, layout, places)
    }

    fn with_arena(
        source: &Program,
        output: &mut Program,
        header: super::cell::Header,
        layout: ObjectLayout,
        mut places: HashMap<KnownId, StaticLocation>,
    ) -> Result<Self, String> {
        let word_bits = header.word_bits();
        if u32::try_from(layout.bytes.len()).is_err() {
            return Err("the known objects do not fit the target".into());
        }
        // The arena starts on a word, as every object in it does.
        pad(output, Origin::Globals, word_bits);
        let arena = output.global(&layout.bytes);
        places.extend(locations(source, header, arena, layout.offsets));
        let relocation = (!layout.addresses.is_empty())
            .then(|| relocation_table(output, arena, &layout.addresses, word_bits));
        Ok(Self { places, relocation })
    }

    /// Where the known object `id` lies, with its code where it is a cell
    /// whose address holds it.
    pub(super) fn address(&self, b: &mut Builder, id: KnownId) -> ValueId {
        let StaticLocation { datum, offset } = self.places[&id];
        let datum = b.address_of(datum);
        if offset == 0 {
            return datum;
        }
        let base = b.convert(Class::Word, datum);
        let offset = b.constant(Class::Word, offset);
        let at = b.binary(Binary::Add, base, offset);
        b.convert(Class::Address, at)
    }

    /// Add the arena's address to every address an object holds, before
    /// anything reads one: once, as the program starts.
    pub(super) fn relocate(&self, b: &mut Builder) {
        let Some(Relocation {
            arena,
            datum: table,
            entry,
            count,
        }) = self.relocation
        else {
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
            b.exit_unless(more, |b| b.break_(&[]));
            let entry_at = b.convert(Class::Address, at);
            let place = b.load(entry, entry_at, Offset::Bytes(0));
            let place = b.binary(Binary::Add, base, place);
            let place = b.convert(Class::Address, place);
            let known = b.load(Width::Word, place, Offset::Bytes(0));
            let known = b.binary(Binary::Add, known, base);
            b.store(Width::Word, place, Offset::Bytes(0), known);
            let next = b.binary(Binary::Add, at, step);
            b.continue_(&[next]);
        });
    }
}

/// Every known object `source` names, and everything each names, each
/// once, in the order first reached.
fn reached(source: &Program) -> Vec<KnownId> {
    let mut reached = Reached::default();
    for body in source.functions().iter().filter_map(super::Function::body) {
        for op in source.every(body) {
            if let Op::Known(id) = *op {
                reached.visit(source, id);
            }
        }
    }
    reached.order
}

/// What holds an address, of `order`, and everything it reaches, in the
/// order first reached: what the arena holds.
fn arena_objects(source: &Program, order: &[KnownId], word_bits: u16) -> Reached {
    let mut arena = Reached::default();
    for &id in order {
        if has_address(source, source.known(id), word_bits) {
            arena.visit(source, id);
        }
    }
    arena
}

/// Whether `known` holds an address, which the entry must patch: another
/// object's, or a natural's too wide to be held in place.
fn has_address(source: &Program, known: &Known, word_bits: u16) -> bool {
    if known.leaves.names_objects() || matches!(known.leaves, KnownLeaves::Mixed(_)) {
        return true;
    }
    let classes = source.shaped(known.shape);
    if !classes.contains(&Class::Natural) {
        return false;
    }
    known
        .leaves
        .iter()
        .zip(classes.iter().cycle())
        .any(|(leaf, &class)| {
            class == Class::Natural
                && matches!(leaf, KnownLeaf::Number(n) if n >= natural::half(word_bits))
        })
}

/// Pad the data or the globals to a word, so what is placed next starts on
/// one.
pub(super) fn pad(output: &mut Program, origin: Origin, word_bits: u16) {
    let word = usize::from(word_bits / 8);
    let len = match origin {
        Origin::Data => output.data().len(),
        Origin::Globals => output.globals().len(),
    };
    let padding = len.next_multiple_of(word) - len;
    if padding != 0 {
        match origin {
            Origin::Data => output.intern(&vec![0; padding]),
            Origin::Globals => output.global(&vec![0; padding]),
        };
    }
}

/// The objects of `order` laid out end to end: their bytes, where each
/// lies in them, and where each address one holds lies.
fn lay(
    source: &Program,
    packed: &[Packed],
    header: super::cell::Header,
    order: &[KnownId],
    compact_buffers: bool,
) -> ObjectLayout {
    let word_bits = header.word_bits();
    let word = u64::from(word_bits / 8);
    let mut laying = Laying {
        source,
        packed,
        header,
        word_bits,
        word,
        compact_buffers,
        bytes: Vec::new(),
        places: Vec::new(),
        naturals: HashMap::new(),
    };
    // Where each lies first, since one may name any other.
    let mut offsets = HashMap::new();
    let mut end = 0u64;
    for &id in order {
        offsets.insert(id, end);
        end += laying.size(source.known(id));
    }
    laying.bytes = vec![0; usize::try_from(end).expect("the objects fit the host")];
    for &id in order {
        let at = offsets[&id];
        laying.object(source.known(id), at, &offsets);
    }
    ObjectLayout {
        bytes: laying.bytes,
        offsets,
        addresses: laying.places,
    }
}

/// The table of places in the arena holding an address, in the data, each
/// entry as narrow as an arena can be long: its datum, how wide each entry
/// is, and how many there are.
fn relocation_table(
    output: &mut Program,
    arena: DataId,
    places: &[u64],
    word_bits: u16,
) -> Relocation {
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
    Relocation {
        arena,
        datum: output.intern(&laid),
        entry,
        count: u64::try_from(places.len()).expect("a count fits"),
    }
}

impl Reached {
    /// `id` and everything it names, each once, in the order first reached.
    fn visit(&mut self, source: &Program, id: KnownId) {
        let mut pending = vec![id];
        while let Some(id) = pending.pop() {
            if !self.seen.insert(id) {
                continue;
            }
            self.order.push(id);
            pending.extend(
                source
                    .known(id)
                    .leaves
                    .iter()
                    .filter_map(|leaf| match leaf {
                        KnownLeaf::Object(object) => Some(object),
                        _ => None,
                    }),
            );
        }
    }
}

struct Laying<'a> {
    source: &'a Program,
    packed: &'a [Packed],
    header: super::cell::Header,
    word_bits: u16,
    word: u64,
    compact_buffers: bool,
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
        let laid = if known.tag.is_some() && self.header.is_in_address() {
            // A cell holding nothing is followed by a word of ones, so that
            // its count reads as all ones past where its address points.
            self.header.fields() + packed.size.max(self.word)
        } else if known.tag.is_some() {
            self.header.fields() + packed.size
        } else {
            let header = super::ListForm::Slice.header(packed, self.compact_buffers);
            header.bytes(self.word) + u64::from(known.count) * packed.size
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

    fn cell_header(&mut self, at: u64, tag: u32, empty: bool) {
        let mut laid = self.header.known(tag);
        if empty {
            laid.resize(laid.len() + usize::try_from(self.word).expect("few"), 0xff);
        }
        let from = usize::try_from(at).expect("an offset fits");
        self.bytes[from..from + laid.len()].copy_from_slice(&laid);
    }

    /// Lay `known` out at `at`, each object it names where `offsets` says.
    fn object(&mut self, known: &Known, at: u64, offsets: &HashMap<KnownId, u64>) {
        let all = self.packed;
        let packed = &all[known.shape.index()];
        let (payload, stride) = if let Some(tag) = known.tag {
            self.cell_header(at, tag, packed.size == 0 && self.header.is_in_address());
            (at + self.header.fields(), 0)
        } else {
            let header = super::ListForm::Slice.header(packed, self.compact_buffers);
            let bytes = header.known(u64::from(known.count), self.word_bits);
            let first = usize::try_from(at).expect("an offset fits");
            self.bytes[first..first + bytes.len()].copy_from_slice(&bytes);
            (at + header.bytes(self.word), packed.size)
        };
        let source = self.source;
        let classes = source.shaped(known.shape);
        let per = classes.len();
        if per == 0 {
            return;
        }
        let mut leaves = known.leaves.iter();
        for index in 0..known.count {
            let start = payload + u64::from(index) * stride;
            let element: Vec<KnownLeaf> = leaves.by_ref().take(per).collect();
            let values: Vec<u64> = element
                .iter()
                .zip(classes)
                .zip(&packed.leaves)
                .map(
                    |((leaf, &class), laid)| match self.leaf(leaf, class, offsets) {
                        EncodedLeaf::Bits(value) => value,
                        EncodedLeaf::Relocation(value) => {
                            self.places.push(start + laid.offset);
                            value
                        }
                    },
                )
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
    ) -> EncodedLeaf {
        match leaf {
            KnownLeaf::Object(id) => {
                EncodedLeaf::Relocation(offsets[id] + code(self.source, self.header, *id))
            }
            KnownLeaf::Number(n) if class == Class::Natural => {
                if *n < natural::half(self.word_bits) {
                    EncodedLeaf::Bits(n * 2)
                } else {
                    EncodedLeaf::Relocation(self.natural(&n.to_le_bytes()) + 1)
                }
            }
            KnownLeaf::Number(n) => EncodedLeaf::Bits(*n),
            KnownLeaf::Natural(magnitude) => EncodedLeaf::Relocation(self.natural(magnitude) + 1),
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
