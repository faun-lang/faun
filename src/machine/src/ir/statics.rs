//! Lays out objects that are known before the program runs, so that the image
//! contains them.
//!
//! Each [`Op::Known`] and every object that it refers to is laid out as the
//! runtime would build it. A cell has its header and packed fields, a buffer
//! has its header and elements, and a natural too large for a word has its
//! digits. These objects are immortal: their claims aren't counted, and they
//! are never written or freed. To change one, a program copies it, as it does
//! with any shared object.
//!
//! An object without addresses, such as a string or a table of numbers, goes in
//! the data. A target may map the data read-only, so that a mistaken write
//! faults.
//!
//! No target knows an address before the program is loaded. An object that
//! contains one goes in the arena, a writable datum, along with everything it
//! refers to. The arena stores each address as an offset from its own start,
//! and a table in the data lists where those offsets are. Before anything else
//! runs, the entry goes through the table and adds the arena's address to each
//! one. If no object refers to another, the entry does nothing. A new thread
//! also starts at the entry. It finds that the address was already added, and
//! leaves the arena as it is.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use num_bigint::BigUint;

use super::natural;
use super::packing::Packed;
use super::{
    Binary, Builder, Class, DataId, Known, KnownId, KnownLeaf, KnownLeaves, Offset, Op, Origin,
    Program, Relation, ValueId, Width,
};

#[derive(Default)]
pub(super) struct Statics {
    /// The datum that contains each object, and the object's offset in it.
    places: HashMap<KnownId, StaticLocation>,
    /// The table of the arena's addresses, if there are any.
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
    /// How many bytes the arena has, which each place within it is below and
    /// each address is not.
    arena_bytes: u64,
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

/// Returns the location of each object. If a cell's address contains its tag,
/// the offset includes the tag's code.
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

/// Returns the tag's code in the address of the known object `id`, or zero if
/// the address has none.
fn code(source: &Program, header: super::cell::Header, id: KnownId) -> u64 {
    source
        .known(id)
        .tag
        .and_then(|tag| header.code(tag, 0))
        .unwrap_or(0)
}

impl Statics {
    /// Lays out in `output` every known object that `source` uses.
    pub(super) fn lay_out(
        source: &Program,
        output: &mut Program,
        packed: &[Packed],
        header: super::cell::Header,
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
        let mut places = HashMap::default();
        if !plain.is_empty() {
            let ObjectLayout { bytes, offsets, .. } = lay(source, packed, header, &plain);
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
        let layout = lay(source, packed, header, &arena_objects.order);
        if u32::try_from(layout.bytes.len()).is_err() {
            return Err("the known objects do not fit the target".into());
        }
        // Each object starts on a word, so the arena must too.
        pad(output, Origin::Globals, word_bits);
        let arena = output.global(&layout.bytes);
        let relocation = (!layout.addresses.is_empty())
            .then(|| relocation_table(output, arena, &layout, word_bits));
        places.extend(locations(source, header, arena, layout.offsets));
        Ok(Self { places, relocation })
    }

    /// Returns the address of the known object `id`, with its tag's code if a
    /// cell's address contains one.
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

    /// Adds the arena's address to every stored offset, unless that was done
    /// already. This must run at the start of the program, before any of them
    /// is read.
    pub(super) fn relocate(&self, b: &mut Builder) {
        let Some(Relocation {
            arena,
            datum: table,
            entry,
            count,
            arena_bytes,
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
        let arena_bytes = b.constant(Class::Word, arena_bytes);
        b.loop_(&[table], &[], |b, state| {
            let at = state[0];
            let more = b.compare(Relation::Less, at, end);
            b.exit_unless(more, |b| b.break_(&[]));
            let entry_at = b.convert(Class::Address, at);
            let place = b.load(entry, entry_at, Offset::Bytes(0));
            let place = b.binary(Binary::Add, base, place);
            let place = b.convert(Class::Address, place);
            let known = b.load(Width::Word, place, Offset::Bytes(0));
            let is_place = b.compare(Relation::Less, known, arena_bytes);
            b.exit_unless(is_place, |b| b.break_(&[]));
            let known = b.binary(Binary::Add, known, base);
            b.store(Width::Word, place, Offset::Bytes(0), known);
            let next = b.binary(Binary::Add, at, step);
            b.continue_(&[next]);
        });
    }
}

/// Returns every known object that `source` refers to, directly or through
/// another object. Each is listed once, in the order it was reached.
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

/// Returns the objects in `order` that contain an address, with everything they
/// refer to.
fn arena_objects(source: &Program, order: &[KnownId], word_bits: u16) -> Reached {
    let mut arena = Reached::default();
    for &id in order {
        if has_address(source, source.known(id), word_bits) {
            arena.visit(source, id);
        }
    }
    arena
}

/// Returns whether `known` contains an address that the entry must adjust. This
/// is the address of another object, or of a natural too large for a word.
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

/// Pads the data or the globals to a word boundary, so the next item starts on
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

/// Lays the objects of `order` out one after another. Returns their bytes, the
/// offset of each object, and the offset of each address in them.
fn lay(
    source: &Program,
    packed: &[Packed],
    header: super::cell::Header,
    order: &[KnownId],
) -> ObjectLayout {
    let word_bits = header.word_bits();
    let word = u64::from(word_bits / 8);
    let mut laying = Laying {
        source,
        packed,
        header,
        word_bits,
        word,
        bytes: Vec::new(),
        places: Vec::new(),
        naturals: HashMap::default(),
    };
    // All offsets are needed first, because an object can refer to any other.
    let mut offsets = HashMap::default();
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

/// Writes the table of the arena's addresses to the data. An entry is as wide
/// as the largest arena needs.
fn relocation_table(
    output: &mut Program,
    arena: DataId,
    layout: &ObjectLayout,
    word_bits: u16,
) -> Relocation {
    let places = &layout.addresses;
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
        arena_bytes: u64::try_from(layout.bytes.len()).expect("a size fits"),
    }
}

impl Reached {
    /// Adds `id` and everything it refers to.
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
    bytes: Vec<u8>,
    /// The offset in the arena of each address that an object contains.
    places: Vec<u64>,
    /// The offset of each natural that is too large for a word. Equal naturals
    /// share one object.
    naturals: HashMap<Vec<u8>, u64>,
}

impl Laying<'_> {
    /// Returns the size of `known` in bytes, rounded up to a word.
    fn size(&self, known: &Known) -> u64 {
        let packed = &self.packed[known.shape.index()];
        let laid = if known.tag.is_some() && self.header.is_in_address() {
            // A count can be read with the tag's code still in the address, a
            // few bytes too far. The word of ones after a cell without fields
            // makes that read give all ones, which means immortal.
            self.header.fields() + packed.size.max(self.word)
        } else if known.tag.is_some() {
            self.header.fields() + packed.size
        } else {
            let header = super::ListForm::Slice.header(packed).words();
            header * self.word + u64::from(known.count) * packed.size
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

    /// Writes `known` at `at`. `offsets` has the locations of the objects it
    /// refers to.
    fn object(&mut self, known: &Known, at: u64, offsets: &HashMap<KnownId, u64>) {
        let all = self.packed;
        let packed = &all[known.shape.index()];
        let (payload, stride) = if let Some(tag) = known.tag {
            self.cell_header(at, tag, packed.size == 0 && self.header.is_in_address());
            (at + self.header.fields(), 0)
        } else {
            let header = super::ListForm::Slice.header(packed);
            self.words(at, &header.known(u64::from(known.count), self.word_bits));
            (at + header.words() * self.word, packed.size)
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

    /// Encodes one leaf of `class`. If it is an address, the result is an
    /// offset into the arena, which the entry adjusts.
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

    /// Returns the offset of the natural with this magnitude. The first request
    /// writes it after all other objects, as an immortal natural.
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
