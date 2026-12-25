//! Places the leaves of a shape in memory for a target's word width. A
//! zero-width leaf takes no space, and a managed leaf takes a whole word.

use super::data_layout::{ByteView, StoredList};
use super::{Binary, Builder, Class, Direction, ValueId, Width};

pub(super) const SCALAR: u64 = 0;
pub(super) const NATURAL: u64 = 1;
pub(super) const CELL: u64 = 2;
pub(super) const BUFFER: u64 = 3;

pub(super) const fn kind(class: Class) -> u64 {
    match class {
        Class::Natural => NATURAL,
        Class::Cell(_) => CELL,
        Class::Buffer(_) => BUFFER,
        _ => SCALAR,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Leaf {
    pub offset: u64,
    pub width: Option<Width>,
    pub kind: u64,
    pub shift: u16,
    /// Set if another leaf is stored in the bits above this one.
    pub mask: Option<u16>,
}

impl Leaf {
    const NOTHING: Self = Self {
        offset: 0,
        width: None,
        kind: SCALAR,
        shift: 0,
        mask: None,
    };

    /// Extracts the leaf from the bytes loaded for it.
    pub(super) fn unpacked(self, b: &mut Builder, loaded: ValueId) -> ValueId {
        let moved = if self.shift == 0 {
            loaded
        } else {
            b.shift(Class::Word, Direction::Down, loaded, self.shift)
        };
        self.mask.map_or(moved, |bits| {
            let mask = b.constant(Class::Word, (1u64 << bits) - 1);
            b.binary(Binary::And, moved, mask)
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Member {
    index: usize,
    shift: u16,
}

impl Member {
    const fn unshifted(index: usize) -> Self {
        Self { index, shift: 0 }
    }
}

struct Item {
    bytes: u64,
    members: Vec<Member>,
}

struct Group {
    bits: u16,
    members: Vec<Member>,
}

#[derive(Clone, Copy)]
struct Storage {
    offset: u64,
    bytes: u64,
    word_bits: u16,
}

/// One store, which can combine several small scalar leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Unit {
    pub offset: u64,
    pub width: Width,
    leaves: Vec<Member>,
}

impl Unit {
    /// Returns whether `test` is true of the index of every leaf in this unit.
    pub(super) fn all(&self, test: impl Fn(usize) -> bool) -> bool {
        self.leaves.iter().all(|member| test(member.index))
    }

    pub(super) fn contains(&self, index: usize) -> bool {
        self.leaves.iter().any(|member| member.index == index)
    }

    /// Returns the unit `old` with the leaves that `kept` rejects replaced by
    /// `values`. Their bits are cleared and the new values inserted.
    ///
    /// Returns `None` if every leaf is replaced, because building the unit from
    /// scratch is then cheaper. Also returns `None` if a replaced leaf has no
    /// fixed width below 64 bits.
    pub(super) fn merged(
        &self,
        b: &mut Builder,
        classes: &[Class],
        old: ValueId,
        kept: impl Fn(usize) -> bool,
        values: impl Fn(usize) -> ValueId,
    ) -> Option<ValueId> {
        let written: Vec<Member> = self
            .leaves
            .iter()
            .copied()
            .filter(|member| !kept(member.index))
            .collect();
        if written.len() == self.leaves.len() {
            return None;
        }
        let mut mask = 0u64;
        for member in &written {
            let bits = classes[member.index].width().filter(|&bits| bits < 64)?;
            mask |= ((1u64 << bits) - 1) << member.shift;
        }
        let keep = b.constant(Class::Word, !mask & (u64::MAX >> (64 - b.word().bits())));
        let mut whole = b.binary(Binary::And, old, keep);
        for Member { index, shift } in written {
            let mut value = values(index);
            if b.class(value) != Class::Word {
                value = b.convert(Class::Word, value);
            }
            if shift != 0 {
                value = b.shift(Class::Word, Direction::Up, value, shift);
            }
            whole = b.binary(Binary::Or, whole, value);
        }
        Some(whole)
    }

    pub(super) fn value(&self, b: &mut Builder, values: &[ValueId]) -> ValueId {
        self.value_from(b, |index| values[index])
    }

    pub(super) fn value_from(&self, b: &mut Builder, values: impl Fn(usize) -> ValueId) -> ValueId {
        if let [Member { index, .. }] = self.leaves[..] {
            return values(index);
        }
        let mut whole = None;
        for &Member { index, shift } in &self.leaves {
            let mut value = values(index);
            if b.class(value) != Class::Word {
                value = b.convert(Class::Word, value);
            }
            if shift != 0 {
                value = b.shift(Class::Word, Direction::Up, value, shift);
            }
            whole = Some(whole.map_or(value, |whole| b.binary(Binary::Or, whole, value)));
        }
        whole.expect("a packed unit must contain a leaf")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Packed {
    /// Set if the shape starts with a recursive list that is stored as its
    /// buffer alone.
    pub whole_child: bool,
    pub leaves: Vec<Leaf>,
    /// Zero-width leaves are in no unit.
    pub units: Vec<Unit>,
    /// The distance between elements, a multiple of `align`.
    pub size: u64,
    pub align: u64,
    stored: Vec<StoredSlot>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StoredField {
    pub(super) index: usize,
    pub(super) length: usize,
    pub(super) form: StoredList,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct StoredSlot {
    field: StoredField,
    offset: u64,
}

impl Packed {
    pub(super) fn write(&self, b: &mut Builder, object: ValueId, at: u64, values: &[ValueId]) {
        for unit in &self.units {
            let offset = i32::try_from(at + unit.offset).expect("checked object layout");
            let value = unit.value(b, values);
            b.store(unit.width, object, super::Offset::Bytes(offset), value);
        }
        for slot in &self.stored {
            let index = slot.field.index;
            let view = ByteView {
                address: values[index],
                len: values[slot.field.length],
            };
            slot.field.form.store(b, object, at + slot.offset, view);
        }
    }

    pub(super) fn storing(classes: &[Class], word_bits: u16, stored: &[StoredField]) -> Self {
        let mut ordinary = classes.to_vec();
        for field in stored {
            ordinary[field.index] = Class::fixed(0);
            ordinary[field.length] = Class::fixed(0);
        }
        let mut layout = Self::plain(&ordinary, word_bits);
        let mut end = layout.units.last().map_or(0, |unit| {
            unit.offset + u64::from(unit.width.bytes(word_bits))
        });
        for &field in stored {
            layout.stored.push(StoredSlot { field, offset: end });
            end += u64::from(field.form.bytes());
        }
        layout.size = end.next_multiple_of(layout.align);
        layout
    }

    pub(super) fn read_stored(
        &self,
        b: &mut Builder,
        object: ValueId,
        at: u64,
        index: usize,
    ) -> Option<ValueId> {
        self.stored.iter().find_map(|slot| {
            let offset = at + slot.offset;
            let form = slot.field.form;
            if index == slot.field.index {
                Some(form.read_address(b, object, offset))
            } else if index == slot.field.length {
                let offset = i32::try_from(offset).expect("checked object layout");
                Some(form.read_length(b, object, offset))
            } else {
                None
            }
        })
    }

    pub(super) const fn has_stored(&self) -> bool {
        !self.stored.is_empty()
    }

    pub(super) fn stored_slots(&self) -> impl Iterator<Item = (usize, u64, StoredList)> + '_ {
        self.stored
            .iter()
            .map(|slot| (slot.field.index, slot.offset, slot.field.form))
    }

    /// Packs scalars by bits only if that makes the layout smaller.
    pub(super) fn of(classes: &[Class], word_bits: u16) -> Self {
        Self::choose(classes, word_bits).0
    }

    pub(super) fn choose(classes: &[Class], word_bits: u16) -> (Self, bool) {
        let plain = Self::plain(classes, word_bits);
        let packed = Self::by_bits(classes, word_bits);
        if packed.size < plain.size {
            (packed, true)
        } else {
            (plain, false)
        }
    }

    /// Lays out each leaf in bytes of its own, the widest first. Leaves of
    /// equal width keep their order.
    pub(super) fn plain(classes: &[Class], word_bits: u16) -> Self {
        let mut items: Vec<_> = classes
            .iter()
            .enumerate()
            .map(|(index, &class)| Item {
                bytes: bytes_of(class, word_bits),
                members: vec![Member::unshifted(index)],
            })
            .filter(|item| item.bytes > 0)
            .collect();
        widest_first(&mut items);
        Self::laid(classes, items, word_bits)
    }

    /// Packs several small scalars into one word.
    fn by_bits(classes: &[Class], word_bits: u16) -> Self {
        let groups = groups(classes, word_bits);
        let mut grouped = vec![false; classes.len()];
        for Group { members, .. } in &groups {
            for &Member { index, .. } in members {
                grouped[index] = true;
            }
        }
        let word = u64::from(word_bits / 8);
        let mut items: Vec<Item> = groups
            .into_iter()
            .map(|Group { bits, members }| {
                let bytes = u64::from(bits.div_ceil(8)).next_power_of_two().min(word);
                Item { bytes, members }
            })
            .collect();
        items.extend(
            classes
                .iter()
                .enumerate()
                .filter(|&(index, _)| !grouped[index])
                .map(|(index, &class)| Item {
                    bytes: bytes_of(class, word_bits),
                    members: vec![Member::unshifted(index)],
                })
                .filter(|item| item.bytes > 0),
        );
        widest_first(&mut items);
        Self::laid(classes, items, word_bits)
    }

    /// Places the items in order, each at its alignment.
    fn laid(classes: &[Class], items: Vec<Item>, word_bits: u16) -> Self {
        let mut leaves = vec![Leaf::NOTHING; classes.len()];
        let mut units = Vec::with_capacity(items.len());
        let mut offset: u64 = 0;
        let mut align: u64 = 1;
        for Item { bytes, members } in items {
            // A number wider than a word is aligned to a word.
            let aligned = bytes.min(u64::from(word_bits / 8));
            offset = offset.next_multiple_of(aligned);
            align = align.max(aligned);
            let storage = Storage {
                offset,
                bytes,
                word_bits,
            };
            for &member in &members {
                leaves[member.index] = read(storage, &members, member, classes);
            }
            units.push(Unit {
                offset,
                width: width(bytes, word_bits),
                leaves: members,
            });
            offset += bytes;
        }
        Self {
            leaves,
            units,
            size: offset.next_multiple_of(align),
            align,
            whole_child: false,
            stored: Vec::new(),
        }
    }
    pub(super) fn managed(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.leaves
            .iter()
            .filter(|leaf| leaf.kind != SCALAR)
            .map(|leaf| (leaf.offset, leaf.kind))
    }

    /// Returns the bytes of a constant object. `values` are in the order of the
    /// shape's leaves.
    pub(super) fn lay(&self, values: &[u64], word_bits: u16) -> Vec<u8> {
        assert!(
            self.stored.is_empty() || values.is_empty(),
            "known inline text needs its bytes"
        );
        let mut laid = vec![0; usize::try_from(self.size).expect("a size fits the host")];
        for unit in &self.units {
            let mut whole: u64 = 0;
            for &Member { index, shift } in &unit.leaves {
                let value = values.get(index).copied().unwrap_or(0);
                whole |= value << shift;
            }
            let offset = usize::try_from(unit.offset).expect("an offset fits the host");
            let bytes = usize::from(unit.width.bytes(word_bits));
            laid[offset..offset + bytes].copy_from_slice(&whole.to_le_bytes()[..bytes]);
        }
        laid
    }
}

/// Items of equal size are ordered by their first leaf.
fn widest_first(items: &mut [Item]) {
    items.sort_by_key(|item| (std::cmp::Reverse(item.bytes), item.members[0].index));
}

/// Puts small scalars together, the widest first, each in the first group that
/// has room for it in a word.
fn groups(classes: &[Class], word_bits: u16) -> Vec<Group> {
    let mut small: Vec<(usize, u16)> = classes
        .iter()
        .enumerate()
        .filter_map(|(index, &class)| match class {
            Class::Bounded(_) => class
                .width()
                .filter(|&bits| bits > 0 && bits < word_bits)
                .map(|bits| (index, bits)),
            _ => None,
        })
        .collect();
    small.sort_by_key(|&(index, bits)| (std::cmp::Reverse(bits), index));
    let mut groups: Vec<Group> = Vec::new();
    for (index, bits) in small {
        match groups
            .iter_mut()
            .find(|group| group.bits + bits <= word_bits)
        {
            Some(group) => {
                group.members.push(Member {
                    index,
                    shift: group.bits,
                });
                group.bits += bits;
            }
            None => groups.push(Group {
                bits,
                members: vec![Member::unshifted(index)],
            }),
        }
    }
    groups
}

fn read(
    Storage {
        offset,
        bytes,
        word_bits,
    }: Storage,
    members: &[Member],
    Member { index, shift }: Member,
    classes: &[Class],
) -> Leaf {
    let bits_of = |at: usize| classes[at].width().unwrap_or(word_bits);
    let bits = bits_of(index);
    let total = u16::try_from(bytes * 8).expect("a word's bits fit 16 bits");
    if members.len() == 1 {
        return Leaf {
            offset,
            width: Some(width(bytes, word_bits)),
            kind: kind(classes[index]),
            shift: 0,
            mask: None,
        };
    }
    let others = || members.iter().filter(move |member| member.index != index);
    if shift % 8 == 0 {
        let alone = u16::try_from(u64::from(bits.div_ceil(8)).next_power_of_two() * 8)
            .expect("a leaf's bits fit 16 bits");
        let fits = (shift / 8) % (alone / 8) == 0 && shift + alone <= total;
        let shared = others().any(|member| {
            member.shift < shift + alone && shift < member.shift + bits_of(member.index)
        });
        if fits && !shared {
            return Leaf {
                offset: offset + u64::from(shift / 8),
                width: Some(width(u64::from(alone / 8), word_bits)),
                kind: SCALAR,
                shift: 0,
                mask: None,
            };
        }
    }
    let above = others().any(|member| member.shift > shift);
    Leaf {
        offset,
        width: Some(width(bytes, word_bits)),
        kind: SCALAR,
        shift,
        mask: above.then_some(bits),
    }
}

pub(super) fn bytes_of(class: Class, word_bits: u16) -> u64 {
    let word = u64::from(word_bits / 8);
    match class {
        Class::Cell(_)
        | Class::Buffer(_)
        | Class::Natural
        | Class::Word
        | Class::Address
        | Class::Frame(_) => word,
        Class::Bounded(_) => match class.width() {
            Some(0) => 0,
            Some(bits) if bits > word_bits => 8,
            Some(bits) => u64::from(bits.div_ceil(8)).next_power_of_two().min(word),
            None => word,
        },
    }
}

const fn width(bytes: u64, word_bits: u16) -> Width {
    match bytes {
        1 => Width::Byte,
        2 if word_bits > 16 => Width::Bits16,
        4 if word_bits > 32 => Width::Bits32,
        8 if word_bits < 64 => Width::Bits64,
        _ => Width::Word,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packs_widest_leaf_first() {
        let packed = Packed::plain(&[Class::fixed(8), Class::Word, Class::fixed(1)], 64);
        let offsets: Vec<_> = packed.leaves.iter().map(|leaf| leaf.offset).collect();
        assert_eq!(offsets, [8, 0, 9]);
        assert_eq!((packed.size, packed.align), (16, 8));
    }

    #[test]
    fn preserves_order_at_equal_width() {
        let packed = Packed::plain(
            &[
                Class::fixed(8),
                Class::fixed(16),
                Class::fixed(8),
                Class::fixed(16),
            ],
            64,
        );
        let offsets: Vec<_> = packed.leaves.iter().map(|leaf| leaf.offset).collect();
        assert_eq!(offsets, [4, 0, 5, 2]);
        assert_eq!(packed.size, 6);
    }

    #[test]
    fn packs_leaves_without_internal_padding() {
        let classes = [
            Class::fixed(0),
            Class::fixed(1),
            Class::fixed(8),
            Class::fixed(12),
            Class::fixed(32),
            Class::Word,
            Class::Cell(crate::ir::TypeId::ERASED),
            Class::Natural,
        ];
        for word_bits in [16, 32, 64] {
            for a in classes {
                for b in classes {
                    for c in classes {
                        let shape = [a, b, c, Class::fixed(8)];
                        let packed = Packed::plain(&shape, word_bits);
                        let mut ends: Vec<_> = packed
                            .units
                            .iter()
                            .map(|unit| (unit.offset, u64::from(unit.width.bytes(word_bits))))
                            .collect();
                        ends.sort_unstable();
                        let mut at = 0;
                        for (offset, bytes) in ends {
                            assert_eq!(offset, at, "{shape:?} on {word_bits} bits");
                            at += bytes;
                        }
                        assert_eq!(packed.size, at.next_multiple_of(packed.align));
                    }
                }
            }
        }
    }

    #[test]
    fn packs_contiguous_bytes() {
        let packed = Packed::of(&[Class::fixed(8)], 64);
        assert_eq!((packed.size, packed.align), (1, 1));
        assert_eq!(packed.leaves[0].width, Some(Width::Byte));
    }

    /// On a 32-bit target, a 40-bit leaf takes eight bytes and is aligned to a
    /// word.
    #[test]
    fn lays_wide_leaf_at_word_alignment() {
        let wide = Packed::of(&[Class::Word, Class::fixed(40)], 32);
        assert_eq!((wide.size, wide.align), (12, 4));
        assert_eq!(wide.leaves[1].width, Some(Width::Bits64));
        assert_eq!((wide.leaves[0].offset, wide.leaves[1].offset), (8, 0));
        let float = Packed::of(&[Class::fixed(64), Class::fixed(16)], 64);
        assert_eq!(float.size, 16);
        assert_eq!(float.leaves[1].width, Some(Width::Bits16));
    }

    #[test]
    fn packs_zero_without_storage() {
        let packed = Packed::of(&[Class::fixed(0), Class::fixed(8)], 64);
        assert_eq!(packed.leaves[0].width, None);
        assert_eq!(packed.size, 1);
    }

    #[test]
    fn packs_small_numbers_into_shared_bytes() {
        let nibbles = [Class::fixed(4), Class::fixed(4)];
        assert_eq!(Packed::plain(&nibbles, 64).size, 2);
        let packed = Packed::of(&nibbles, 64);
        assert_eq!((packed.size, packed.units.len()), (1, 1));
        let reads: Vec<_> = packed
            .leaves
            .iter()
            .map(|leaf| (leaf.offset, leaf.shift, leaf.mask))
            .collect();
        assert_eq!(reads, [(0, 0, Some(4)), (0, 4, None)]);
        let mixed = [Class::fixed(8), Class::Word, Class::fixed(1)];
        assert_eq!(Packed::of(&mixed, 64), Packed::plain(&mixed, 64));
    }

    /// One value with a tag, a length and a distance, which all have different
    /// widths.
    #[test]
    fn packs_small_tag_with_fields() {
        let symbol = [
            Class::fixed(1),
            Class::Bounded(barb::Bounds {
                low: 0,
                high: Some(258),
            }),
            Class::Bounded(barb::Bounds {
                low: 1,
                high: Some(32768),
            }),
        ];
        assert_eq!(Packed::plain(&symbol, 64).size, 6);
        let packed = Packed::of(&symbol, 64);
        assert_eq!(packed.size, 4);
        assert_eq!(packed.units.len(), 1);
        let reads: Vec<_> = packed
            .leaves
            .iter()
            .map(|leaf| (leaf.offset, leaf.width, leaf.shift, leaf.mask))
            .collect();
        assert_eq!(
            reads,
            [
                (0, Some(Width::Bits32), 25, None),
                (0, Some(Width::Bits32), 16, Some(9)),
                (0, Some(Width::Bits16), 0, None),
            ]
        );
        assert_eq!(
            packed.lay(&[1, 258, 32768], 64),
            (32768u32 | 258 << 16 | 1 << 25).to_le_bytes()
        );
        // A group can't be wider than the word, so 16 bits need two units.
        let narrow = Packed::of(&symbol, 16);
        assert_eq!((narrow.size, narrow.units.len()), (4, 2));
    }

    /// Packing has to make the layout smaller, and it can't combine managed
    /// leaves.
    #[test]
    fn preserves_layout_when_packing_saves_nothing() {
        let classes = [Class::fixed(8), Class::fixed(8)];
        assert_eq!(Packed::of(&classes, 64), Packed::plain(&classes, 64));
        let claims = [Class::fixed(1), Class::Natural, Class::Natural];
        assert_eq!(Packed::of(&claims, 64), Packed::plain(&claims, 64));
    }
}
