//! Reference counts and allocation without a call, for the common case. What
//! remains is after the function, like the slow paths of arithmetic, and saves
//! every register that it changes.
use super::{
    BELOW_EQUAL, Code, EQUAL, LESS, LESS_EQUAL, Loc, Mask, Memory, REGS, RESULT, SCRATCH, WORDS,
};
use crate::runtime::{Own, RECORDS, SMALL_MAX, STRESS};
use faun_tiny::ssa::{Host, Val, narrow, wide};

/// Where the count of a list or a record is. Its kind comes next.
pub(crate) const COUNT: i32 = -8;
/// Where the kind of a list or a record is.
pub(crate) const KIND: i32 = -4;
/// Where the size of the storage of a list is.
pub(crate) const SIZE: i32 = -16;
/// Where the kind of a record says how many words it has.
pub(crate) const RECORD_WORDS: i32 = -1;
/// Where a record says which constructor it has, if its type has others.
pub(crate) const TAG: i32 = -2;
/// The most fields for which the kind of a record has the mask.
const MASKED: usize = 16;
/// The bits of the kind for that.
const FIELDS: u32 = (1 << MASKED) - 1;
/// The kind of a record, above how many words it has.
const RECORD: usize = 0x40;
/// The same if the mask comes after the fields instead.
const WIDE: usize = 0x80;

const RETURNED: Loc = Loc::Reg(RESULT);

/// The end of a value's life, after the function.
pub(super) struct Dead {
    value: u8,
    rest: Rest,
    test: u32,
    end: u32,
    live: Mask,
}

/// What to do with a value that `Dead` describes.
enum Rest {
    /// Release it if that was the last reference. A list can be large.
    Drop { list: bool },
    /// Count a reference for each field in a mask, and one less for the record.
    /// If the record has large numbers among `numbers`, take this slow path.
    Share {
        taken: u16,
        numbers: u16,
        path: u32,
        new: Option<Shape>,
    },
}

/// A new record in place of one that others refer to: its words and the fields to copy.
#[derive(Clone, Copy)]
struct Shape {
    words: u8,
    kept: u16,
}

impl Code {
    /// Do an operation that only counts, if the value is in a register.
    pub(super) fn count(&mut self, op: Host, v: Val) -> bool {
        let home = self.homes.read(v, 0);
        if op == Host::Manage {
            self.manage(Self::source(home, RESULT), v);
            self.bring(home, RESULT);
            return true;
        }
        let Loc::Reg(value) = home else {
            return false;
        };
        let end = self.position();
        match op {
            Host::Hold => self.raise(value),
            Host::Drop => self.give_back(value, !self.homes.ty(v).is_record()),
            _ => return false,
        }
        if self.homes.ty(v).can_fail() {
            self.jump(Some(LESS_EQUAL), end);
            self.compare_words(Loc::Reg(value), Loc::Num(0));
        }
        true
    }

    fn give_back(&mut self, value: u8, list: bool) {
        let end = narrow(self.position());
        let test = narrow(self.lower(value));
        self.dead.push(Dead {
            value,
            rest: Rest::Drop { list },
            test,
            end,
            live: self.homes.live,
        });
    }

    /// A dead register that this function already changes.
    fn spare_word(&self) -> Option<u8> {
        let available = WORDS & !self.homes.live & self.homes.written;
        available.checked_ilog2().map(|r| u8::try_from(r).unwrap())
    }

    /// Note which words of the items in a list are pointers.
    pub(super) fn manage(&mut self, list: u8, v: Val) {
        let ty = self.homes.ty(v);
        match i32::from(ty.pointers()) {
            0 => self.set_kind(list, 1),
            // Some items may already have a large number.
            pointers => {
                let words = i32::from(ty.stride() / 8);
                self.add_kind(list, 3 | words << 4 | pointers << 16);
            }
        }
    }

    /// An item moved out earlier has left zero in its slot. An error is negative.
    pub(crate) fn drop_pointer(&mut self, list: Val, index: Val, field: u8) {
        let value = self.spare_word().unwrap_or(RESULT);
        let end = self.position();
        self.give_back(value, !self.homes.ty(list).has_records());
        self.jump(Some(LESS_EQUAL), end);
        self.compare_words(Loc::Reg(value), Loc::Num(0));
        let (at, _) = self.item(list, index, field);
        self.load(Loc::Reg(value), at, 8);
        self.locate(list, index);
    }

    /// Release a record without the fields in `taken`. Those in `numbers`
    /// need a count only if they are large.
    pub(super) fn release_rest(&mut self, v: Val, taken: u16, numbers: u16) -> bool {
        if STRESS {
            return false;
        }
        let home = self.homes.read(v, 0);
        let Some(value) = home.register().or_else(|| self.spare_word()) else {
            return false;
        };
        let end = self.position();
        self.free_record(value);
        let others = self.unless_without(value, FIELDS & !u32::from(taken));
        let test = narrow(self.check_private(value));
        self.dead.push(Dead {
            value,
            rest: Rest::Share {
                taken,
                numbers,
                path: narrow(self.slow.len()),
                new: None,
            },
            test,
            end: narrow(end),
            live: self.homes.live,
        });
        let operands = [Loc::Reg(value), Loc::Num(taken.into()), Loc::None];
        self.leave_with(Host::ReleaseRest, operands, Loc::None, end, &[others], 0);
        self.bring(home, value);
        true
    }

    /// Release a record without the fields in `taken`, and use its memory for one with
    /// so many words. If something else refers to it, they get their own, with a copy
    /// of the fields in `kept`.
    pub(super) fn renew(&mut self, v: Val, [taken, numbers, kept]: [u16; 3], words: u8) {
        let home = self.homes.read(v, 0);
        let end = self.position();
        let value = home.register().unwrap_or(RESULT);
        let kind = self.homes.renew_kind.take();
        let tests = if STRESS {
            [self.back(None), 0]
        } else if let Some(header) = kind {
            [self.unless_header(value, header), 0]
        } else {
            let children = FIELDS & !u32::from(taken);
            let bits = (0xbf00_0000 | children).cast_signed();
            let other = self.unless_kind(value, bits, i32::from(words) << 24);
            let shared = self.check_private(value);
            if home == Loc::Reg(value) {
                self.dead.push(Dead {
                    value,
                    rest: Rest::Share {
                        taken,
                        numbers,
                        path: narrow(self.slow.len()),
                        new: Some(Shape { words, kept }),
                    },
                    test: narrow(shared),
                    end: narrow(end),
                    live: self.homes.live,
                });
                [other, 0]
            } else {
                [other, shared]
            }
        };
        self.bring(home, value);
        let operands = [Loc::Reg(value), Loc::Num(taken.into()), Loc::None];
        let more = i32::from(words) << 16 | i32::from(kept);
        self.leave_with(Host::Renew, operands, home, end, &tests, more);
        if let Some(header) = kind {
            self.slow.last_mut().unwrap().kind = header;
        }
    }

    pub(super) fn kind(mask: usize, fields: usize, tag: usize) -> i32 {
        u32::try_from((RECORD | fields) << 24 | tag << 16 | mask)
            .unwrap()
            .cast_signed()
    }

    /// Write the kind of a private record with at most 16 fields.
    pub(super) fn describe(&mut self, record: u8, mask: usize, fields: usize, tag: usize) {
        let kind = Loc::Num(Self::kind(mask, fields, tag));
        self.write_item(kind, Self::memory_at(record, KIND), 4);
    }

    /// Take a field out of a record that nothing else refers to, or count another
    /// reference to it.
    pub(super) fn take_field(&mut self, record: Val, field: u8, v: Val) -> bool {
        let Loc::Reg(base) = self.homes.read(record, 0) else {
            return false;
        };
        let from = Self::memory_at(base, 8 * i32::from(field));
        self.take_at(base, from, v, Some(field));
        true
    }

    /// The same for an item of a list.
    pub(super) fn take_item(&mut self, list: Val, (index, field): (Val, u8), v: Val) -> bool {
        let base = self.homes.read(list, 0);
        let index_home = self.homes.read(index, 0);
        let (Loc::Reg(base), Loc::Reg(_) | Loc::Num(_)) = (base, index_home) else {
            return false;
        };
        let (from, _) = self.item(list, index, field);
        self.take_at(base, from, v, None);
        self.locate(list, index);
        true
    }

    fn take_at(&mut self, base: u8, from: Memory, v: Val, field: Option<u8>) {
        self.give(v, RESULT);
        let end = self.position();
        self.raise(RESULT);
        self.jump(Some(LESS_EQUAL), end);
        self.compare_words(RETURNED, Loc::Num(0));
        let shared = self.position();
        self.jump(None, end);
        if let Some(i) = field.filter(|&i| usize::from(i) < MASKED) {
            self.clear_field(base, i);
        }
        // The mask of a record with many fields still has the bit.
        self.write_item(Loc::Num(0), from, 8);
        self.jump(Some(EQUAL ^ 1), shared);
        self.load(RETURNED, from, 8);
        self.compare_at(base, COUNT, 1, 4);
    }

    /// Put a record into the result register, with the first one from the list
    /// for its size.
    pub(super) fn allocate(&mut self, mask: usize, fields: usize, tag: usize) {
        let (kind, words) = if fields > MASKED {
            let mask = self.homes.number(i64::try_from(mask).unwrap());
            let last = 8 * i32::try_from(fields).unwrap();
            self.write_item(mask, Self::memory_at(RESULT, last), 8);
            ((WIDE | (fields + 1)) << 24, fields + 1)
        } else {
            ((RECORD | fields) << 24 | mask, fields)
        };
        assert!(words < 64);
        let header = (kind | tag << 16) << 32 | 1;
        let header = self.homes.number(i64::from_ne_bytes(header.to_ne_bytes()));
        self.write_item(header, Self::memory_at(RESULT, COUNT), 8);
        self.take_memory(i32::try_from(words).unwrap());
    }

    /// Take memory for a record that `Refill` makes later.
    pub(super) fn space(&mut self, v: Val, words: usize) {
        self.give(v, RESULT);
        self.write_item(Loc::Num(1), Self::memory_at(RESULT, COUNT), 4);
        self.take_memory(i32::try_from(words).unwrap());
    }

    fn take_memory(&mut self, words: i32) {
        let end = self.position();
        let empty = self.pop(RECORDS + 8 * words);
        let operands = [Loc::Num(words), Loc::None, Loc::None];
        self.leave_with(Host::Fresh, operands, RETURNED, end, &[empty], 0);
    }

    /// Replace a record that others refer to with a new one.
    fn copy_kept(&mut self, record: u8, Shape { words, mut kept }: Shape) {
        self.copy(Loc::Reg(record), RETURNED);
        while kept != 0 {
            let at = 8 * i32::try_from(kept.trailing_zeros()).unwrap();
            self.write_item(Loc::Reg(SCRATCH), Self::memory_at(RESULT, at), 8);
            self.load(Loc::Reg(SCRATCH), Self::memory_at(record, at), 8);
            kept &= kept - 1;
        }
        self.write_item(Loc::Num(1), Self::memory_at(RESULT, COUNT), 4);
        self.take_memory(words.into());
    }

    /// Jump away if a record has any of the counted fields in `bits`, or may have them.
    fn unless_without(&mut self, record: u8, bits: u32) -> usize {
        let test = self.back(Some(EQUAL ^ 1));
        self.test_kind(record, (bits | 1 << 31).cast_signed());
        test
    }

    /// What `lower` leaves for later, when a count was 1 or belongs to a literal.
    pub(super) fn last_drops(&mut self) {
        let mut dead = std::mem::take(&mut self.dead);
        for x in &dead {
            let (mut end, first) = (wide(x.end), Loc::Reg(REGS[0]));
            let list = match x.rest {
                Rest::Drop { list } => list,
                Rest::Share {
                    taken,
                    numbers,
                    path,
                    new,
                } => {
                    self.jump(None, end);
                    if let Some(shape) = new {
                        let live = std::mem::replace(&mut self.homes.live, x.live);
                        self.copy_kept(x.value, shape);
                        self.homes.live = live;
                        end = self.position();
                    }
                    self.share_fields(x.value, taken & !numbers, end);
                    if numbers != 0 {
                        let large = self.unless_without(x.value, numbers.into());
                        self.slow[wide(path)].tests[1] = narrow(large);
                    }
                    self.patch(wide(x.test), self.position());
                    continue;
                }
            };
            let saved = self.kept(x.live) & 1 << REGS[0] | self.saved(0);
            self.jump(None, end);
            self.restore(saved);
            self.call(Own::Release);
            self.copy(first, Loc::Reg(x.value));
            self.save(saved);
            self.free_childless(x.value, list, end);
            self.jump(Some(LESS), end);
            self.patch(wide(x.test), self.position());
        }
        dead.clear();
        self.dead = dead;
    }

    /// Free a value without children, or go on to the code that follows.
    fn free_childless(&mut self, value: u8, list: bool, end: usize) {
        let release = self.position();
        // Freeing an object uses the result register for its size.
        if value == RESULT || STRESS && !list {
            return;
        }
        self.jump(None, end);
        if list {
            self.free(value, release);
            self.jump(Some(EQUAL ^ 1), release);
            self.compare_at(value, COUNT, 1, 8);
        } else {
            self.free_record(value);
            let children = self.unless_without(value, FIELDS);
            self.patch(children, release);
        }
    }

    /// Release a record that others refer to, but keep a reference to some fields.
    fn share_fields(&mut self, record: u8, mut fields: u16, end: usize) {
        while fields != 0 {
            let i = i32::try_from(fields.trailing_zeros()).unwrap();
            let next = self.position();
            self.raise(RESULT);
            self.jump(Some(LESS_EQUAL), next);
            self.compare_words(RETURNED, Loc::Num(0));
            self.load(RETURNED, Self::memory_at(record, 8 * i), 8);
            fields &= fields - 1;
        }
        // Everything in a constant is constant too.
        let test = self.lower(record);
        self.patch(test, end);
    }

    /// Jump if the size in a register is above that of the small objects.
    pub(crate) fn jump_if_large(&mut self, size: u8, target: usize) {
        self.jump(Some(BELOW_EQUAL ^ 1), target);
        let most = if STRESS { 0 } else { SMALL_MAX };
        self.compare_words(Loc::Reg(size), Loc::Num(most));
    }
}
