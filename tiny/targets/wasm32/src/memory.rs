//! Records, lists and reference counts. Helpers do all but the plainest of this.
use crate::emit::Code;
use crate::encode::{
    EMPTY, END, IF, LOAD, LOAD_DOUBLE, OR, SHL, STORE, STORE_DOUBLE, STORE_HALF, WRAP, load, store,
};
use crate::module::DATA;
use crate::runtime::{NEW_RECORD, Own};
use faun_tiny::ssa::{Host, Inst, Repr, Ssa, Val, literal};

/// Where the kind of a list or a record is.
const KIND: i32 = -4;
/// Where a record says which constructor it has, if its type has others.
const TAG: i32 = -2;
/// The most fields for which the kind of a record has the mask.
const MASKED: usize = 16;
/// The kind of a record, above how many words it has.
const RECORD: i64 = 0x40;
/// The same if the mask comes after the fields instead.
const WIDE: i64 = 0x80;

fn field(index: usize) -> i32 {
    8 * i32::try_from(index).unwrap()
}

impl Code {
    /// The instructions that read and write memory.
    pub(crate) fn data_instruction(&mut self, f: &Ssa, v: Val, inst: Inst) {
        match inst {
            Inst::Field(base, i) => {
                let i = usize::try_from(i).unwrap().checked_sub(self.tags(base));
                let width = if self.ty(v) == Repr::HALF { 4 } else { 8 };
                let (offset, size) = i.map_or((TAG, 1), |i| (field(i), width));
                self.push(base);
                self.load_value(v, offset, size);
            }
            Inst::Length(list) => {
                self.push(list);
                self.load_value(v, 0, 8);
            }
            Inst::Read(list, at, i) => self.read((list, at, i), v),
            Inst::MoveItem(list, at) => self.read((list, at, 0), v),
            Inst::Store(list, at, item, i) => self.store((list, at, i), item, None),
            Inst::StoreBytes(list, at, word) => self.store((list, at, 0), word, Some(8)),
            Inst::Replace(list, at, item, i) => {
                self.drop_slot(list, at, i);
                self.store((list, at, i), item, None);
            }
            Inst::Space(words) => {
                let words = i64::from(words) - i64::from(self.tags(v) != 0);
                self.body.number(words);
                self.finish_helper(NEW_RECORD, 1, &[1]);
                self.set(v);
            }
            Inst::Record(args) => self.record(v, f.args(args)),
            Inst::Refill(args, kept) => {
                let (&old, fields) = f.args(args).split_first().unwrap();
                self.refill(v, old, fields, kept);
            }
            _ => self.references(v, inst),
        }
    }

    /// How many of the fields of a record are in its header: its tag or none.
    pub(crate) fn tags(&self, record: Val) -> usize {
        usize::from(self.tagged.has(self.ty(record)))
    }

    /// Count or move references.
    fn references(&mut self, v: Val, inst: Inst) {
        match inst {
            Inst::Effect(op, x) if self.ty(x).number() => return self.count_number(op, x),
            Inst::Effect(Host::Manage, x) if self.ty(x).pointers() != 0 => {
                let ty = self.ty(x);
                // Some items may already have a large number.
                let kind = 3 | i64::from(ty.stride() / 8) << 4 | i64::from(ty.pointers()) << 16;
                self.keep(x);
                let to = self.body.address(KIND);
                self.keep(x);
                self.body.load(load(4, false), 4, KIND);
                self.body.number(kind);
                self.body.op(OR);
                return self.body.access(STORE_HALF, 4, to);
            }
            Inst::Effect(op, x) => self.helper(op, &[x], &[]),
            Inst::ReleaseRest(x, taken, _) => {
                let taken = taken >> self.tags(x);
                self.helper(Host::ReleaseRest, &[x], &[taken.into()]);
            }
            Inst::Renew(x, taken, _, kept, words) => {
                let tags = self.tags(x);
                let words = i64::from(words) - i64::from(tags != 0);
                let shape = words << 16 | i64::from(kept >> tags);
                self.helper(Host::Renew, &[x], &[(taken >> tags).into(), shape]);
                // The new record can be elsewhere.
                return self.set(x);
            }
            Inst::TakeField(x, i) => {
                let i = i64::from(i) - i64::from(self.tags(x) != 0);
                self.helper(Host::TakeField, &[x], &[i]);
            }
            Inst::TakeItem(x, at, i) => self.helper(Host::TakeItem, &[x, at], &[i.into()]),
            Inst::Vacate(x, at, i) => self.helper(Host::Vacate, &[x, at], &[i.into()]),
            _ => unreachable!("{inst:?}"),
        }
        self.set_word(v);
    }

    /// Count a reference to a number, if it's large.
    fn count_number(&mut self, op: Host, x: Val) {
        if self.small(x) {
            return;
        }
        let routine = match op {
            Host::Hold => Own::HoldNumber,
            Host::Drop => Own::DropNumber,
            _ => Own::PinNumber,
        };
        self.large(x);
        self.body.ops(&[IF, EMPTY]);
        self.keep(x);
        self.finish_helper(routine, 1, &[]);
        self.set(Val::NONE);
        self.body.op(END);
    }

    /// Read a value at an offset from the address on the stack.
    fn load_value(&mut self, v: Val, offset: i32, size: u8) {
        let signed = self.ty(v).unborrowed() == Repr::INT;
        let op = if self.float(v) {
            LOAD_DOUBLE
        } else {
            load(size, signed)
        };
        self.body.load(op, size, offset);
        self.set(v);
    }

    /// Push the address of an item. Return the offset that remains, and the item's size.
    /// Items follow the length, which has index -1.
    fn item(&mut self, (list, at, i): (Val, Val, u8)) -> (i32, u8) {
        let unit = self.ty(list).unit();
        let (first, size) = if i > 0 && self.ty(list).stride() == 1 {
            (8, i) // A wider number.
        } else {
            (8 + i32::from(unit) * i32::from(i), unit)
        };
        self.push(list);
        match self.known(at) {
            Some(-1) if i == 0 => (0, 8),
            Some(n @ -8..0x10_0000) => {
                let n = i32::try_from(n).unwrap();
                (first + i32::from(unit) * n, size)
            }
            _ => {
                self.push(at);
                if unit > 1 {
                    self.body.number(unit.trailing_zeros().into());
                    self.body.op(SHL);
                }
                self.body.op(crate::encode::ADD);
                (first, size)
            }
        }
    }

    fn read(&mut self, place: (Val, Val, u8), v: Val) {
        let (offset, size) = self.item(place);
        self.load_value(v, offset, size);
    }

    fn store(&mut self, place: (Val, Val, u8), item: Val, width: Option<u8>) {
        let (offset, size) = self.item(place);
        let size = width.unwrap_or(size);
        let to = self.body.address(offset);
        self.store_value(item, size, to);
        // The list has to know that it has a large number.
        let (list, at, i) = place;
        if self.known(at) != Some(-1) && !self.small(item) {
            let words = i64::from(self.ty(list).stride() / 8);
            self.mark(Own::MarkItems, list, item, 3 | words << 4 | 256 << i);
        }
    }

    fn store_value(&mut self, v: Val, size: u8, to: u32) {
        if self.float(v) && self.known(v).is_none() {
            self.push(v);
            self.body.access(STORE_DOUBLE, 8, to);
        } else {
            self.push_word(v);
            self.body.access(store(size), size, to);
        }
    }

    /// Note that a list or a record has a large number.
    fn mark(&mut self, routine: Own, to: Val, item: Val, more: i64) {
        self.large(item);
        self.body.ops(&[IF, EMPTY]);
        self.keep(to);
        self.finish_helper(routine, 1, &[0, more]);
        self.set(Val::NONE);
        self.body.op(END);
    }

    /// Give back a large number or a pointer in a list, before another takes its place.
    fn drop_slot(&mut self, list: Val, at: Val, i: u8) {
        if self.ty(list).pointers() >> i & 1 != 0 {
            let (offset, _) = self.item((list, at, i));
            self.body.load(LOAD, 8, offset);
            self.finish_helper(Host::Drop, 1, &[]);
        } else {
            self.helper(Own::DropSlot, &[list, at], &[i.into()]);
        }
        self.set(Val::NONE);
    }

    /// Which fields of a record to count. Large numbers are marked later.
    fn mask(&self, fields: &[Val]) -> i64 {
        let counted = |&&x: &&Val| self.ty(x).pointer() && self.ty(x).counted();
        let fields = fields.iter().enumerate();
        let bits = fields.filter(|(_, x)| counted(x)).map(|(i, _)| 1 << i);
        bits.fold(0, |all, bit: i64| all | bit)
    }

    /// A record in new memory.
    fn record(&mut self, v: Val, args: &[Val]) {
        let (tag, fields) = args.split_at(self.tags(v));
        let mask = self.mask(fields);
        let (kind, words) = if fields.len() > MASKED {
            (WIDE << 24, fields.len() + 1)
        } else {
            (RECORD << 24 | mask, fields.len())
        };
        assert!(words < 64);
        let words = i64::try_from(words).unwrap();
        let known = tag.first().and_then(|&x| self.known(x)).unwrap_or(0);
        self.body.number(words);
        self.body
            .number((kind | words << 24 | known << 16) << 32 | 1);
        self.finish_helper(NEW_RECORD, 2, &[]);
        self.fill(v, tag, fields, 0);
        if fields.len() > MASKED {
            self.keep(v);
            self.body.op(WRAP);
            self.body.number(mask);
            let to = field(fields.len()).cast_unsigned();
            self.body.access(STORE, 8, to);
        }
        self.mark_large(v, fields);
    }

    /// A record in the memory of an old one, which can have some of the fields already.
    fn refill(&mut self, v: Val, old: Val, args: &[Val], kept: u16) {
        let (tag, fields) = args.split_at(self.tags(v));
        let words = i64::try_from(fields.len()).unwrap();
        let known = tag.first().and_then(|&x| self.known(x)).unwrap_or(0);
        let kind = (RECORD | words) << 24 | known << 16 | self.mask(fields);
        self.push(old);
        let local = self.local(v);
        self.body.set(local);
        self.body.get(local);
        let to = self.body.address(KIND);
        self.body.number(kind);
        self.body.access(STORE_HALF, 4, to);
        self.keep(v);
        self.fill(v, tag, fields, kept >> tag.len());
        self.mark_large(v, fields);
    }

    /// Write the fields of the record on the stack, except those with bits in `kept`, and
    /// a tag that isn't constant.
    fn fill(&mut self, v: Val, tag: &[Val], fields: &[Val], kept: u16) {
        let local = self.local(v);
        self.body.set(local);
        if let Some(&x) = tag.first().filter(|&&x| self.known(x).is_none()) {
            self.body.get(local);
            let to = self.body.address(TAG);
            self.store_value(x, 1, to);
        }
        for (i, &x) in fields.iter().enumerate() {
            if kept >> i.min(15) & 1 == 0 {
                self.body.get(local);
                let to = self.body.address(field(i));
                self.store_value(x, 8, to);
            }
        }
    }

    fn mark_large(&mut self, v: Val, fields: &[Val]) {
        for (i, &x) in (0..).zip(fields) {
            if !self.small(x) {
                self.mark(Own::MarkField, v, x, i);
            }
        }
    }

    pub(crate) fn literal(&mut self, v: Val, inst: Inst, words: &[i64]) {
        let ty = self.ty(v);
        if ty.is_record() {
            // A constructor without fields and the zeros after it, or one that nothing reads.
            let (tag, fields) = words.split_at(self.tags(v));
            let header = tag
                .first()
                .map_or(-1, |tag| tag << 48 | i64::from(u32::MAX));
            self.constant(v, header, fields, 0);
        } else if matches!(inst, Inst::Literal(..)) {
            let at = literal(&mut self.data, words, ty.unit());
            self.body.number(DATA + i64::try_from(at).unwrap());
            self.set(v);
        } else if ty.exact() {
            self.data.extend((-1i64).to_le_bytes());
            let size = i64::try_from(words.len()).unwrap();
            self.constant(v, size, words, 1 << 62);
        } else {
            self.body.number(words[0]);
            self.set_word(v);
        }
    }

    /// Put words in the data of the program. The value is the address after the first.
    fn constant(&mut self, v: Val, first: i64, words: &[i64], tag: i64) {
        let words = std::iter::once(&first).chain(words);
        let start = self.data.len() + if tag == 0 { 8 } else { 0 };
        self.data.extend(words.flat_map(|word| word.to_le_bytes()));
        self.body.number(tag + DATA + i64::try_from(start).unwrap());
        self.set(v);
    }
}
