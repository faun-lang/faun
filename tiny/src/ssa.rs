//! One finished function. Every block takes parameters, and the entry
//! block's are the function's. An instruction defines one value unless
//! it only adjusts a reference count.
//!
//! A value is one 64-bit word. [`Repr`] says how to read it.
use crate::check::{
    BOOL, BYTES, COMPACT, END_PACKED, END_RECORD, F64, FLAGS, HALVES, INT, LAST, NAT, NOTHING, NUM,
    PACKED, PLAIN, RECORD, RESULT, SHORTS, TEXT, TEXTS, TRY, Ty, U8, U16, U32, U64, payload,
};
use std::ops::{Add, Range};

/// How many words a Faun call passes in registers on both targets.
pub const REGISTER_ARGUMENTS: usize = 7;
/// How many words a Faun call returns in registers on both targets.
pub const REGISTER_RESULTS: usize = 4;
/// The most values that a function can return.
pub const RESULTS: usize = 8;

macro_rules! index {
    ($(#[$doc:meta] $name:ident)*) => {$(
        #[$doc]
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u32);

        impl $name {
            #[inline]
            pub const fn new(index: usize) -> Self {
                Self(narrow(index))
            }
            #[inline]
            pub fn index(self) -> usize {
                wide(self.0)
            }
        }
    )*};
}
index! {
    /// A machine word.
    Val
    /// A run of instructions with one way out.
    BlockId
    /// One specialization of a definition.
    FunId
}

impl Val {
    // For a conservative set of values. Numbers 64 apart share a bit.
    #[must_use]
    pub const fn bit(self) -> u64 {
        1u64.wrapping_shl(self.0)
    }

    /// For an exact set of parameters. No other value has a bit.
    pub(crate) fn parameter(self) -> u64 {
        1u64.checked_shl(self.0).unwrap_or(0)
    }

    /// Marks an instruction without a result.
    pub const NONE: Self = Self(u32::MAX);
}

/// Parameters have consecutive numbers.
impl Add<usize> for Val {
    type Output = Self;
    #[inline]
    fn add(self, n: usize) -> Self {
        Self::new(self.index() + n)
    }
}

/// Shortens an index. Code that fills an array checks its final length with [`fits`].
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "bounded by fits"
)]
#[inline]
#[must_use]
pub const fn narrow(index: usize) -> u32 {
    debug_assert!(index <= u32::MAX as usize);
    index as u32
}

/// Checks that every index into an array of this length can be narrowed.
///
/// # Panics
/// If the length needs more than 32 bits.
pub fn fits(len: usize) {
    assert!(u32::try_from(len).is_ok(), "the program is too large");
}

/// Undoes [`narrow`].
#[expect(clippy::missing_panics_doc, reason = "usize has at least 32 bits")]
#[inline]
#[must_use]
pub fn wide(index: u32) -> usize {
    usize::try_from(index).unwrap()
}

/// A concrete checker type, or a marker for a forward or diverging call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Repr(u16);

impl Default for Repr {
    fn default() -> Self {
        Self::WORD
    }
}

impl Repr {
    pub const BOOL: Self = Self::of(BOOL);
    pub const U8: Self = Self::of(U8);
    pub const U16: Self = Self::of(U16);
    pub const U32: Self = Self::of(U32);
    pub const INT: Self = Self::of(INT);
    pub const NAT: Self = Self::of(NAT);
    /// An integer known to fit below 2^61, usable as any type of integer.
    pub const NUMERAL: Self = Self::of(NUM);
    pub const DOUBLE: Self = Self::of(F64);
    /// Four doubles in one register. No call can keep a vector for later.
    pub const DOUBLES: Self = Self(0x7ffd);
    /// 16 numbers of 16 bits. Reading them from a list of bytes widens each, and
    /// writing them there takes the lower halves, if the rest is zero.
    pub const SHORTS: Self = Self(0x7ffc);
    /// The result of a call that doesn't return.
    pub const NEVER: Self = Self(0x7ffe);
    pub(crate) const PENDING: Self = Self(0x7fff);
    /// A wrapping machine word, including a length or an index that the
    /// compiler counts itself. A value of a narrower type is one too.
    pub const WORD: Self = Self::of(U64);
    /// Half a word, including the tag of a cell.
    pub const HALF: Self = Self::of(U32);
    /// The zero in place of a field that a constructor doesn't have.
    pub(crate) const MISSING: Self = Self::of(NOTHING);

    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "ordinary and packed types fit in 15 bits"
    )]
    pub(crate) const fn of(ty: Ty) -> Self {
        debug_assert!(ty <= LAST || (ty >= PACKED && ty <= END_PACKED));
        Self(ty as u16)
    }

    /// A packed list whose words have a width has a number of its own here.
    #[inline]
    pub(crate) fn ty(self) -> Ty {
        Ty::from(self.0 & 0x7fff)
    }

    /// The image owns a literal. The caller owns a borrowed parameter.
    /// Neither needs a release in this function.
    pub(crate) const fn borrowed(self) -> Self {
        Self(self.0 | 0x8000)
    }

    /// A field keeps its representation when it moves into an owned record.
    pub(crate) const fn owned(self) -> Self {
        Self(self.0 & 0x7fff)
    }

    pub(crate) const fn is_borrowed(self) -> bool {
        self.0 >= 0x8000
    }

    /// What each lane of a vector has.
    #[must_use]
    pub const fn lane(self) -> Option<Self> {
        match self {
            Self::DOUBLES => Some(Self::DOUBLE),
            Self::SHORTS => Some(Self::U16),
            _ => None,
        }
    }

    /// Whether it goes in a register for doubles, as every vector does.
    #[must_use]
    pub fn float(self) -> bool {
        self == Self::DOUBLE || self.lane().is_some()
    }

    /// Whether a list or a record can be a number that stands for an error. Lists
    /// of flat records have no type of their own for that. A result whose value
    /// has no type yet is a plain `RESULT`.
    #[must_use]
    pub fn can_fail(self) -> bool {
        let ty = self.ty();
        payload(ty).is_some() || ty == RESULT || (PACKED..=END_PACKED).contains(&ty)
    }

    /// Whether a value is certain to be a record, or a result with one.
    #[must_use]
    pub fn is_record(self) -> bool {
        let ty = self.ty();
        (RECORD..RESULT).contains(&payload(ty).unwrap_or(ty))
    }

    /// A number of any size.
    #[must_use]
    pub fn exact(self) -> bool {
        matches!(self.ty(), INT | NAT)
    }

    /// A number of any size, also as the value of a result.
    #[must_use]
    pub fn number(self) -> bool {
        matches!(self.ty() & !TRY, INT | NAT)
    }

    /// The type of a number, whether or not something else keeps it alive.
    #[must_use]
    pub fn unborrowed(self) -> Self {
        if self.number() { self.owned() } else { self }
    }

    pub(crate) fn packed(self) -> bool {
        (PACKED..=END_PACKED).contains(&self.ty())
    }

    /// Which records a list has side by side, if they have no pointers and their fields
    /// don't have a width yet.
    pub(crate) fn kind(self) -> Option<usize> {
        let kind = self.ty().checked_sub(PLAIN)? >> 3;
        self.packed().then_some(wide(kind))
    }

    /// Leave only the fields with these bits in each packed item.
    pub(crate) fn keep_fields(&mut self, mask: u8) {
        let n = mask.count_ones().max(1);
        let ty = if self.pointers() == 0 {
            self.ty() & !7 | n
        } else {
            let kept = (0..8).filter(|i| mask >> i & 1 != 0).zip(0..);
            let pointers = kept.map(|(i, to)| Ty::from(self.pointers() >> i & 1) << to);
            PACKED + (pointers.sum::<Ty>() << 3) + n
        };
        self.0 = self.0 & 0x8000 | Self::of(ty).0;
    }

    /// All fields of a packed item have the same width.
    pub(crate) fn compact(&mut self, bytes: u8) {
        if let 1 | 2 | 4 = bytes {
            let list = Self::of(COMPACT + (self.ty() & 7) + (bytes.ilog2() << 3));
            self.0 = self.0 & 0x8000 | list.0;
        }
    }

    /// The size of an indexed field, or of a scalar list item.
    #[must_use]
    pub fn unit(self) -> u8 {
        if let COMPACT..PLAIN = self.ty() {
            return 1 << (self.0 >> 3 & 3);
        }
        let ty = self.ty();
        match payload(ty).unwrap_or(ty) {
            FLAGS | BYTES | TEXT => 1,
            SHORTS => 2,
            HALVES => 4,
            _ => 8,
        }
    }

    /// How many bytes an item takes in this list.
    #[must_use]
    pub fn stride(self) -> u8 {
        if self.packed() {
            (self.0.to_le_bytes()[0] & 7) * self.unit()
        } else {
            self.unit()
        }
    }

    /// The words of an item that are pointers, if several are side by side.
    #[must_use]
    pub fn pointers(self) -> u8 {
        if (PACKED..COMPACT).contains(&self.ty()) {
            ((self.ty() - PACKED) >> 3).to_le_bytes()[0] & 0x7f
        } else {
            0
        }
    }

    /// The same value if it can also be 0, in a word that only other constructors use.
    pub(crate) fn optional(self) -> Self {
        if !self.pointer() || self.can_fail() {
            return self;
        }
        // Every list is a pointer.
        let ty = crate::check::result(self.ty()).unwrap_or(TRY + TEXTS);
        let repr = Self::of(ty);
        if self.is_borrowed() {
            repr.borrowed()
        } else {
            repr
        }
    }

    /// An integer that wraps at a fixed width.
    #[must_use]
    pub fn wraps(self) -> bool {
        matches!(self.ty(), U8 | U16 | U32 | U64)
    }
}

/// Immediate arguments following the SSA operands of a runtime call.
pub type Constants = [Option<u16>; 2];

/// Find the call whose results go straight to the caller.
#[must_use]
pub fn returned_call(code: &[(Val, Inst)], results: &[Val]) -> Option<usize> {
    let mut last = code
        .iter()
        .enumerate()
        .rev()
        .filter(|c| !matches!(c.1.1, Inst::Num(_)));
    for (i, x) in results.iter().enumerate().skip(1).rev() {
        if !matches!(last.next(), Some((_, (v, Inst::Result(k)))) if v == x && wide(*k) == i) {
            return None;
        }
    }
    let (i, &(v, Inst::Call(..) | Inst::Host(..))) = last.next()? else {
        return None;
    };
    (v == *results.first()?).then_some(i)
}

/// A function. The first block is the entry.
#[derive(Debug, Default, Clone)]
pub struct Ssa {
    /// The representation of each value, by its number.
    pub repr: Vec<Repr>,
    pub blocks: Vec<Block>,
    /// The instructions of every block, each with the value it defines.
    pub code: Vec<(Val, Inst)>,
    /// What each [`Args`] refers to.
    pub operands: Vec<Val>,
    pub literals: Vec<i64>,
    /// The status of a result in parts, and each field that is only a literal
    /// if the status is an error.
    pub absent: Vec<(Val, Val)>,
    /// The bounds of each value, by its number, once the function is finished.
    pub ranges: Vec<crate::range::Range>,
    /// The tighter bounds that tests give, in the order of their first blocks.
    pub tested: Vec<crate::range::Tested>,
    /// How control reaches each block, once the bounds of numbers are known.
    pub incoming: Vec<crate::range::Incoming>,
    /// Run once at startup and keep the result.
    pub constant: bool,
    /// Whether it has vectors.
    pub vectors: bool,
    /// Whether it needs a frame of its own, because it changes to another stack.
    pub framed: bool,
}

impl Ssa {
    /// The first value from `at` in block `i` on, or the next new one.
    fn next_value(&self, i: usize, at: usize) -> Val {
        let own = self.code[at..self.blocks[i].range().end].iter();
        let x = own.map(|c| c.0).find(|&v| v != Val::NONE);
        let after = || {
            self.blocks[i + 1..]
                .iter()
                .flat_map(|b| b.params().chain(self.code[b.range()].iter().map(|c| c.0)))
                .find(|&v| v != Val::NONE)
        };
        x.or_else(after)
            .unwrap_or_else(|| Val::new(self.repr.len()))
    }

    /// Read other values instead. Each keeps its definition.
    pub(crate) fn rename(&mut self, to: impl Fn(Val) -> Val) {
        for (_, inst) in &mut self.code {
            inst.rename(&to);
        }
        for v in &mut self.operands {
            *v = to(*v);
        }
        for (status, field) in &mut self.absent {
            (*status, *field) = (to(*status), to(*field));
        }
        for block in &mut self.blocks {
            if let End::Branch(v, ..) = &mut block.end {
                *v = to(*v);
            }
        }
    }

    /// Point jumps past the block `last` as many blocks further.
    pub(crate) fn move_targets(&mut self, last: usize, count: usize) {
        for block in &mut self.blocks {
            block.end.each_target(|to| {
                if to.index() > last {
                    *to = BlockId::new(to.index() + count);
                }
            });
        }
    }

    /// Make room for an instruction at `at` in block `i`. Return the value it defines.
    /// Later values are numbered after it.
    pub(crate) fn make_room(&mut self, i: usize, at: usize) -> Val {
        let x = self.next_value(i, at);
        self.insert_value(x, Repr::WORD);
        for (b, block) in self.blocks.iter_mut().enumerate() {
            // A loop's header can come from elsewhere in the code.
            if b == i {
                block.code.end += 1;
            } else if block.code.start >= narrow(at) {
                block.code.start += 1;
                block.code.end += 1;
            }
        }
        self.code.insert(at, (x, Inst::Argc));
        x
    }

    /// Give the destination for a record its own parameter.
    pub(crate) fn destination(&mut self, repr: Repr) -> Val {
        let x = Val::new(self.arity());
        self.insert_value(x, repr);
        self.blocks[0].params.end += 1;
        x
    }

    fn insert_value(&mut self, x: Val, repr: Repr) {
        let moved = |v: Val| if v != Val::NONE && v >= x { v + 1 } else { v };
        self.rename(moved);
        for t in &mut self.tested {
            t.v = moved(t.v);
        }
        for (v, _) in &mut self.code {
            *v = moved(*v);
        }
        for block in &mut self.blocks {
            if block.params.start >= narrow(x.index()) {
                block.params.start += 1;
                block.params.end += 1;
            }
        }
        self.repr.insert(x.index(), repr);
        if !self.ranges.is_empty() {
            self.ranges.insert(x.index(), crate::range::Range::ANY);
        }
    }

    /// In the current block a value and its definition are the same
    /// distance from the end. Check the name in case of a parameter or gap.
    pub(crate) fn definition(&self, v: Val) -> Option<Inst> {
        let distance = self.repr.len().checked_sub(v.index())?;
        let &(x, inst) = self.code.get(self.code.len().checked_sub(distance)?)?;
        (x == v).then_some(inst)
    }

    /// The definition of a value in any block before the current one.
    pub(crate) fn earlier(&self, v: Val) -> Option<Inst> {
        let at = self.code.binary_search_by_key(&v, |c| c.0).ok()?;
        Some(self.code[at].1)
    }

    fn producer(&self, v: Val) -> Option<(Host, &[Val])> {
        let Inst::Host(op, args) = self.earlier(v)? else {
            return None;
        };
        Some((op, self.args(args)))
    }

    /// The list that the second of two lists to join is from, and where it starts there,
    /// if it goes to the end.
    fn rest(&self, lists: &[Val]) -> Option<[Val; 2]> {
        if let &[_, list, start, count] = lists {
            let Inst::Binary(Bin::Sub, size, n) = self.earlier(count)? else {
                return None;
            };
            let whole = matches!(self.earlier(size)?, Inst::Length(x) if x == list);
            return (whole && n == start).then_some([list, start]);
        }
        let (Host::Suffix, rest) = self.producer(lists[1])? else {
            return None;
        };
        rest.try_into().ok()
    }

    /// Reordering a prefix leaves the suffix in place. Joining the halves
    /// in the other order rotates the whole list.
    pub(crate) fn rejoin(&mut self, lists: Args) -> Option<Inst> {
        let lists = self.args(lists);
        let (op, args) = self.producer(lists[0])?;
        if let (Host::Suffix, &[xs, by]) = (op, args) {
            let (Host::Prefix, &[list, n, size]) = self.producer(lists[1])? else {
                return None;
            };
            ((xs, by) == (list, n)).then_some(())?;
            return Some(Inst::Host(Host::Rotate, self.arguments([xs, size, by])));
        }
        if !matches!(op, Host::Reverse | Host::Rotate) {
            return None;
        }
        let (Host::Prefix, &[xs, n, _]) = self.producer(args[0])? else {
            return None;
        };
        (self.rest(lists)? == [xs, n]).then_some(())?;
        let args = match *args {
            [_, end] => self.arguments([xs, end]),
            [_, end, by] => self.arguments([xs, end, by]),
            _ => unreachable!(),
        };
        Some(Inst::Host(op, args))
    }

    /// Start another function with the same memory.
    pub(crate) fn clear(&mut self) {
        self.repr.clear();
        self.blocks.clear();
        self.code.clear();
        self.operands.clear();
        self.literals.clear();
        self.absent.clear();
        self.vectors = false;
    }

    /// Leave room for this many values, and for fewer of what a function has less of.
    pub(crate) fn reserve(&mut self, values: usize) {
        self.repr.reserve(values);
        self.blocks.reserve(values / 4);
        self.code.reserve(values);
        self.operands.reserve(values / 2);
        self.literals.reserve(values / 8);
    }

    #[must_use]
    pub fn arity(&self) -> usize {
        self.blocks[0].params.len()
    }

    #[inline]
    #[must_use]
    pub fn args(&self, args: Args) -> &[Val] {
        &self.operands[args.range()]
    }

    #[inline]
    pub(crate) fn arguments(&mut self, values: impl IntoIterator<Item = Val>) -> Args {
        let start = self.operands.len();
        self.operands.extend(values);
        Args::new(start..self.operands.len())
    }

    /// Use the final item representation, even when the input was empty.
    #[must_use]
    pub fn constants(&self, (result, inst): (Val, Inst)) -> Constants {
        let Inst::Host(routine, args) = inst else {
            return [None; 2];
        };
        let (list, pointers) = match routine {
            Host::SplitPrefix => return [Some(72), None],
            Host::EqualWords | Host::EqualPart => (self.args(args)[0], None),
            Host::Append | Host::SetWord | Host::Private => {
                let stride = u16::from(self.repr[result.index()].stride());
                return [Some(crate::share::mode(self, result) | stride << 2), None];
            }
            Host::Cons | Host::RepeatWord => (result, Some(crate::share::mode(self, result))),
            Host::Flatten
            | Host::Array
            | Host::ArrayOver
            | Host::RoomyArray
            | Host::Swap
            | Host::Reverse
            | Host::Rotate
            | Host::Concat
            | Host::ConcatPart
            | Host::Grow
            | Host::Prefix
            | Host::Suffix
            | Host::Sublist
            | Host::CopySlice
            | Host::Sort
            | Host::SortNumbers => (result, None),
            _ => return [None; 2],
        };
        [pointers, Some(self.repr[list.index()].stride().into())]
    }

    /// Read the inputs of a function or loop, last block first.
    /// This leaves out the arguments of the jump back.
    pub fn inputs(&self, header: usize, last: usize, mut read: impl FnMut(Val)) {
        for i in (header..=last).rev() {
            let block = &self.blocks[i];
            for (_, inst) in &self.code[block.range()] {
                inst.inputs(&self.operands, &mut read);
            }
            match block.end {
                End::Branch(v, ..) => read(v),
                End::Jump(..) if i == last => (),
                End::Jump(_, args) | End::Return(args) => {
                    self.args(args).iter().copied().for_each(&mut read);
                }
            }
        }
    }

    /// Whether a block does nothing but pass its parameters on.
    #[must_use]
    pub fn forwards(&self, block: &Block) -> bool {
        // Splitting a record can leave unused numbers. At a return no later
        // block can read them. A jump still has to preserve such definitions.
        let code = &self.code[block.range()];
        let args = match block.end {
            End::Jump(_, args) if code.is_empty() => args,
            End::Return(args) if code.iter().all(|i| matches!(i.1, Inst::Num(_))) => args,
            _ => return false,
        };
        args.len() == block.params.len()
            && block.params().zip(self.args(args)).all(|(p, &v)| p == v)
    }
}

#[derive(Debug, Clone)]
pub struct Block {
    pub params: Range<u32>,
    pub code: Range<u32>,
    pub end: End,
}

impl Block {
    /// The comparison at the end of this block and where its two answers go.
    pub(crate) fn test(&self, code: &[(Val, Inst)]) -> Option<(Bin, Val, Val, BlockId, BlockId)> {
        let End::Branch(test, yes, no) = self.end else {
            return None;
        };
        let &(v, Inst::Binary(op, a, b)) = code[self.range()].last()? else {
            return None;
        };
        (v == test && op.compares()).then_some((op, a, b, yes, no))
    }

    #[must_use]
    pub fn range(&self) -> Range<usize> {
        wide(self.code.start)..wide(self.code.end)
    }
    pub fn params(&self) -> impl DoubleEndedIterator<Item = Val> + Clone + use<> {
        self.params.clone().map(Val)
    }
}

/// Add a literal list to the data of a program and return where it starts. The
/// word before it marks it as read-only. Every list starts at a whole word.
pub fn literal(data: &mut Vec<u8>, items: &[i64], stride: u8) -> usize {
    data.extend((-1i64).to_le_bytes());
    let start = data.len();
    data.extend(items.len().to_le_bytes());
    for item in items {
        data.extend(&item.to_le_bytes()[..stride.into()]);
    }
    data.resize(data.len().next_multiple_of(8), 0);
    start
}

/// The record types with more than one constructor. Field 0 of such a record says
/// which constructor it has. A target can keep that in the header, as it fits a byte.
#[derive(Clone, Copy, Debug, Default)]
pub struct Tagged([u64; 32], bool);

impl Tagged {
    /// Note that some type has too many constructors for that.
    pub(crate) const fn leave_out(&mut self) {
        self.1 = true;
    }

    /// Whether field 0 of a record, which has half a word, can be a constructor.
    pub(crate) fn may_have(&self, record: Repr) -> bool {
        self.1 || self.has(record)
    }

    pub(crate) fn set(&mut self, ty: Ty, tagged: bool) {
        let (word, bit) = Self::place(ty);
        self.0[word] = self.0[word] & !(1 << bit) | u64::from(tagged) << bit;
    }

    #[must_use]
    pub fn has(&self, record: Repr) -> bool {
        let ty = record.ty();
        let ty = payload(ty).unwrap_or(ty);
        (RECORD..=END_RECORD).contains(&ty) && {
            let (word, bit) = Self::place(ty);
            self.0[word] >> bit & 1 != 0
        }
    }

    fn place(ty: Ty) -> (usize, u32) {
        let i = ty - RECORD;
        (wide(i / 64), i % 64)
    }
}

/// A run of the function's operands.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Args {
    start: u32,
    len: u32,
}

impl Args {
    #[must_use]
    pub const fn new(range: Range<usize>) -> Self {
        Self {
            start: narrow(range.start),
            len: narrow(range.end - range.start),
        }
    }
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }
    #[must_use]
    pub fn len(self) -> usize {
        wide(self.len)
    }
    #[inline]
    #[must_use]
    pub fn range(self) -> Range<usize> {
        let start = wide(self.start);
        start..start + wide(self.len)
    }
}

#[derive(Debug, Clone, Copy)]
pub enum End {
    Return(Args),
    Branch(Val, BlockId, BlockId),
    Jump(BlockId, Args),
}

impl End {
    pub(crate) fn each_target(&mut self, mut visit: impl FnMut(&mut BlockId)) {
        match self {
            Self::Jump(to, _) => visit(to),
            Self::Branch(_, yes, no) => {
                visit(yes);
                visit(no);
            }
            Self::Return(_) => {}
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub enum Inst {
    /// A record in declaration order.
    Record(Args),
    /// A field of a record.
    Field(Val, u32),
    /// A read-only list of the words in this range of `literals`: start, length.
    Literal(u32, u32),
    /// The number of items in a list.
    Length(Val),
    /// The item of a list at an index, which is in range. In a list of records
    /// the index counts words, and the last number is that of the field. In a list of
    /// bytes it can be the size of a wider number that starts at the index.
    Read(Val, Val, u8),
    /// Write to a list or a record in place, at an index and a field, a value.
    /// Index -1 is the length.
    Store(Val, Val, Val, u8),
    /// Write a word at a byte offset, least significant byte first.
    StoreBytes(Val, Val, Val),
    /// The same for a number of any size that takes the place of another one.
    Replace(Val, Val, Val, u8),
    /// A small number, or the bits of a double.
    Num(i64),
    /// The word offset of item i in a list of this type, before choosing which fields
    /// to keep.
    Words(Ty, i64),
    /// The digits of a numeral of at least 2^61, in base 2^64 in `literals`.
    Numeral(u32, u32),
    /// The number of arguments of the process, with the program's name.
    Argc,
    /// The result of a constant, counted from 1.
    Global(u16),
    Binary(Bin, Val, Val),
    Call(FunId, Args),
    Host(Host, Args),
    /// A reference count operation with no result.
    Effect(Host, Val),
    /// Release a record whose fields with these bits have been read. This
    /// function now owns those. The second mask has the ones that are numbers.
    ReleaseRest(Val, u16, u16),
    /// Release a record without the fields in two masks, like `ReleaseRest`. The
    /// value then is the memory for a new record with this many words. It's the same
    /// memory if nothing else referred to it. The third mask has the fields that stay
    /// the same.
    Renew(Val, u16, u16, u16, u8),
    /// Memory for a new record with this many words.
    Space(u8),
    /// Make a record in the memory that comes first. The rest are its fields. Those
    /// with these bits are there already.
    Refill(Args, u16),
    /// Move a child out of a private parent, or retain it if shared.
    TakeField(Val, u8),
    /// The last number is that of the field, as in `Read`.
    TakeItem(Val, Val, u8),
    /// Give back an item in a list that an update will replace, if nothing else
    /// refers to the list. Another reference keeps the item.
    Vacate(Val, Val, u8),
    /// Transfer a private list to an update.
    Move(Val),
    /// Move an item out of a private list before filling the same slot.
    MoveItem(Val, Val),
    /// Another result of the call before it, numbered from one. They come in
    /// order, right after the call.
    Result(u32),
}
const _: () = assert!(size_of::<Inst>() == 16 && size_of::<Block>() == 32);

impl Inst {
    #[inline]
    pub fn inputs(self, operands: &[Val], mut mark: impl FnMut(Val)) {
        match self {
            Self::Store(a, b, c, _) | Self::Replace(a, b, c, _) | Self::StoreBytes(a, b, c) => {
                [a, b, c].into_iter().for_each(mark);
            }
            Self::Read(a, b, _)
            | Self::TakeItem(a, b, _)
            | Self::Vacate(a, b, _)
            | Self::MoveItem(a, b)
            | Self::Binary(_, a, b) => {
                mark(a);
                mark(b);
            }
            Self::Record(args)
            | Self::Refill(args, _)
            | Self::Call(_, args)
            | Self::Host(_, args) => {
                operands[args.range()].iter().copied().for_each(mark);
            }
            Self::Length(v)
            | Self::Move(v)
            | Self::Field(v, _)
            | Self::TakeField(v, _)
            | Self::Effect(_, v)
            | Self::Renew(v, ..)
            | Self::ReleaseRest(v, ..) => {
                mark(v);
            }
            Self::Literal(..)
            | Self::Numeral(..)
            | Self::Num(_)
            | Self::Words(..)
            | Self::Argc
            | Self::Space(_)
            | Self::Global(_)
            | Self::Result(_) => {}
        }
    }

    pub(crate) const fn makes_array(&self) -> bool {
        matches!(
            self,
            Self::Literal(..) | Self::Words(..) | Self::Host(Host::Array | Host::RepeatWord, _)
        )
    }

    /// Change the operands that aren't in a run.
    pub(crate) fn rename(&mut self, mut to: impl FnMut(Val) -> Val) {
        match self {
            Self::Store(a, b, c, _) | Self::Replace(a, b, c, _) | Self::StoreBytes(a, b, c) => {
                for v in [a, b, c] {
                    *v = to(*v);
                }
            }
            Self::Read(a, b, _)
            | Self::TakeItem(a, b, _)
            | Self::Vacate(a, b, _)
            | Self::MoveItem(a, b)
            | Self::Binary(_, a, b) => {
                *a = to(*a);
                *b = to(*b);
            }
            Self::Length(v)
            | Self::Move(v)
            | Self::Field(v, _)
            | Self::TakeField(v, _)
            | Self::Effect(_, v)
            | Self::Renew(v, ..)
            | Self::ReleaseRest(v, ..) => {
                *v = to(*v);
            }
            _ => {}
        }
    }

    pub(crate) const fn args(&mut self) -> Option<&mut Args> {
        match self {
            Self::Record(args)
            | Self::Refill(args, _)
            | Self::Call(_, args)
            | Self::Host(_, args) => Some(args),
            _ => None,
        }
    }
}

/// The last instruction seen for each hash. Collisions can only cost
/// a chance to reuse an expression.
#[derive(Default)]
pub(crate) struct Expressions {
    slots: Vec<(Key, Val)>,
    present: [u64; 4],
}

/// The operation, the representation of its result and its inputs.
type Key = (u8, Repr, [u32; 2]);

impl Expressions {
    pub(crate) fn clear(&mut self) {
        self.present = [0; 4];
        self.slots.resize(256, ((0, Repr::WORD, [0; 2]), Val::NONE));
    }

    /// An earlier value of this expression. The caller decides where
    /// it's available and rules out writes to the underlying storage.
    pub(crate) fn previous(&mut self, v: Val, inst: Inst, repr: Repr) -> Option<Val> {
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            clippy::cast_sign_loss,
            reason = "a number has two halves, and there are few operations"
        )]
        let (kind, operands) = match inst {
            Inst::Num(n) => (0, [n, n >> 32].map(|n| n as u32)),
            Inst::Length(x) => (1, [x.0, 0]),
            Inst::Field(x, i) => (u8::MAX, [x.0, i]),
            Inst::Read(x, at, 0) => (u8::MAX - 1, [x.0, at.0]),
            Inst::Binary(op, a, b) => (2 + op as u8, [a.0, b.0]),
            _ => return None,
        };
        let key = (kind, repr, operands);
        let [a, b] = operands;
        let mixed = (a ^ b.rotate_left(16) ^ u32::from(kind) << 8).wrapping_mul(0x9e37_79b1);
        let slot = usize::from(mixed.to_le_bytes()[3]);
        let word = &mut self.present[slot / 64];
        let bit = 1 << (slot % 64);
        let occupied = *word & bit != 0;
        *word |= bit;
        let (other, old) = std::mem::replace(&mut self.slots[slot], (key, v));
        (occupied && old != Val::NONE && other == key).then_some(old)
    }
}

#[path = "binary.rs"]
mod binary;
pub use binary::Bin;

// The test verifier reads these signatures. A routine without one is only
// called by a target.
macro_rules! routines {
    ($($name:ident $(( $($arg:ident),* ) -> $result:ident)?),* $(,)?) => {
        /// A routine that every target provides. The code in
        /// `targets/runtime` says what each does.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Host { $($name),* }

        impl Host {
            /// Every routine, in order.
            pub const ALL: &[Self] = &[$(Self::$name),*];
        }

        #[cfg(test)]
        impl Host {
            pub(crate) fn signature(self) -> (&'static [Ty], Ty) {
                use crate::check::{BOOL, BYTES, LONGS, NATS, TEXT};
                use crate::verify::{ANY, INDEX, ITEM, LIST};
                match self {
                    $($(Self::$name => (&[$($arg),*], $result),)?)*
                    _ => unreachable!("only the back end calls {self:?}"),
                }
            }
        }
    };
}

routines! {
    EqualWords(ANY, ANY) -> BOOL,
    EqualPart(ANY, INDEX, INDEX, ANY) -> BOOL,
    ArgNat(INDEX, NAT) -> NAT,
    ArgSize(INDEX, NAT) -> NAT,
    ArgSide(INDEX, NAT) -> NAT,
    PrintWord(U64) -> U64,
    PrintInt(INT) -> U64,
    PrintFixed(F64, INDEX) -> U64,
    UnsignedDiv,
    RepeatWord(ITEM, INDEX) -> LIST,
    Flatten(ANY, LIST) -> LIST,
    WriteBytes(BYTES) -> U64,
    Flush() -> U64,
    Output(BYTES, INDEX) -> U64,
    Array(INDEX) -> LIST,
    ArrayOver(INDEX, LIST) -> LIST,
    RoomyArray(INDEX) -> LIST,
    Cons(LIST) -> LIST,
    Concat(LIST, LIST) -> LIST,
    ConcatPart(LIST, LIST, INDEX, INDEX) -> LIST,
    Prefix(LIST, INDEX, INDEX) -> LIST,
    Suffix(LIST, INDEX) -> LIST,
    Reverse(LIST, INDEX) -> LIST,
    Rotate(LIST, INDEX, INDEX) -> LIST,
    Swap(LIST, INDEX, INDEX) -> LIST,
    Append(LIST, INDEX) -> LIST,
    Grow(LIST, INDEX) -> LIST,
    RoundWord(U64) -> F64,
    IntegerPart(F64, INT, BOOL) -> INT,
    Fresh,
    SetWord(LIST, INDEX, ITEM) -> LIST,
    IsAscii(BYTES) -> BOOL,
    IsUtf8(BYTES) -> BOOL,
    NumberText(INT, BOOL) -> TEXT,
    AppendNumber(TEXT, INT, BOOL) -> TEXT,
    FixedText(F64, INDEX) -> TEXT,
    SplitText(TEXT, TEXT) -> TEXTS,
    SplitPlaces(TEXT, INDEX, INDEX, TEXT) -> LONGS,
    SplitPrefix(TEXT, INDEX, INDEX, TEXT) -> LONGS,
    CopyPart(TEXT, INDEX, INDEX) -> TEXT,
    ReadLine(LONGS) -> TEXT,
    ReadAll(LONGS, INDEX) -> BYTES,
    HexText(BYTES) -> TEXT,
    RotateRight(U32, INDEX) -> U32,
    Sublist(LIST, INDEX, INDEX) -> LIST,
    CopySlice(LIST, INDEX, INDEX) -> LIST,
    Freeze,
    Demand(INDEX) -> ANY,
    Pin(ANY) -> U64,
    CompareF64,
    Floor(F64) -> F64,
    Sort(LIST, LONGS) -> LIST,
    EqualNumbers(ANY, ANY) -> BOOL,
    SortNumbers(LIST, NATS) -> LIST,
    Hold(ANY) -> U64,
    Drop(ANY) -> U64,
    Manage(ANY) -> U64,
    ReleaseRest,
    Renew,
    TakeItem(ANY, INDEX) -> ANY,
    Vacate,
    TakeField(ANY, INDEX) -> ANY,
    Private(LIST) -> LIST,
    ReportError(BYTES) -> U64,
    Exit(INDEX) -> ANY,
    SystemWord(INDEX, ANY) -> ANY,
    SystemList(INDEX, BYTES) -> ANY,
    SystemCall(INDEX, ANY, ANY, ANY) -> U64,
    SystemRead(LIST, INDEX, INDEX, ANY, ANY) -> LIST,
    SystemResult() -> U64,
    SystemLoad(ANY) -> U64,
    SystemStore(ANY, ANY) -> U64,
    SystemStart() -> U64,
    OpenTask(ANY) -> U64,
    PauseTask(ANY) -> U64,
    ResumeTask(ANY, ANY) -> U64,
    CloseTask() -> U64,
    // Where the frame of the function is.
    Frame() -> U64,
    // Continue the function on another stack, with a copy of its frame.
    Enter(ANY) -> U64,
    // Return the value from the function that has this frame.
    Leave(ANY, ANY) -> ANY,
    Arguments() -> LIST,
    ArraySize(INDEX) -> U64,
}
