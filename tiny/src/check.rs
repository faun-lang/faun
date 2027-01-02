//! Scalar and recursive type constraints for a compilation.

use super::ssa::{Bin, narrow, wide};
use std::rc::Rc;

pub(crate) type Ty = u32;

// Give each family contiguous tags. NUM and NUMS follow all the
// integer types in their family, so the larger tag identifies a numeral.
macro_rules! tags {
    ($first:expr;) => {};
    ($first:expr; $name:ident $(, $rest:ident)*) => {
        pub(super) const $name: Ty = $first;
        tags!($name + 1; $($rest),*);
    };
}
// No value has the type NOTHING, which is `[]`. Any other type fits it.
tags!(1; RANGE, EMPTY, STATUS, NOTHING, HOST, FAILED);

// Each layer, starting at the element itself, has one slot per
// scalar type and record layout. Wrapping a type adds one stride.
tags!(FAILED + 1; TEXT, INT, NAT, U8, U16, U32, U64, NUM, F64, BOOL, RECORD);
pub(super) const END_RECORD: Ty = RECORD + 2047;
pub(super) const STRIDE: Ty = END_RECORD + 1 - TEXT;
pub(super) const TEXTS: Ty = TEXT + STRIDE;
pub(super) const INTS: Ty = INT + STRIDE;
pub(super) const NATS: Ty = NAT + STRIDE;
pub(super) const BYTES: Ty = U8 + STRIDE;
pub(super) const SHORTS: Ty = U16 + STRIDE;
pub(super) const HALVES: Ty = U32 + STRIDE;
pub(super) const LONGS: Ty = U64 + STRIDE;
pub(super) const NUMS: Ty = NUM + STRIDE;
pub(super) const FLAGS: Ty = BOOL + STRIDE;
pub(super) const RECORDS: Ty = RECORD + STRIDE;
pub(super) const END_RECORDS: Ty = END_RECORD + STRIDE;
pub(super) const END_LIST: Ty = TEXTS + 4 * STRIDE - 1;
pub(super) const ROWS: Ty = END_LIST + 1;
/// A result has the tag of its value with this bit. -1 stands for an error.
pub(super) const TRY: Ty = 0x4000;
pub(super) const TRY_NAT: Ty = TRY + NAT;
/// The last record types are for tuples with 0 to 8 members, a pair of results,
/// records with no declaration and a result whose value isn't known yet.
pub(super) const TUPLES: Ty = PAIR - 9;
/// A result whose error is a value: a result with the value of `Ok`, and one with the
/// error. The one that isn't there is -1.
pub(super) const PAIR: Ty = NAMED - 1;
/// Every error of a program that has fields, or is in a set with one that has.
pub(super) const ERRORS: Ty = TUPLES - 1;
pub(super) const NAMED: Ty = END_RECORD - narrow(UNDECLARED);
/// How many kinds of records without a declaration a program can have.
pub(super) const UNDECLARED: usize = 38;
pub(super) const RESULT: Ty = END_RECORD;
pub(super) const LAST: Ty = TRY + END_LIST;
/// In a finished function, a list with the words of its items side by side. The low
/// bits have the number of words. The next ones say which words are pointers.
pub(super) const PACKED: Ty = 0x7800;
pub(super) const END_PACKED: Ty = PLAIN + 8 * narrow(KINDS) - 1;
/// The same with no pointers, once the width of its words is known. The low bits are
/// the same, and the next two have the power of two of that width.
pub(super) const COMPACT: Ty = PACKED + 0x400;
/// The same with no pointers, until then. The bits above the number of words tell
/// most types of records apart, so that each has a width of its own.
pub(super) const PLAIN: Ty = COMPACT + 0x20;
pub(super) const KINDS: usize = 120;
/// The most words that an item of such a list can have.
pub(super) const MOST_WORDS: usize = 7;
const _: () = assert!(ROWS < TRY && LAST < PACKED);

/// The generic type of tuples with `n` members.
pub(super) fn tuple(n: usize) -> Option<Ty> {
    (n <= 8).then(|| TUPLES + narrow(n))
}

/// How many members a tuple type has.
pub(super) fn members(t: Ty) -> Option<usize> {
    match t {
        PAIR => Some(2),
        TUPLES..PAIR => Some(wide(t - TUPLES)),
        _ => None,
    }
}

/// The first type that has arguments which can still get a type.
pub(super) const OPEN: Ty = 1 << 30;
/// The first type of a list whose items can still get a type.
pub(super) const LISTS: Ty = 3 << 30;
/// The generic type of lists. Once the items have a type, `apply` gives the
/// number of that type plus a stride.
pub(super) const LIST: Ty = Ty::MAX;

/// Where an open type is in the table of them.
fn entry(t: Ty) -> usize {
    wide(t & (OPEN - 1))
}

/// The type of the items of a list.
pub(super) const fn item(t: Ty) -> Option<Ty> {
    Some(match t {
        ROWS => EMPTY,
        RANGE => NAT,
        TEXTS..=END_LIST => t - STRIDE,
        _ => return None,
    })
}

/// What the lists in a list hold, or the type itself if it isn't a list.
const fn leaf(t: Ty) -> Ty {
    (t - TEXT) % STRIDE + TEXT
}

pub(super) const fn list_of(t: Ty) -> Option<Ty> {
    Some(match t {
        EMPTY => ROWS,
        TEXT..=END_LIST if t + STRIDE <= END_LIST => t + STRIDE,
        _ => return None,
    })
}

// Concrete types never need a union-find entry. All of them fit in 15 bits.
const FIRST: Ty = 0x8000;
pub(super) const fn variable(t: Ty) -> bool {
    t >= FIRST && t < OPEN
}
fn slot(t: Ty) -> usize {
    wide(t - FIRST)
}

/// Numerals of at least this size, and other numbers outside
/// `-SMALL..SMALL`, are pointers.
pub(super) const SMALL: i64 = 1 << 61;

pub(super) const fn integer(t: Ty) -> bool {
    matches!(t, INT..=NUM)
}

/// The smallest word for an integer, or NUM if it needs an unbounded type.
pub(super) const fn minimum(bits: u64) -> Ty {
    match bits {
        0..=8 => U8,
        9..=16 => U16,
        17..=32 => U32,
        33..=64 => U64,
        _ => NUM,
    }
}

/// A value that isn't a pointer to a list or a record.
pub(super) const fn scalar(t: Ty) -> bool {
    integer(t) || matches!(t, BOOL | F64)
}

/// A list without its outer layers, and how many it had.
pub(super) const fn inner(t: Ty) -> Option<(Ty, Ty)> {
    match t {
        TEXTS..=END_LIST => Some((TEXTS + (t - TEXTS) % STRIDE, (t - TEXTS) / STRIDE)),
        _ => None,
    }
}

/// Whether a list, or the lists in it, hold numerals.
pub(super) const fn numerals(t: Ty) -> bool {
    matches!(inner(t), Some((NUMS, _)))
}

pub(super) const fn word_equality(t: Ty) -> bool {
    matches!(t, TEXT | BYTES..=LONGS | FLAGS)
}

pub(super) const fn result(t: Ty) -> Option<Ty> {
    Some(match t {
        NUM => TRY_NAT,
        NAT | U8 | U16 | U32 | BOOL | TEXT | RECORD..=END_LIST => TRY + t,
        _ => return None,
    })
}

pub(super) const fn payload(t: Ty) -> Option<Ty> {
    Some(match t {
        TRY..=LAST => t - TRY,
        _ => return None,
    })
}

#[derive(Clone, Copy)]
struct Var {
    parent: Ty,
    /// Smallest word that can hold this numeral. NUM needs a Nat or Int.
    /// Zero means that no numeral has been seen.
    minimum: u16,
    /// Only arithmetic on literal operands can be evaluated before we know
    /// whether subtraction saturates, wraps or returns a negative number.
    exact: bool,
    /// Only expressions that end the program have this type so far.
    never: bool,
}

/// A type whose arguments can still get a type.
struct Open {
    parent: Ty,
    layout: Ty,
    args: Vec<Ty>,
}

/// What a word of a list item can be. A word has one meaning to the runtime in every
/// item, so constructors can only share it between fields that count alike.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Word {
    #[default]
    Unused,
    /// A number or the index of a constructor.
    Small,
    /// A number that can be a pointer to its digits.
    Number,
    /// Any bits, including those that look like such a pointer.
    Bits,
    Pointer,
    /// A pointer to a record of this type. What is known about the fields of a record
    /// depends on its type, so no other record shares the word.
    Record(Ty),
    /// What the argument with this number is.
    Argument(u8),
    /// A result with this argument as its value.
    Outcome(u8),
}

impl Word {
    /// The word for a field of a known type, if a list can hold one.
    pub(super) fn of(t: Ty) -> Option<Self> {
        Some(match payload(t).unwrap_or(t) {
            INT | NAT => Self::Number,
            U8 | U16 | U32 | BOOL => Self::Small,
            U64 | F64 => Self::Bits,
            t @ RECORD..=END_RECORD => Self::Record(t),
            t if crate::share::managed(t) => Self::Pointer,
            _ => return None,
        })
    }

    /// The word for a result with a value of this type.
    pub(super) fn outcome(t: Ty) -> Option<Self> {
        // Some values go in a record.
        result(t).map_or(Some(Self::Pointer), Self::of)
    }

    const fn pointer(self) -> bool {
        matches!(self, Self::Pointer | Self::Record(_))
    }

    /// One word for the fields of two constructors.
    fn shared(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Unused, x) | (x, Self::Unused) => Some(x),
            (Self::Small, Self::Number) | (Self::Number, Self::Small) => Some(Self::Number),
            _ => (self == other).then_some(self),
        }
    }
}

/// The words of the items of a list, if they are side by side.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Flat {
    width: u8,
    mixed: bool,
    /// Whether another record can hold the words, which are the numbers of a record.
    pub(super) plain: bool,
    /// Whether a declared type has a field of this one. Its items often move whole
    /// between such a field and a list, so any with pointers stay behind one.
    held: bool,
    words: [Word; MOST_WORDS],
}

impl Flat {
    /// Where a table has a type: the last ones first, which every program has.
    fn place(t: Ty) -> Option<usize> {
        Some(match t {
            ERRORS..=END_RECORD => wide(END_RECORD - t),
            RECORD..ERRORS => wide(t - RECORD + END_RECORD + 1 - ERRORS),
            _ => return None,
        })
    }

    /// Use the words of a record with these types. Return whether they are all numbers.
    pub(super) fn set(&mut self, types: impl Iterator<Item = Ty> + Clone, owner: Ty) -> bool {
        let held = self.held;
        *self = Self::default();
        self.add(types.clone().map(|t| Word::of(t).filter(|_| t != owner)));
        self.held = held;
        self.plain = !self.mixed && types.into_iter().all(scalar);
        self.plain
    }

    /// Keep the items behind pointers if they can't be side by side, or if they are
    /// mostly pointers. A copy has to count each of those.
    pub(super) fn finish(&mut self) {
        let pointers = self.words.iter().filter(|w| w.pointer()).count();
        let most = pointers > 1 && 2 * pointers > self.width.into();
        if self.mixed || self.held && pointers > 0 || most {
            self.width = 0;
        }
    }

    /// Add the words of a constructor. No list holds items side by side if
    /// they are too long or if their constructors can't share a word.
    pub(super) fn add(&mut self, words: impl Iterator<Item = Option<Word>>) {
        let mut n = 0;
        for word in words {
            let Some(slot) = self.words.get_mut(usize::from(n)) else {
                self.mixed = true;
                return;
            };
            let shared = word.and_then(|w| slot.shared(w));
            self.mixed |= shared.is_none();
            *slot = shared.unwrap_or(Word::Pointer);
            n += 1;
        }
        self.width = self.width.max(n);
    }
}

/// A record, or an item of a list, that holds the members of tuples in place of pointers
/// to them. Each of its words has the types of the members if it is such a tuple.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Holder(Vec<Option<Rc<[Ty]>>>);

impl Holder {
    /// The members of the tuple in a word.
    pub(super) fn members(&self, i: usize) -> Option<&Rc<[Ty]>> {
        self.0.get(i)?.as_ref()
    }

    /// Where word `i` is now.
    pub(super) fn place(&self, i: usize) -> usize {
        let before = self.0.iter().take(i).flatten();
        before.fold(i, |at, members| at + members.len() - 1)
    }

    /// How many words an item had, or how many go as far as the last tuple if no list has
    /// the items side by side.
    pub(super) const fn width(&self) -> usize {
        self.0.len()
    }
}

enum Need {
    Unsigned,
    Signed,
    Field(bool),  // allow pointers
    Number(bool), // allow doubles
}

/// `Tree(Nat)` has a type of its own once its arguments are known. Before that
/// it is an open record with the layout of `Tree`.
#[derive(Default)]
struct Generics {
    /// Each generic type, and how many parameters it has.
    declared: Vec<(Ty, usize)>,
    /// Declarations grow upwards and applications downwards. A library
    /// module can declare more types after the first application.
    first: Ty,
    applied: Vec<(Ty, Vec<Ty>)>,
    /// What each of those holds, as far as the last one that holds a tuple.
    holders: Vec<Option<Rc<Holder>>>,
}

#[derive(Default)]
pub(super) struct Types {
    generics: Generics,
    opened: Vec<Open>,
    vars: Vec<Var>,
    /// Taken while matching one signature, so nested callbacks get their own bindings.
    pub(super) substitutions: Vec<Option<Ty>>,
    pending: Vec<(Ty, Need)>,
    /// Whether a type such as `Map(Str, Shape)` has a guess for an argument. Another
    /// record that is the same as the argument can then look like it needs a `Shape`.
    pub(super) unsure: bool,
    pub(super) error: Option<String>,
    /// How a list holds the items of each declared type.
    pub(super) flats: Vec<Flat>,
    /// Whether each declared record holds the words of another one.
    pub(super) nested: Vec<bool>,
    /// How many bits each declared type takes whose values are numbers, or 0.
    pub(super) numbers: Vec<u8>,
    /// The declared types that are stored as lists, with the type of each list.
    pub(super) chains: Vec<(Ty, Ty)>,
}
impl Types {
    /// How many bits a value takes in a number that holds several, if it can be there.
    pub(super) fn bits(&self, t: Ty) -> Option<u32> {
        Some(match t {
            BOOL => 1,
            U8 => 8,
            U16 => 16,
            U32 => 32,
            _ => {
                let slot = wide(t.checked_sub(RECORD)?);
                self.numbers.get(slot).copied().filter(|&n| n != 0)?.into()
            }
        })
    }
    /// The type that stores a value. A type such as `[Red, Black]` is a number,
    /// also in a list or a result.
    pub(super) fn stored(&self, t: Ty) -> Ty {
        let inner = payload(t).unwrap_or(t);
        if !(RECORD..=END_LIST).contains(&inner) {
            return t;
        }
        let leaf = leaf(inner);
        if let Some(list) = self.chain(leaf) {
            // Deeper lists hold pointers either way.
            let deep = inner - leaf + list > END_LIST;
            return if deep {
                t
            } else {
                self.stored(t - leaf + list)
            };
        }
        match self.bits(leaf) {
            Some(n) if leaf >= RECORD => t - leaf + minimum(n.into()),
            _ => t,
        }
    }
    /// The type of the list that stores values of this type, if one does.
    pub(super) fn chain(&self, t: Ty) -> Option<Ty> {
        Some(self.chains.iter().find(|c| c.0 == t)?.1)
    }
    /// Store the values of a declared type in a list. That can't work if an item has
    /// another value of the type in the same way.
    pub(super) fn add_chain(&mut self, t: Ty, list: Ty) {
        let mut next = Some(list);
        while let Some(list) = next {
            let leaf = leaf(list);
            if leaf == t {
                return;
            }
            next = self.chain(leaf);
        }
        self.chains.push((t, list));
    }
    /// The word for a field that takes this one before some types become numbers.
    pub(super) fn stored_word(&self, word: Word) -> Option<Word> {
        match word {
            Word::Record(t) => Word::of(self.stored(t)),
            _ => Some(word),
        }
    }
    /// Whether a value needs no pointer.
    pub(super) fn plain(&self, t: Ty) -> bool {
        scalar(self.stored(t))
    }
    /// Whether a record has fields that take several words.
    pub(super) fn nested(&self, t: Ty) -> bool {
        !self.nested.is_empty()
            && t.checked_sub(RECORD)
                .and_then(|i| self.nested.get(wide(i)))
                .is_some_and(|&n| n)
    }
    /// How many words a field with this type takes, if it holds a record.
    pub(super) fn inner(&self, field: Ty) -> Option<u8> {
        let flat = self.flats.get(Flat::place(field)?)?;
        flat.plain.then_some(flat.width)
    }
    /// The entry in the table for a declared type.
    pub(super) fn entry(&mut self, t: Ty) -> &mut Flat {
        let i = Flat::place(t).unwrap();
        if i >= self.flats.len() {
            self.flats.resize(i + 1, Flat::default());
        }
        &mut self.flats[i]
    }
    /// Note that a declared type has a field with this type.
    pub(super) fn hold(&mut self, field: Option<Ty>) {
        if let Some(t @ RECORD..=END_RECORD) = field.map(|t| payload(t).unwrap_or(t)) {
            self.entry(self.declared(t)).held = true;
        }
    }
    /// The declaration that a type with known arguments comes from.
    pub(super) fn declared(&self, t: Ty) -> Ty {
        let i = wide((ERRORS - 1).wrapping_sub(t));
        self.generics.applied.get(i).map_or(t, |a| a.0)
    }
    fn flat(&self, item: Ty) -> Option<&Flat> {
        let place = Flat::place(self.declared(item))?;
        self.flats.get(place).filter(|f| f.width != 0)
    }
    /// How many words the items of a list have, if it has no pointers to them.
    pub(super) fn width(&self, item: Ty) -> Option<u8> {
        Some(self.flat(item)?.width)
    }
    /// The same for a list with type `t`, or a type that is stored as one.
    pub(super) fn item_width(&mut self, t: Ty) -> Option<u8> {
        let t = self.layout(t);
        self.width(item(self.chain(t).unwrap_or(t))?)
    }
    /// The type in a finished function of a list with its items side by side, or
    /// nothing while an argument that can be a pointer has no type.
    pub(super) fn packed(&mut self, t: Ty, last: bool) -> Option<Ty> {
        let ty = self.layout(t);
        let ty = self.stored(ty);
        let rows = payload(ty).unwrap_or(ty);
        if !(RECORDS..=END_RECORDS).contains(&rows) {
            return Some(ty);
        }
        let Some(&flat) = self.flat(rows - STRIDE) else {
            return Some(ty);
        };
        let mut root = self.root(t);
        if (OPEN..LISTS).contains(&root) {
            root = self.root(self.argument(root, 0));
        }
        let item = if root < LISTS {
            rows - STRIDE
        } else {
            self.item(root)?
        };
        let holder = self.holder(rows - STRIDE).cloned();
        let (mut pointers, mut width) = (0, 0);
        for (i, &word) in flat.words[..flat.width.into()].iter().enumerate() {
            if let Some(members) = holder.as_ref().and_then(|h| h.members(i)) {
                for &t in &**members {
                    pointers |= Ty::from(Word::of(t).is_some_and(Word::pointer)) << width;
                    width += 1;
                }
                continue;
            }
            pointers |= Ty::from(self.points(word, item, last)?) << width;
            width += 1;
        }
        let start = match pointers {
            0 => PLAIN + rows % narrow(KINDS) * 8,
            _ => PACKED + (pointers << 3),
        };
        Some(start + width)
    }
    /// Whether a word of an item has pointers.
    fn points(&mut self, word: Word, item: Ty, last: bool) -> Option<bool> {
        let (Word::Argument(n) | Word::Outcome(n)) = word else {
            return Some(word.pointer());
        };
        let given = self.given(item, n.into());
        let given = given.map_or(NAT, |t| self.layout(t));
        if variable(given) && !self.undecided(given) && !self.is_never(given) && !last {
            return None;
        }
        let given = if given > LAST { NAT } else { given };
        let word = if matches!(word, Word::Argument(_)) {
            Word::of(given)
        } else {
            Word::outcome(given)
        };
        let word = word.and_then(|w| self.stored_word(w));
        Some(word.is_some_and(Word::pointer))
    }
    pub(super) fn fresh(&mut self) -> Ty {
        self.var(0)
    }
    fn var(&mut self, minimum: Ty) -> Ty {
        let parent = FIRST + narrow(self.vars.len());
        assert!(parent < OPEN, "too many type variables");
        self.vars.push(Var {
            parent,
            minimum: minimum.try_into().unwrap(),
            exact: minimum > U8,
            never: false,
        });
        parent
    }
    /// The type of an expression that ends the program. Any other type fits it.
    pub(super) fn never(&mut self) -> Ty {
        let t = self.fresh();
        self.vars[slot(t)].never = true;
        t
    }
    #[inline]
    pub(super) fn is_never(&mut self, t: Ty) -> bool {
        t == NOTHING
            || t >= FIRST && {
                let t = self.root(t);
                t == NOTHING || variable(t) && self.vars[slot(t)].never
            }
    }
    /// The type of an integer that isn't a numeral, but was computed from some.
    pub(super) fn numeral(&mut self) -> Ty {
        self.var(U8)
    }
    /// A negative difference of numerals needs an Int context. Left to
    /// itself, the expression would default to Nat.
    pub(super) fn difference(&mut self) -> Ty {
        let t = self.var(NUM);
        self.pending.push((t, Need::Signed));
        t
    }
    pub(super) fn literal(&mut self, bits: u64) -> Ty {
        match minimum(bits) {
            U8 => NUM,
            t => self.var(t),
        }
    }
    /// Give a value that varies its own type if it starts as a numeral.
    pub(super) fn open(&mut self, t: Ty) -> Ty {
        if t == NUM {
            return self.numeral();
        }
        if variable(t) {
            self.vars[slot(t)].exact = false;
        }
        t
    }
    /// The type of a parameter for an argument. The argument stays a numeral.
    pub(super) fn parameter(&mut self, t: Ty) -> Ty {
        if t == NUM { self.numeral() } else { t }
    }
    pub(super) fn exact(&self, t: Ty) -> bool {
        t == NUM || variable(t) && self.vars[slot(t)].exact
    }
    /// A variable that started as a numeral. On a root its type is still open.
    pub(super) fn undecided(&self, t: Ty) -> bool {
        variable(t) && self.vars[slot(t)].minimum != 0
    }
    pub(super) fn empty_list(&mut self) -> Ty {
        let t = self.fresh();
        self.open_type(LIST, vec![t])
    }
    /// The type of a list with these items, which later ones can still decide.
    pub(super) fn list(&mut self, item: Ty) -> Option<Ty> {
        let item = self.open(item);
        self.apply(LIST, vec![item])
    }
    /// The type of the items of a list.
    pub(super) fn item(&mut self, t: Ty) -> Option<Ty> {
        let root = self.root(t);
        if root < LISTS {
            return item(root);
        }
        let item = self.argument(root, 0);
        Some(self.root(item))
    }
    /// Whether this is a list and nothing says yet what it holds.
    pub(super) fn empty(&mut self, t: Ty) -> bool {
        let root = self.root(t);
        if root < LISTS {
            return false;
        }
        let item = self.root(self.argument(root, 0));
        variable(item) && !self.undecided(item)
    }
    /// Another type for a literal, whose numerals other uses decide.
    pub(super) fn again(&mut self, t: Ty) -> Ty {
        let t = self.root(t);
        if self.undecided(t) {
            return self.var(self.vars[slot(t)].minimum.into());
        }
        if t < LISTS {
            return t;
        }
        let item = self.argument(t, 0);
        let item = self.again(item);
        self.open_type(LIST, vec![item])
    }
    #[inline]
    pub(super) fn root(&mut self, t: Ty) -> Ty {
        if t <= LAST { t } else { self.find(t) }
    }
    fn find(&mut self, mut t: Ty) -> Ty {
        while variable(t) {
            let parent = self.vars[slot(t)].parent;
            if parent == t {
                return t;
            }
            if variable(parent) {
                self.vars[slot(t)].parent = self.vars[slot(parent)].parent;
            }
            t = parent;
        }
        // The parent of an open type is another one or a type with a number.
        while t >= OPEN {
            let parent = self.opened[entry(t)].parent;
            if parent == t {
                return t;
            }
            t = parent;
        }
        t
    }

    /// The type with these arguments, some of which aren't decided.
    pub(super) fn open_type(&mut self, layout: Ty, args: Vec<Ty>) -> Ty {
        let first = if layout == LIST { LISTS } else { OPEN };
        let parent = first + narrow(self.opened.len());
        self.opened.push(Open {
            parent,
            layout,
            args,
        });
        parent
    }
    /// A declared record that nothing needs yet. It becomes `t` once something does.
    pub(super) fn guess(&mut self, t: Ty) -> Ty {
        self.open_type(t, vec![])
    }
    pub(super) const fn is_open(root: Ty) -> bool {
        root >= OPEN
    }
    /// The type that decides how a value is stored.
    #[inline]
    pub(super) fn layout(&mut self, t: Ty) -> Ty {
        let root = self.root(t);
        if root < OPEN {
            root
        } else {
            self.open_layout(root)
        }
    }

    fn open_layout(&mut self, root: Ty) -> Ty {
        let i = entry(root);
        let layout = self.opened[i].layout;
        if layout == LIST {
            return self.list_layout(root);
        }
        if self.opened[i].args.is_empty() {
            return layout;
        }
        if let Some(t) = self.applied(root) {
            self.opened[i].parent = t;
            return t;
        }
        layout
    }

    /// How a list is stored, as far as its items have a type.
    fn list_layout(&mut self, root: Ty) -> Ty {
        let i = entry(root);
        let item = self.opened[i].args[0];
        let layout = self.layout(item);
        let item = self.root(item);
        let known = item <= LAST && !self.is_generic(item);
        let layout = match layout {
            _ if self.undecided(item) => NUM,
            t if variable(t) => return EMPTY,
            t => t,
        };
        let Some(list) = list_of(layout) else {
            return ROWS; // Every list is a pointer.
        };
        if known {
            self.opened[i].parent = list;
        }
        list
    }

    pub(super) fn with_generics(declared: Vec<(Ty, usize)>, first: Ty) -> Self {
        let applied = vec![];
        Self {
            generics: Generics {
                declared,
                first,
                applied,
                holders: vec![],
            },
            ..Self::default()
        }
    }
    pub(super) fn declare(&mut self, layout: Ty, fields: usize) {
        self.generics.declared.push((layout, fields));
    }
    pub(super) fn is_generic(&self, layout: Ty) -> bool {
        self.parameters(layout) > 0
    }
    pub(super) fn parameters(&self, layout: Ty) -> usize {
        match layout {
            RESULT | LIST => 1,
            PAIR => 2,
            TUPLES..PAIR => wide(layout - TUPLES),
            _ => {
                let mut declared = self.generics.declared.iter();
                declared.find(|g| g.0 == layout).map_or(0, |g| g.1)
            }
        }
    }
    pub(super) fn has_arguments(&self, t: Ty) -> bool {
        (self.generics.first..ERRORS).contains(&t) || Self::is_open(t)
    }
    pub(crate) fn templates(&self) -> impl Iterator<Item = Ty> + '_ {
        self.generics.applied.iter().map(|a| a.0)
    }

    /// The declared type that has the constructors and methods of `t`.
    pub(super) fn template(&mut self, t: Ty) -> Ty {
        let t = self.root(t);
        if t >= OPEN {
            return self.opened[entry(t)].layout;
        }
        if payload(t).is_some() {
            return RESULT;
        }
        self.declared(t)
    }
    // The type for a generic one whose arguments are known.
    fn applied(&mut self, root: Ty) -> Option<Ty> {
        let i = entry(root);
        let mut args = Vec::with_capacity(self.opened[i].args.len());
        let mut guessed = false;
        for j in 0..self.opened[i].args.len() {
            let t = self.layout(self.opened[i].args[j]);
            let root = self.root(self.opened[i].args[j]);
            let open = root >= LISTS;
            guessed |= root >= OPEN && t < ERRORS;
            (t <= LAST && !open && !self.is_generic(t)).then_some(())?;
            args.push(t);
        }
        self.unsure |= guessed;
        self.closed(self.opened[i].layout, args)
    }
    fn closed(&mut self, layout: Ty, args: Vec<Ty>) -> Option<Ty> {
        if layout == LIST {
            return list_of(args[0]);
        }
        if layout != RESULT {
            return self.instance((layout, args));
        }
        // A number that can have any bits needs a place of its own.
        result(args[0]).or_else(|| result(self.instance((TUPLES + 1, args))?))
    }
    fn instance(&mut self, key: (Ty, Vec<Ty>)) -> Option<Ty> {
        let all = &self.generics.applied;
        let found = all.iter().position(|a| *a == key);
        let at = found.unwrap_or_else(|| {
            self.generics.applied.push(key);
            let at = self.generics.applied.len() - 1;
            self.find_holder(at);
            at
        });
        let t = (ERRORS - 1).checked_sub(narrow(at))?;
        (t >= self.generics.first).then_some(t)
    }
    /// Find the tuples that the types hold which had arguments before the words of each
    /// declared type were known.
    pub(super) fn find_holders(&mut self) {
        (0..self.generics.applied.len()).for_each(|i| self.find_holder(i));
    }
    fn find_holder(&mut self, i: usize) {
        let holder = self.hold_members(&self.generics.applied[i]);
        if holder.is_some() {
            self.generics.holders.resize(i, None);
            self.generics.holders.push(holder);
        }
    }
    /// The members of tuples that a type with these arguments holds.
    fn hold_members(&self, (template, args): &(Ty, Vec<Ty>)) -> Option<Rc<Holder>> {
        if *template >= ERRORS && *template < NAMED || *template == RESULT {
            return None;
        }
        let flat = self.flats.get(Flat::place(*template)?)?;
        let members = flat.words.map(|word| match word {
            Word::Argument(n) => self.tuple_members(*args.get(usize::from(n))?),
            _ => None,
        });
        let last = members.iter().rposition(Option::is_some)?;
        let side = usize::from(flat.width);
        let holder = Holder(members[..side.max(last + 1)].to_vec());
        let most = if side == 0 { 12 } else { MOST_WORDS };
        (1..=most)
            .contains(&holder.place(holder.width()))
            .then(|| Rc::new(holder))
    }
    fn tuple_members(&self, t: Ty) -> Option<Rc<[Ty]>> {
        if t == TUPLES {
            return Some([].into());
        }
        let (template, args) = self
            .generics
            .applied
            .get(wide((ERRORS - 1).wrapping_sub(t)))?;
        let tuple = (TUPLES + 2..PAIR).contains(template);
        let named = (NAMED..RESULT).contains(template) && self.holder(t).is_none();
        (tuple || named).then_some(())?;
        Some(args.iter().map(|&t| self.stored(t)).collect())
    }
    /// What a type with known arguments holds in place of tuples.
    pub(super) fn holder(&self, t: Ty) -> Option<&Rc<Holder>> {
        let i = wide((ERRORS - 1).wrapping_sub(t));
        self.generics.holders.get(i)?.as_ref()
    }
    pub(super) const fn holds(&self) -> bool {
        !self.generics.holders.is_empty()
    }
    /// For each type with known arguments, one that has its fields in the same places.
    pub(crate) fn layouts(&self) -> impl Iterator<Item = Ty> + '_ {
        let Generics {
            applied, holders, ..
        } = &self.generics;
        let places = |h: &Holder| (0..=h.width()).map(|i| h.place(i)).collect::<Vec<_>>();
        applied.iter().enumerate().map(move |(i, (template, _))| {
            let Some(Some(holder)) = holders.get(i) else {
                return *template;
            };
            let same = holders.iter().zip(applied).position(|(h, a)| {
                let h = h.as_ref().filter(|_| a.0 == *template);
                h.is_some_and(|h| places(h) == places(holder))
            });
            ERRORS - 1 - narrow(same.unwrap())
        })
    }
    pub(super) fn reserve_records(&mut self, end: Ty) -> Option<()> {
        (end + narrow(self.generics.applied.len()) <= ERRORS).then_some(())?;
        self.generics.first = end;
        Some(())
    }
    pub(super) fn apply(&mut self, template: Ty, args: Vec<Ty>) -> Option<Ty> {
        if args.iter().all(|&t| t <= LAST && !self.is_generic(t)) {
            return self.closed(template, args);
        }
        let t = self.open_type(template, args);
        self.layout(t);
        Some(self.root(t))
    }
    /// Whether a type is an integer besides `Nat`, or holds some in lists or tuples.
    pub(super) fn has_integer(&mut self, t: Ty) -> bool {
        self.any_part(t, &|_, t| integer(t) && t != NAT)
    }
    /// Whether a type is a number or an item of any type, or holds one.
    pub(super) fn open_number(&mut self, t: Ty) -> bool {
        self.any_part(t, &|_, t| t == NUM || variable(t))
    }
    /// Whether a type is a guess, or holds one.
    pub(super) fn has_guess(&mut self, t: Ty) -> bool {
        self.any_part(t, &|types, t| {
            t >= OPEN && types.opened[entry(t)].args.is_empty()
        })
    }
    /// Whether an argument of a type is a number of any type, or isn't known.
    pub(super) fn unsettled(&mut self, t: Ty) -> bool {
        let root = self.root(t);
        root >= OPEN
            && (0..self.opened[entry(root)].args.len()).any(|i| {
                let t = self.root(self.argument(root, i));
                variable(t) || self.unsettled(t)
            })
    }
    /// The type of another value from a function whose arguments leave some of it
    /// open, such as `empty : Map(k, v)`.
    pub(super) fn varied(&mut self, t: Ty) -> Ty {
        let root = self.root(t);
        if variable(root) {
            // The function's body holds the numeral.
            return if self.undecided(root) {
                root
            } else {
                self.fresh()
            };
        }
        if root < OPEN {
            return root;
        }
        let record = &self.opened[entry(root)];
        let layout = record.layout;
        let args = (0..record.args.len()).map(|i| self.varied(self.argument(root, i)));
        let args = args.collect();
        self.open_type(layout, args)
    }
    /// Match a type like Tree(a), opening an unknown type just once.
    pub(super) fn expect(&mut self, t: Ty, template: Ty) -> Option<Ty> {
        let root = self.root(t);
        if variable(root) {
            let args = (0..self.parameters(template)).map(|_| self.fresh());
            let args = args.collect();
            let t = self.open_type(template, args);
            self.unify(root, t)?;
            Some(t)
        } else if self.template(root) == template {
            Some(root)
        } else {
            self.fail("expected another type")
        }
    }
    /// Read one argument of a known generic type without copying the others.
    pub(super) fn given(&self, root: Ty, at: usize) -> Option<Ty> {
        if root >= OPEN {
            return self.opened[entry(root)].args.get(at).copied();
        }
        let value = payload(root);
        let i = wide((ERRORS - 1).wrapping_sub(value.unwrap_or(root)));
        match self.generics.applied.get(i) {
            Some((template, args)) if value.is_none() || *template == TUPLES + 1 => {
                args.get(at).copied()
            }
            _ => value.filter(|_| at == 0),
        }
    }
    /// Whether `t` has `part` as the value of a result, a member or an item.
    pub(super) fn mentions(&mut self, t: Ty, part: Ty) -> bool {
        self.any_part(t, &|_, t| t == part)
    }
    /// Whether a type passes a test, or the value of a result, a member or an item does.
    fn any_part(&mut self, t: Ty, test: &impl Fn(&Self, Ty) -> bool) -> bool {
        let t = self.root(t);
        if test(self, t) {
            return true;
        }
        if let Some(inner) = payload(t).or_else(|| self.item(t)) {
            return self.any_part(inner, test);
        }
        let template = self.template(t);
        (0..self.parameters(template)).any(|i| {
            let given = self.given(t, i);
            given.is_some_and(|given| given != t && self.any_part(given, test))
        })
    }

    /// Numerals that decide an argument of a generic type are naturals.
    pub(super) fn fix(&mut self, t: Ty) -> Option<Ty> {
        let root = self.root(t);
        if root < OPEN {
            return Some(root);
        }
        for i in 0..self.opened[entry(root)].args.len() {
            let t = self.root(self.argument(root, i));
            if self.undecided(t) {
                self.unify(t, NAT)?;
            } else {
                self.fix(t)?;
            }
        }
        self.open_layout(root);
        Some(self.root(root))
    }
    /// A later use can choose the width of a word passed to `to_nat`.
    pub(super) fn unsigned(&mut self, t: Ty) {
        if self.undecided(t) {
            self.pending.push((t, Need::Unsigned));
        }
    }
    pub(super) fn argument(&self, root: Ty, i: usize) -> Ty {
        self.opened[entry(root)].args[i]
    }

    fn unify_open(&mut self, low: Ty, high: Ty) -> Option<Ty> {
        let i = entry(high);
        let layout = self.opened[i].layout;
        if layout == LIST {
            // A range has no items in memory.
            let Some(item) = self.item(low).filter(|_| low != RANGE) else {
                return self.fail(match low {
                    TRY..=LAST | FAILED => "incompatible result",
                    _ => "incompatible list types",
                });
            };
            let own = self.opened[i].args[0];
            self.opened[i].parent = low;
            self.unify(item, own)?;
            return Some(self.root(low));
        }
        let guess = self.opened[i].args.is_empty();
        if self.template(low) != layout || low == layout && !guess {
            return self.fail("expected another type");
        }
        self.opened[i].parent = low;
        let args = std::mem::take(&mut self.opened[i].args);
        for (j, t) in args.into_iter().enumerate() {
            let arg = self.given(low, j)?;
            self.unify(t, arg)?;
        }
        Some(self.root(low))
    }

    #[cold]
    pub(super) fn fail<T>(&mut self, message: impl Into<String>) -> Option<T> {
        self.error = Some(message.into());
        None
    }

    // A variable bound to a list may later receive more than just numerals.
    fn bind(&mut self, t: Ty, var: Ty) -> Option<Ty> {
        let i = slot(var);
        let v = self.vars[i];
        if t == NUM {
            if v.minimum == 0 {
                self.vars[i].minimum = U8.try_into().unwrap();
            }
            return Some(var);
        }
        if variable(t) {
            let root = &mut self.vars[slot(t)];
            root.minimum = root.minimum.max(v.minimum);
            root.exact &= v.exact;
            root.never &= v.never;
        } else if matches!(t, U8..=U64) && t < Ty::from(v.minimum) {
            return self.fail("integer literal too large");
        } else if v.minimum != 0 && !integer(t) {
            return self.fail("expected an integer");
        }
        self.vars[i].parent = t;
        Some(self.vars[i].parent)
    }

    fn bind_open(&mut self, t: Ty, var: Ty) -> Option<Ty> {
        if self.mentions(t, var) {
            return self.fail("a type can't contain itself");
        }
        self.bind(t, var)
    }

    /// A non-returning expression fits any slot. The converse does not hold.
    pub(super) fn supply(&mut self, actual: Ty, expected: Ty) -> Option<()> {
        if expected == NOTHING && !self.is_never(actual) {
            let t = self.root(actual);
            if !variable(t) || self.undecided(t) {
                return self.fail("no value has type `[]`");
            }
        }
        self.unify(actual, expected)
    }

    pub(super) fn unify(&mut self, a: Ty, b: Ty) -> Option<()> {
        if a == b {
            return Some(());
        }
        let (a, b) = (self.root(a), self.root(b));
        self.merge(a, b).map(|_| ())
    }

    /// Unify two roots and return their common type.
    fn merge(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let (low, high) = (a.min(b), a.max(b));
        self.fail(match high {
            _ if low == high => return Some(low),
            FIRST..OPEN => return self.bind(low, high),
            OPEN.. if variable(low) => return self.bind_open(high, low),
            _ if low == NOTHING => return Some(high),
            OPEN.. => return self.unify_open(low, high),
            NUM if integer(low) => return Some(low),
            TRY..=LAST | FAILED => "incompatible result",
            _ if high == NOTHING => return Some(low),
            _ if low == HOST || high == HOST => "cannot mix a Host and another type",
            TEXT | TEXTS | STATUS => "incompatible text or stream type",
            F64 => "expected F64",
            RECORD..=END_RECORD => "expected a record",
            RANGE | INTS..=ROWS | EMPTY => "incompatible list types",
            U32 => "expected U32",
            U16 => "expected U16",
            U8 => "expected U8",
            U64 => "expected U64",
            INT => "expected Int",
            NAT if low == INT => "cannot mix Nat and Int",
            NAT => "expected Nat",
            NUM => "expected an integer",
            _ => "cannot mix Bool and integer",
        })
    }

    /// Give a function its result type once every clause is known.
    pub(super) fn result(&mut self, var: Ty, ty: Ty) -> Option<()> {
        let root = self.root(var);
        let ty = self.root(ty);
        let never = self.is_never(ty);
        self.unify(ty, root)?;
        if never && variable(self.root(root)) {
            let i = slot(self.root(root));
            self.vars[i].never = true;
        }
        Some(())
    }

    // A forward call may produce a pointer. Check unresolved uses once
    // all bodies have supplied their result types.
    pub(super) fn number(&mut self, ty: Ty) -> Option<()> {
        let root = self.root(ty);
        self.require(root, Need::Number(true))
    }

    pub(super) fn field(&mut self, ty: Ty, lists: bool) -> Option<()> {
        let root = self.root(ty);
        self.require(root, Need::Field(lists))
    }

    // A constraint on a forward call can be checked once the callee is read.
    fn require(&mut self, t: Ty, need: Need) -> Option<()> {
        let pointer = matches!(t, RECORD..=ROWS | EMPTY | TEXT | STATUS |
            TRY..=LAST | OPEN..);
        match need {
            Need::Signed if t == INT => (),
            Need::Signed => return self.fail("negative result needs Int"),
            Need::Unsigned if matches!(t, NAT..=NUM) => (),
            Need::Unsigned => return self.fail("expected an unsigned number"),
            _ if integer(t) || self.undecided(t) => (),
            _ if variable(t) => self.pending.push((t, need)),
            _ if t == NOTHING => (),
            Need::Number(true) if t == F64 => (),
            Need::Number(_) => return self.fail("expected a number"),
            Need::Field(_) if matches!(t, BOOL | F64) => (),
            Need::Field(true) if pointer => (),
            Need::Field(_) => return self.fail("expected a scalar value"),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some((t, need)) = self.pending.pop() {
            let t = self.root(t);
            if !variable(t) || matches!(need, Need::Signed) {
                self.require(t, need)?;
            }
        }
        Some(())
    }

    /// The type of a value that can be either of two.
    pub(super) fn common(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let ty = self.operand(a, b)?;
        Some(self.open(ty))
    }

    pub(super) fn operand(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let (a, b) = (self.root(a), self.root(b));
        self.merge(a, b)
    }

    /// The result type of an operator. Numerals give a numeral.
    pub(super) fn binary(&mut self, op: Bin, a: Ty, b: Ty) -> Option<Ty> {
        if matches!(op, Bin::Shl | Bin::Shr) {
            self.unify(b, NAT)?;
            let a = self.root(a);
            if a == INT {
                return self.fail("an Int has no shifts");
            }
            self.require(a, Need::Number(false))?;
            // Only a numeral amount keeps the result exact at every type.
            let fixed = self.root(b) == NUM;
            return Some(if fixed { a } else { self.open(a) });
        }
        let ty = self.operand(a, b)?;
        if op.compares() {
            self.require(ty, Need::Field(false))?;
            return Some(if op == Bin::Order { U64 } else { BOOL });
        }
        if op == Bin::Xor && ty == BOOL {
            return Some(BOOL);
        }
        let bits = matches!(op, Bin::And | Bin::Or | Bin::Xor);
        if bits && ty == INT {
            return self.fail("an Int has no bitwise operators");
        }
        self.require(ty, Need::Number(!bits && op != Bin::Rem))?;
        Some(ty)
    }
}
