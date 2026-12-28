//! Scalar and recursive type constraints for a compilation.

use super::ssa::{Bin, narrow, wide};

pub(crate) type Ty = u32;

pub(super) const INT: Ty = 0;
pub(super) const BOOL: Ty = 1;
pub(super) const U64: Ty = 2;
pub(super) const RANGE: Ty = 3;
pub(super) const NAT: Ty = 4;
pub(super) const FOUND: Ty = 5;
pub(super) const DATA: Ty = 6;
pub(super) const F64: Ty = 7;
pub(super) const PAIR: Ty = 8;
pub(super) const EMPTY: Ty = 9;
pub(super) const TEXT: Ty = 10;
pub(super) const TEXTS: Ty = 11;
pub(super) const STATUS: Ty = 12;
pub(super) const U32: Ty = 13;
pub(super) const U16: Ty = 14;
pub(super) const U8: Ty = 15;
/// A numeral below 2^61, which has the same bits at every integer type.
pub(super) const NUM: Ty = 16;
pub(super) const TUPLE: Ty = 17;
// A missing index, list or record uses -1, outside the range of these payloads.
pub(super) const TRY_NAT: Ty = 18;
pub(super) const TRY_INTS: Ty = 19;
pub(super) const TRY_NATS: Ty = 20;
pub(super) const TRY_BYTES: Ty = 21;
pub(super) const TRY_PAIR: Ty = 22;

// Each nesting level has one slot per kind of word or record layout.
pub(super) const RECORD: Ty = 24;
pub(super) const END_RECORD: Ty = RECORD + 31;
// Lists of integers come first.
pub(super) const INTS: Ty = END_RECORD + 1;
pub(super) const NATS: Ty = INTS + 1;
pub(super) const BYTES: Ty = INTS + 2;
pub(super) const SHORTS: Ty = INTS + 3;
pub(super) const DWORDS: Ty = INTS + 4;
pub(super) const LONGS: Ty = INTS + 5;
/// A list of numerals that fits any integer type.
pub(super) const NUMS: Ty = INTS + 6;
pub(super) const DOUBLES: Ty = INTS + 7;
pub(super) const FLAGS: Ty = INTS + 8;
pub(super) const RECORDS: Ty = FLAGS + 1;
pub(super) const END_RECORDS: Ty = RECORDS + END_RECORD - RECORD;
pub(super) const STRIDE: Ty = END_RECORDS + 1 - INTS;
pub(super) const END_LIST: Ty = INTS + 4 * STRIDE - 1;
pub(super) const ROWS: Ty = END_LIST + 1;
pub(super) const TRY_RECORD: Ty = ROWS + 1;
pub(super) const LAST: Ty = TRY_RECORD + END_RECORD - RECORD;
const _: () = assert!(LAST < 254);

/// The first type of a record whose uses can still decide its numerals.
const OPEN: Ty = 1 << 30;

/// Numerals of at least this size, and other numbers outside
/// `-SMALL..SMALL`, are pointers.
pub(super) const SMALL: i64 = 1 << 61;

pub(super) const fn integer(t: Ty) -> bool {
    matches!(t, INT | NAT | U64 | U32 | U16 | U8 | NUM)
}

/// A list without its outer layers, and how many it had.
pub(super) const fn inner(t: Ty) -> Option<(Ty, Ty)> {
    match t {
        INTS..=END_LIST => Some((INTS + (t - INTS) % STRIDE, (t - INTS) / STRIDE)),
        _ => None,
    }
}

/// Whether a list, or the lists in it, hold numerals.
pub(super) const fn numerals(t: Ty) -> bool {
    matches!(inner(t), Some((NUMS, _)))
}

// Whether a list of numerals can have type `t`.
pub(super) const fn holds_numerals(list: Ty, t: Ty) -> bool {
    match (inner(list), inner(t)) {
        (Some((NUMS, m)), Some((INTS..=LONGS, n))) => m == n,
        _ => false,
    }
}

/// The type of what a list holds in its innermost layer. Other types are
/// their own.
pub(super) fn leaf(t: Ty) -> Ty {
    inner(t).map_or(t, |(list, _)| crate::front::loops::item(list).unwrap())
}

pub(super) const fn word_equality(t: Ty) -> bool {
    matches!(t, BYTES..=LONGS | FLAGS)
}

pub(super) const fn result(t: Ty) -> Option<Ty> {
    Some(match t {
        NAT | NUM => TRY_NAT,
        INTS => TRY_INTS,
        NATS => TRY_NATS,
        BYTES => TRY_BYTES,
        RECORD..=END_RECORD => t - RECORD + TRY_RECORD,
        _ => return None,
    })
}

pub(super) const fn payload(t: Ty) -> Option<Ty> {
    Some(match t {
        TRY_NAT => NAT,
        TRY_INTS => INTS,
        TRY_NATS => NATS,
        TRY_BYTES => BYTES,
        TRY_RECORD..=LAST => t - TRY_RECORD + RECORD,
        _ => return None,
    })
}

#[derive(Clone, Copy)]
struct Var {
    parent: Ty,
    /// An integer that is a `Nat` unless its uses say otherwise.
    numeral: bool,
    /// The last function whose body can still decide the type.
    owner: u32,
}

// A record with numerals takes the only layout that has its field names, but
// its fields don't need the declared types unless something else asks for them.
struct Open {
    parent: Ty,
    layout: Ty,
    /// The type of each field, or of what a list holds, and the declared one.
    fields: Vec<(Ty, Ty)>,
    /// Some value uses the declared types, so the others must agree in the end.
    strict: bool,
}

#[derive(Default)]
pub(super) struct Types {
    records: Vec<Open>,
    vars: Vec<Var>,
    empty: Vec<Ty>,
    scalars: Vec<(Ty, bool)>,
    /// Operands of arithmetic, and whether they can be doubles.
    numbers: Vec<(Ty, bool)>,
    pub(super) error: Option<String>,
}
impl Types {
    pub(super) fn new() -> Self {
        Self {
            vars: (0..=LAST)
                .map(|parent| Var {
                    parent,
                    numeral: false,
                    owner: 0,
                })
                .collect(),
            ..Self::default()
        }
    }
    /// A type that function `owner` decides.
    pub(super) fn fresh(&mut self, owner: usize) -> Ty {
        self.var(narrow(owner), false)
    }
    fn var(&mut self, owner: u32, numeral: bool) -> Ty {
        let parent = Ty::try_from(self.vars.len()).expect("too many type variables");
        self.vars.push(Var {
            parent,
            numeral,
            owner,
        });
        parent
    }
    /// The type of an integer that isn't a numeral, but was computed from some.
    pub(super) fn numeral(&mut self, owner: usize) -> Ty {
        self.var(narrow(owner), true)
    }
    /// Give a value that varies its own type if it starts as a numeral.
    pub(super) fn open(&mut self, t: Ty) -> Ty {
        if t == NUM { self.numeral(0) } else { t }
    }
    /// Whether a type was made for a numeral. Its uses can have decided it.
    pub(super) fn numeral_at(&self, t: Ty) -> bool {
        self.vars[wide(t)].numeral
    }
    /// Whether only its uses decide the type of an integer.
    pub(super) fn undecided(&self, root: Ty) -> bool {
        root > LAST && root < OPEN && self.vars[wide(root)].numeral
    }
    pub(super) fn owner(&self, root: Ty) -> usize {
        wide(self.vars[wide(root)].owner)
    }
    /// Let a later function decide a type.
    pub(super) fn defer(&mut self, t: Ty, owner: usize) {
        let root = self.root(t);
        if root > LAST && root < OPEN {
            let var = &mut self.vars[wide(root)];
            var.owner = var.owner.max(narrow(owner));
        }
    }
    pub(super) fn empty_list(&mut self) -> Ty {
        let t = self.fresh(0);
        self.empty.push(t);
        t
    }
    #[inline]
    pub(super) fn root(&mut self, mut t: Ty) -> Ty {
        while t > LAST {
            if t >= OPEN {
                let parent = self.records[wide(t - OPEN)].parent;
                if parent == t {
                    break;
                }
                t = parent;
                continue;
            }
            let i = wide(t);
            let mut parent = self.vars[i].parent;
            if parent == t {
                break;
            }
            if parent < OPEN {
                parent = self.vars[wide(parent)].parent;
                self.vars[i].parent = parent;
            }
            t = parent;
        }
        t
    }

    /// A record type with a layout, given what each field holds and the
    /// declared type of that.
    pub(super) fn open_record(&mut self, layout: Ty, fields: Vec<(Ty, Ty)>) -> Ty {
        let parent = OPEN + narrow(self.records.len());
        self.records.push(Open {
            parent,
            layout,
            fields,
            strict: false,
        });
        parent
    }
    pub(super) const fn is_open(root: Ty) -> bool {
        root >= OPEN
    }
    /// The type that decides how a value is stored.
    pub(super) fn layout(&mut self, t: Ty) -> Ty {
        let root = self.root(t);
        if root >= OPEN {
            self.records[wide(root - OPEN)].layout
        } else {
            root
        }
    }
    /// Use the declared types from now on.
    pub(super) fn declared(&mut self, t: Ty) -> Ty {
        let root = self.root(t);
        if root >= OPEN {
            self.records[wide(root - OPEN)].strict = true;
        }
        self.layout(root)
    }
    pub(super) fn open_field(&self, root: Ty, i: usize) -> Ty {
        self.records[wide(root - OPEN)].fields[i].0
    }

    fn unify_record(&mut self, low: Ty, high: Ty) -> Option<()> {
        let i = wide(high - OPEN);
        if low > LAST && low < OPEN {
            let var = &mut self.vars[wide(low)];
            if var.numeral {
                return self.fail("expected an integer");
            }
            var.parent = high;
            return Some(());
        }
        if self.layout(low) != self.records[i].layout {
            return self.fail("expected a record");
        }
        self.records[i].parent = low;
        let fields = std::mem::take(&mut self.records[i].fields);
        for (j, (t, declared)) in fields.into_iter().enumerate() {
            let other = if low >= OPEN {
                self.open_field(low, j)
            } else {
                declared
            };
            self.unify(t, other)?;
        }
        if low >= OPEN {
            let strict = self.records[i].strict;
            self.records[wide(low - OPEN)].strict |= strict;
        }
        Some(())
    }

    fn agrees(&mut self, t: Ty, declared: Ty) -> bool {
        let root = self.root(t);
        if root >= OPEN {
            let fields = std::mem::take(&mut self.records[wide(root - OPEN)].fields);
            return fields.into_iter().all(|(t, d)| self.agrees(t, d));
        }
        root == declared || declared == NAT && self.undecided(root)
    }

    #[cold]
    pub(super) fn fail<T>(&mut self, message: impl Into<String>) -> Option<T> {
        self.error = Some(message.into());
        None
    }

    pub(super) fn argument(&mut self, actual: Ty, expected: Ty) -> Option<()> {
        match (actual, expected) {
            (EMPTY, INTS..=END_LIST) => Some(()),
            _ => self.unify(actual, expected),
        }
    }

    // Join the variable `high` with an older variable or a known type.
    fn bind(&mut self, low: Ty, high: Ty) -> Option<()> {
        let var = self.vars[wide(high)];
        if low > LAST {
            let other = &mut self.vars[wide(low)];
            other.numeral |= var.numeral;
            other.owner = other.owner.max(var.owner);
        } else if low == NUM {
            self.vars[wide(high)].numeral = true;
            return Some(());
        } else if var.numeral && !integer(low) {
            return self.fail("expected an integer");
        }
        // Other uses of the variable can hold more than numerals.
        let list = if numerals(low) {
            low - NUMS + NATS
        } else {
            low
        };
        self.vars[wide(high)].parent = list;
        Some(())
    }

    pub(super) fn unify(&mut self, a: Ty, b: Ty) -> Option<()> {
        if a == b {
            return Some(());
        }
        let a = self.root(a);
        let b = self.root(b);
        let (low, high) = (a.min(b), a.max(b));
        if low == high {
            return Some(());
        }
        if high >= OPEN {
            return self.unify_record(low, high);
        }
        if high > LAST {
            return self.bind(low, high);
        }
        if a == NUM && integer(b)
            || b == NUM && integer(a)
            || holds_numerals(a, b)
            || holds_numerals(b, a)
        {
            return Some(());
        }
        self.fail(match high {
            TRY_NAT..=TRY_PAIR | TRY_RECORD..=LAST => "incompatible result",
            TEXT..=STATUS => "incompatible text or stream type",
            DATA => "incompatible recursive type",
            F64 => "expected F64",
            RECORD..=END_RECORD => "expected a record",
            PAIR => "expected a pair",
            RANGE | FOUND | INTS..=ROWS | EMPTY => "incompatible list types",
            U32 => "expected U32",
            U16 => "expected U16",
            U8 => "expected U8",
            TUPLE => "expected a tuple",
            U64 => "expected U64",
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
        if root > LAST && numerals(ty) {
            self.vars[wide(root)].parent = ty;
            return Some(());
        }
        self.unify(root, ty)
    }

    // A forward call may produce a pointer. Check unresolved uses once
    // all bodies have supplied their result types.
    pub(super) fn scalar(&mut self, ty: Ty) -> Option<()> {
        self.field(ty, false)
    }

    pub(super) fn field(&mut self, ty: Ty, lists: bool) -> Option<()> {
        match self.root(ty) {
            BOOL | F64 | FOUND => (),
            t if integer(t) => (),
            RECORD..=ROWS | EMPTY | TEXT..=STATUS | TRY_NAT..=TRY_BYTES | TRY_RECORD..=LAST
                if lists => {}
            ..=LAST => return self.fail("expected a scalar value"),
            var if self.undecided(var) || lists && var >= OPEN => (),
            OPEN.. => return self.fail("expected a scalar value"),
            _ => self.scalars.push((ty, lists)),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some(t) = self.empty.pop() {
            if !matches!(self.root(t), INTS..=END_LIST | EMPTY) {
                return self.fail("expected a list");
            }
        }
        while let Some((var, lists)) = self.scalars.pop() {
            let ty = self.layout(var);
            if ty <= LAST {
                self.field(ty, lists)?;
            }
        }
        while let Some((var, doubles)) = self.numbers.pop() {
            let ty = self.layout(var);
            if ty <= LAST && !(integer(ty) || doubles && ty == F64) {
                return self.fail("expected a number");
            }
        }
        for i in 0..self.records.len() {
            let t = OPEN + narrow(i);
            let record = &self.records[i];
            if record.strict && record.parent == t && !self.agrees(t, record.layout) {
                return self.fail("a record of numerals needs a type");
            }
        }
        Some(())
    }

    /// The type of a value that can be either of two.
    pub(super) fn common(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let ty = self.operand(a, b)?;
        Some(self.open(ty))
    }

    fn operand(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        if a == b && a <= LAST {
            return Some(a);
        }
        let (a, b) = (self.root(a), self.root(b));
        match (a, b) {
            (EMPTY, t @ (TEXTS | INTS..=END_LIST)) | (t @ (TEXTS | INTS..=END_LIST), EMPTY) => {
                return Some(t);
            }
            // An empty row fits any list of lists.
            (ROWS, t) | (t, ROWS) if (END_RECORDS + 1..=END_LIST).contains(&t) => return Some(t),
            _ => self.unify(a, b)?,
        }
        let (a, b) = (self.root(a), self.root(b));
        Some(if a == NUM || numerals(a) { b } else { a })
    }

    /// The result type of an operator. Numerals give a numeral.
    pub(super) fn binary(&mut self, op: Bin, a: Ty, b: Ty) -> Option<Ty> {
        if matches!(op, Bin::Shl | Bin::Shr) {
            self.unify(b, NAT)?;
            let a = self.root(a);
            if a == INT {
                return self.fail("an Int has no shifts");
            }
            self.number(a, false)?;
            // Only a numeral amount keeps the result exact at every type.
            let fixed = self.root(b) == NUM;
            return Some(if fixed { a } else { self.open(a) });
        }
        let ty = self.operand(a, b)?;
        if matches!(op, Bin::Eq | Bin::Ne) {
            self.scalar(ty)?;
            return Some(BOOL);
        }
        let bits = matches!(op, Bin::And | Bin::Or | Bin::Xor);
        if bits && ty == INT {
            return self.fail("an Int has no bitwise operators");
        }
        self.number(ty, !bits && op != Bin::Rem)?;
        Some(if op.compares() { BOOL } else { ty })
    }

    fn number(&mut self, ty: Ty, doubles: bool) -> Option<()> {
        if ty > LAST && ty < OPEN {
            if !self.undecided(ty) {
                self.numbers.push((ty, doubles));
            }
        } else if !(integer(ty) || doubles && ty == F64) {
            return self.fail("expected a number");
        }
        Some(())
    }
}
