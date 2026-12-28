//! Scalar and recursive type constraints for a compilation.
use super::ssa::{Bin, narrow, wide};

pub(crate) type Ty = u32;

pub(super) const INT: Ty = 0;
pub(super) const BOOL: Ty = 1;
pub(super) const U64: Ty = 2;
pub(super) const RANGE: Ty = 3;
pub(super) const NAT: Ty = 4;
pub(super) const FLAGS: Ty = 5;
pub(super) const FOUND: Ty = 6;
pub(super) const DATA: Ty = 7;

pub(super) const F64: Ty = 8;
// Lists of words. Those of integers come first.
pub(super) const INTS: Ty = 9;
pub(super) const NATS: Ty = 10;
pub(super) const BYTES: Ty = 11;
pub(super) const DWORDS: Ty = 12;
pub(super) const LONGS: Ty = 13;
/// A list of numerals that fits any integer type.
pub(super) const NUMS: Ty = 14;
pub(super) const DOUBLES: Ty = 15;
pub(super) const RECORDS: Ty = 16;
pub(super) const PAIR: Ty = 17;
pub(super) const EMPTY: Ty = 18;
pub(super) const RECORD: Ty = 19;
pub(super) const TEXT: Ty = 20;
pub(super) const TEXTS: Ty = 21;
pub(super) const STATUS: Ty = 22;
pub(super) const U32: Ty = 23;
pub(super) const U8: Ty = 24;
/// A numeral below 2^61, which has the same bits at every integer type.
pub(super) const NUM: Ty = 25;
pub(super) const TUPLE: Ty = 26;
// A missing index or list uses -1, outside the range of either payload.
pub(super) const TRY_NAT: Ty = 27;
pub(super) const TRY_INTS: Ty = 28;
pub(super) const TRY_NATS: Ty = 29;
pub(super) const TRY_BYTES: Ty = 30;
pub(super) const LAST: Ty = TRY_BYTES;

/// Numerals of at least this size, and other numbers outside
/// `-SMALL..SMALL`, are pointers.
pub(super) const SMALL: i64 = 1 << 61;

pub(super) const fn integer(t: Ty) -> bool {
    matches!(t, INT | NAT | U64 | U32 | U8 | NUM)
}

/// The list in a successful result.
pub(super) const fn payload(t: Ty) -> Ty {
    match t {
        TRY_NAT => NAT,
        TRY_INTS => INTS,
        TRY_NATS => NATS,
        _ => BYTES,
    }
}

#[derive(Clone, Copy)]
struct Var {
    parent: Ty,
    /// An integer that is a `Nat` unless its uses say otherwise.
    numeral: bool,
    /// The last function whose body can still decide the type.
    owner: u32,
}

pub(super) struct Types {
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
            empty: vec![],
            vars: (0..=LAST)
                .map(|parent| Var {
                    parent,
                    numeral: false,
                    owner: 0,
                })
                .collect(),
            error: None,
            scalars: vec![],
            numbers: vec![],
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
        root > LAST && self.vars[wide(root)].numeral
    }
    pub(super) fn owner(&self, root: Ty) -> usize {
        wide(self.vars[wide(root)].owner)
    }
    /// Let a later function decide a type.
    pub(super) fn defer(&mut self, t: Ty, owner: usize) {
        let root = self.root(t);
        if root > LAST {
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
            let i = wide(t);
            let parent = self.vars[i].parent;
            if parent == t {
                break;
            }
            t = self.vars[wide(parent)].parent;
            self.vars[i].parent = t;
        }
        t
    }

    #[cold]
    pub(super) fn fail<T>(&mut self, message: impl Into<String>) -> Option<T> {
        self.error = Some(message.into());
        None
    }

    pub(super) fn argument(&mut self, actual: Ty, expected: Ty) -> Option<()> {
        match (actual, expected) {
            (EMPTY, INTS..=RECORDS) => Some(()),
            _ => self.unify(actual, expected),
        }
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
        if high > LAST {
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
            self.vars[wide(high)].parent = if low == NUMS { NATS } else { low };
            return Some(());
        }
        if a == NUM && integer(b)
            || b == NUM && integer(a)
            || a == NUMS && matches!(b, INTS..=LONGS)
            || b == NUMS && matches!(a, INTS..=LONGS)
        {
            return Some(());
        }
        self.fail(match high {
            TRY_NAT..=TRY_BYTES => "incompatible result",
            TEXT..=STATUS => "incompatible text or stream type",
            DATA => "incompatible recursive type",
            F64 => "expected F64",
            RECORD => "expected a record",
            PAIR => "expected a pair",
            RANGE | FLAGS | FOUND | INTS..=RECORDS | EMPTY => "incompatible list types",
            U32 => "expected U32",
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
        if root > LAST && self.root(ty) == NUMS {
            self.vars[wide(root)].parent = NUMS;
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
            INT | NAT | BOOL | U8 | U32 | U64 | NUM | F64 | FOUND => (),
            INTS..=RECORDS | EMPTY | RECORD | TEXT..=STATUS | TRY_NAT..=TRY_BYTES if lists => (),
            ..=LAST => return self.fail("expected a scalar value"),
            var if self.undecided(var) => (),
            _ => self.scalars.push((ty, lists)),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some(t) = self.empty.pop() {
            if !matches!(self.root(t), INTS..=RECORDS | EMPTY) {
                return self.fail("expected a list");
            }
        }
        while let Some((var, lists)) = self.scalars.pop() {
            let ty = self.root(var);
            if ty <= LAST {
                self.field(ty, lists)?;
            }
        }
        while let Some((var, doubles)) = self.numbers.pop() {
            let ty = self.root(var);
            if ty <= LAST && !(integer(ty) || doubles && ty == F64) {
                return self.fail("expected a number");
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
            (EMPTY, INTS..=RECORDS) => return Some(b),
            (INTS..=RECORDS, EMPTY) => return Some(a),
            _ => self.unify(a, b)?,
        }
        let (a, b) = (self.root(a), self.root(b));
        Some(if matches!(a, NUM | NUMS) { b } else { a })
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
        if ty > LAST {
            if !self.undecided(ty) {
                self.numbers.push((ty, doubles));
            }
        } else if !(integer(ty) || doubles && ty == F64) {
            return self.fail("expected a number");
        }
        Some(())
    }
}
