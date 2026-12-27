//! Scalar and recursive type constraints for a compilation.
use super::{Bin, wide};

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
pub(super) const WORDS: Ty = 9;
pub(super) const DOUBLES: Ty = 10;
pub(super) const DWORDS: Ty = 11;
pub(super) const LONGS: Ty = 12;
pub(super) const RECORDS: Ty = 13;
pub(super) const PAIR: Ty = 14;
pub(super) const EMPTY: Ty = 15;
pub(super) const RECORD: Ty = 16;
pub(super) const NATURAL: Ty = 20;
pub(super) const U32: Ty = 21;
pub(super) const TUPLE: Ty = 22;
pub(super) const TEXT: Ty = 17;
pub(super) const TEXTS: Ty = 18;
pub(super) const STATUS: Ty = 19;
// A missing index or list uses -1, outside the range of either payload.
pub(super) const TRY_NAT: Ty = 23;
pub(super) const TRY_WORDS: Ty = 24;
pub(super) const LAST: Ty = TRY_WORDS;

pub(super) struct Types {
    parent: Vec<Ty>,
    empty: Vec<Ty>,
    scalars: Vec<(Ty, bool)>,
    pub(super) error: Option<String>,
}
impl Types {
    pub(super) fn new() -> Self {
        Self {
            empty: vec![],
            parent: (0..=LAST).collect(),
            error: None,
            scalars: vec![],
        }
    }
    pub(super) fn fresh(&mut self) -> Ty {
        let result = Ty::try_from(self.parent.len()).expect("too many type variables");
        self.parent.push(result);
        result
    }
    pub(super) fn empty_list(&mut self) -> Ty {
        let t = self.fresh();
        self.empty.push(t);
        t
    }
    #[inline]
    pub(super) fn root(&mut self, mut t: Ty) -> Ty {
        while t > LAST {
            let i = wide(t);
            let parent = self.parent[i];
            if parent == t {
                break;
            }
            t = self.parent[wide(parent)];
            self.parent[i] = t;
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
            (INT, NAT) | (INT | NAT, U64 | U32) | (EMPTY, WORDS..=RECORDS) => Some(()),
            _ => self.unify(actual, expected),
        }
    }

    pub(super) fn unify(&mut self, a: Ty, b: Ty) -> Option<()> {
        if a == b {
            return Some(());
        }
        let a = self.root(a);
        let b = self.root(b);
        if a != b {
            match a.max(b) {
                NAT if a.min(b) == INT => (),
                TRY_NAT | TRY_WORDS => return self.fail("incompatible result"),
                TEXT..=STATUS => return self.fail("incompatible text or stream type"),
                DATA => return self.fail("incompatible recursive type"),
                F64 => return self.fail("expected F64"),
                NATURAL => return self.fail("expected the local natural type"),
                RECORD => return self.fail("expected a record"),
                PAIR => return self.fail("expected a pair"),
                RANGE..=FOUND | WORDS..=RECORDS | EMPTY => {
                    return self.fail("incompatible list types");
                }
                U32 => return self.fail("expected U32"),
                TUPLE => return self.fail("expected a tuple"),
                U64 => return self.fail("expected U64"),
                BOOL => return self.fail("cannot mix Bool and integer"),
                var => self.parent[wide(var)] = a.min(b),
            }
        }
        Some(())
    }

    // A forward call may produce a pointer. Check unresolved uses once
    // all bodies have supplied their result types.
    pub(super) fn scalar(&mut self, ty: Ty) -> Option<()> {
        self.field(ty, false)
    }

    pub(super) fn field(&mut self, ty: Ty, lists: bool) -> Option<()> {
        match self.root(ty) {
            INT | NAT | BOOL | U32 | U64 | F64 | FOUND | NATURAL => (),
            WORDS..=RECORDS | EMPTY | RECORD | TEXT..=STATUS | TRY_NAT | TRY_WORDS if lists => (),
            RANGE..=DATA | WORDS..=RECORD | TUPLE | TRY_NAT | TRY_WORDS | TEXT..=STATUS => {
                return self.fail("expected a scalar value");
            }
            _ => self.scalars.push((ty, lists)),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some(t) = self.empty.pop() {
            if !matches!(self.root(t), WORDS..=RECORDS | EMPTY) {
                return self.fail("expected a list");
            }
        }
        while let Some((var, lists)) = self.scalars.pop() {
            let ty = self.root(var);
            if ty <= LAST {
                self.field(ty, lists)?;
            }
        }
        Some(())
    }

    pub(super) fn common(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        if a == b && a <= LAST {
            return Some(a);
        }
        let (a, b) = (self.root(a), self.root(b));
        if matches!((a, b), (EMPTY, WORDS..=RECORDS) | (WORDS..=RECORDS, EMPTY)) {
            return Some(a.min(b));
        }
        if matches!((a, b), (INT, NAT) | (NAT, INT)) {
            return Some(NAT);
        }
        if matches!((a, b), (U32, INT | NAT) | (INT | NAT, U32)) {
            return Some(U32);
        }
        if matches!((a, b), (U64, INT | NAT) | (INT | NAT, U64)) {
            return Some(U64);
        }
        if a != b {
            self.unify(a, b)?;
        }
        Some(a.min(b))
    }

    pub(super) fn binary(&mut self, op: Bin, a: Ty, b: Ty) -> Option<(Bin, Ty)> {
        let operand = self.common(a, b)?;
        if operand == F64 {
            let op = match op {
                Bin::Eq => return Some((Bin::FCompare(0), BOOL)),
                Bin::Ne => return Some((Bin::FCompare(4), BOOL)),
                Bin::Lt => return Some((Bin::FCompare(1), BOOL)),
                Bin::Le => return Some((Bin::FCompare(2), BOOL)),
                Bin::Gt => return Some((Bin::FCompare(5), BOOL)),
                Bin::Ge => return Some((Bin::FCompare(6), BOOL)),
                Bin::Add => Bin::FAdd,
                Bin::Sub => Bin::FSub,
                Bin::Mul => Bin::FMul,
                Bin::Div => Bin::FDiv,
                _ => return self.fail("unsupported F64 operator"),
            };
            return Some((op, F64));
        }
        if matches!(op, Bin::Eq | Bin::Ne) {
            self.scalar(operand)?;
            return Some((op, BOOL));
        }
        let (op, ty) = if matches!(operand, U32 | U64) {
            let unsigned = match op {
                Bin::Div => Bin::UDiv,
                Bin::Rem => Bin::URem,
                Bin::Lt => Bin::Ult,
                Bin::Le => Bin::Ule,
                Bin::Gt => Bin::Ugt,
                Bin::Ge => Bin::Uge,
                _ => op,
            };
            (unsigned, operand)
        } else if operand == NAT {
            (if op == Bin::Sub { Bin::NatSub } else { op }, NAT)
        } else {
            if operand != INT {
                self.unify(operand, INT)?;
            }
            (op, INT)
        };
        let arithmetic = !matches!(
            op,
            Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge | Bin::Ult | Bin::Ule | Bin::Ugt | Bin::Uge
        );
        Some((op, if arithmetic { ty } else { BOOL }))
    }
}
