//! Scalar and recursive type constraints for a compilation.

#![expect(
    clippy::too_many_lines,
    reason = "functions here predate the limits and are still to split"
)]

use super::ssa::{Bin, wide};

pub(crate) type Ty = u32;

pub(super) const INT: Ty = 0;
pub(super) const BOOL: Ty = 1;
pub(super) const U64: Ty = 2;
pub(super) const RANGE: Ty = 3;
pub(super) const NAT: Ty = 4;
pub(super) const FOUND: Ty = 6;
pub(super) const DATA: Ty = 7;

pub(super) const F64: Ty = 8;

pub(super) const PAIR: Ty = 14;
pub(super) const EMPTY: Ty = 15;

pub(super) const TEXT: Ty = 17;
pub(super) const TEXTS: Ty = 18;
pub(super) const STATUS: Ty = 19;
pub(super) const U32: Ty = 20;
pub(super) const TUPLE: Ty = 21;
// A missing index, list or record uses -1, outside the range of these payloads.
pub(super) const TRY_NAT: Ty = 22;
pub(super) const TRY_WORDS: Ty = 23;
pub(super) const TRY_PAIR: Ty = 24;
pub(super) const U16: Ty = 25;

// Each nesting level has one slot per numeric or record layout.
pub(super) const RECORD: Ty = 32;
pub(super) const END_RECORD: Ty = RECORD + 31;
pub(super) const WORDS: Ty = END_RECORD + 1;
pub(super) const DOUBLES: Ty = WORDS + 1;
pub(super) const DWORDS: Ty = WORDS + 2;
pub(super) const LONGS: Ty = WORDS + 3;
pub(super) const SHORTS: Ty = WORDS + 4;
pub(super) const FLAGS: Ty = SHORTS + 1;
pub(super) const RECORDS: Ty = FLAGS + 1;
pub(super) const END_RECORDS: Ty = RECORDS + END_RECORD - RECORD;
pub(super) const STRIDE: Ty = END_RECORDS + 1 - WORDS;
pub(super) const END_LIST: Ty = WORDS + 4 * STRIDE - 1;
pub(super) const ROWS: Ty = END_LIST + 1;
pub(super) const TRY_RECORD: Ty = ROWS + 1;
pub(super) const LAST: Ty = TRY_RECORD + END_RECORD - RECORD;

pub(super) const fn result(t: Ty) -> Option<Ty> {
    Some(match t {
        NAT => TRY_NAT,
        WORDS => TRY_WORDS,
        RECORD..=END_RECORD => t - RECORD + TRY_RECORD,
        _ => return None,
    })
}

pub(super) const fn payload(t: Ty) -> Option<Ty> {
    Some(match t {
        TRY_NAT => NAT,
        TRY_WORDS => WORDS,
        TRY_RECORD..=LAST => t - TRY_RECORD + RECORD,
        _ => return None,
    })
}
const _: () = assert!(LAST < 254);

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
            (INT, NAT) | (INT | NAT, U64 | U32 | U16) | (EMPTY, WORDS..=END_LIST) => Some(()),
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
                TRY_NAT | TRY_WORDS | TRY_PAIR | TRY_RECORD..=LAST => {
                    return self.fail("incompatible result");
                }
                TEXT..=STATUS => return self.fail("incompatible text or stream type"),
                DATA => return self.fail("incompatible recursive type"),
                F64 => return self.fail("expected F64"),
                RECORD..=END_RECORD => return self.fail("expected a record"),
                PAIR => return self.fail("expected a pair"),
                RANGE..=FOUND | WORDS..=ROWS | EMPTY => {
                    return self.fail("incompatible list types");
                }
                U16 => return self.fail("expected U16"),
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
            INT | NAT | BOOL | U16 | U32 | U64 | F64 | FOUND => (),
            WORDS..=ROWS
            | EMPTY
            | RECORD..=END_RECORD
            | TEXT..=STATUS
            | TRY_NAT
            | TRY_WORDS
            | TRY_RECORD..=LAST
                if lists => {}
            ..=LAST => {
                return self.fail("expected a scalar value");
            }
            _ => self.scalars.push((ty, lists)),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some(t) = self.empty.pop() {
            if !matches!(self.root(t), WORDS..=END_LIST | EMPTY) {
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
        if matches!(
            (a, b),
            (EMPTY, TEXTS | WORDS..=END_LIST) | (TEXTS | WORDS..=END_LIST, EMPTY)
        ) {
            return Some(a.max(b));
        }
        if a.max(b) == ROWS && (END_RECORDS + 1..=END_LIST).contains(&a.min(b)) {
            return Some(a.min(b));
        }
        if matches!((a, b), (INT, NAT) | (NAT, INT)) {
            return Some(NAT);
        }
        if let (INT | NAT, t @ (U16 | U32 | U64)) | (t @ (U16 | U32 | U64), INT | NAT) = (a, b) {
            return Some(t);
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
                Bin::Eq | Bin::Ne | Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge => {
                    return Some((op, BOOL));
                }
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
        let (op, ty) = if matches!(operand, U16 | U32 | U64) {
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
