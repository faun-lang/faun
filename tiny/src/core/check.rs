//! Scalar and recursive type constraints for a compilation.
use super::Bin;

pub(super) const INT: usize = 0;
pub(super) const BOOL: usize = 1;
pub(super) const U64: usize = 2;
pub(super) const RANGE: usize = 3;
pub(super) const ITEMS: usize = 4;
pub(super) const FLAGS: usize = 5;
pub(super) const FOUND: usize = 6;
pub(super) const DATA: usize = 7;

pub(super) const F64: usize = 8;
pub(super) const WORDS: usize = 9;
pub(super) const DOUBLES: usize = 10;
pub(super) const LONGS: usize = 11;
pub(super) const PAIR: usize = 12;
pub(super) const EMPTY: usize = 13;
pub(super) const RECORD: usize = 14;
pub(super) const NATURAL: usize = 15;
pub(super) const LAST: usize = NATURAL;

pub(super) struct Types {
    parent: Vec<usize>,
    empty: Vec<usize>,
    scalars: Vec<(usize, bool)>,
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
    pub(super) fn fresh(&mut self) -> usize {
        let result = self.parent.len();
        self.parent.push(result);
        result
    }
    pub(super) fn empty_list(&mut self) -> usize {
        let t = self.fresh();
        self.empty.push(t);
        t
    }
    pub(super) fn root(&mut self, mut t: usize) -> usize {
        while t > LAST && self.parent[t] != t {
            self.parent[t] = self.parent[self.parent[t]];
            t = self.parent[t];
        }
        t
    }

    #[cold]
    pub(super) fn fail<T>(&mut self, message: impl Into<String>) -> Option<T> {
        self.error = Some(message.into());
        None
    }

    pub(super) fn unify(&mut self, a: usize, b: usize) -> Option<()> {
        let a = self.root(a);
        let b = self.root(b);
        if a != b {
            match a.max(b) {
                DATA => return self.fail("incompatible recursive type"),
                F64 => return self.fail("expected F64"),
                NATURAL => return self.fail("expected the local natural type"),
                RECORD => return self.fail("expected a record"),
                PAIR => return self.fail("expected a pair"),
                RANGE..=FOUND | WORDS..=LONGS | EMPTY => {
                    return self.fail("incompatible list types");
                }
                U64 => return self.fail("expected U64"),
                BOOL => return self.fail("cannot mix Bool and integer"),
                var => self.parent[var] = a.min(b),
            }
        }
        Some(())
    }

    // A forward call may produce a pointer. Check unresolved uses once
    // all bodies have supplied their result types.
    pub(super) fn scalar(&mut self, ty: usize) -> Option<()> {
        self.field(ty, false)
    }

    pub(super) fn field(&mut self, ty: usize, lists: bool) -> Option<()> {
        match self.root(ty) {
            INT | BOOL | U64 | F64 | FOUND | NATURAL => (),
            WORDS..=LONGS | EMPTY if lists => (),
            RANGE..=DATA | WORDS..=RECORD => return self.fail("expected a scalar value"),
            _ => self.scalars.push((ty, lists)),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some(t) = self.empty.pop() {
            if !matches!(self.root(t), WORDS..=LONGS | EMPTY) {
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

    pub(super) fn common(&mut self, a: usize, b: usize) -> Option<usize> {
        let (a, b) = (self.root(a), self.root(b));
        if matches!((a, b), (EMPTY, WORDS..=LONGS) | (WORDS..=LONGS, EMPTY)) {
            return Some(a.min(b));
        }
        if matches!((a, b), (U64, INT) | (INT, U64)) {
            return Some(U64);
        }
        if a != b {
            self.unify(a, b)?;
        }
        Some(a.min(b))
    }

    pub(super) fn binary(&mut self, op: Bin, a: usize, b: usize) -> Option<(Bin, usize)> {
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
        let (op, ty) = if operand == U64 {
            let unsigned = match op {
                Bin::Div => Bin::UDiv,
                Bin::Rem => Bin::URem,
                Bin::Lt => Bin::Ult,
                Bin::Le => Bin::Ule,
                Bin::Gt => Bin::Ugt,
                Bin::Ge => Bin::Uge,
                _ => op,
            };
            (unsigned, U64)
        } else {
            self.unify(operand, INT)?;
            (op, INT)
        };
        let arithmetic = !matches!(
            op,
            Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge | Bin::Ult | Bin::Ule | Bin::Ugt | Bin::Uge
        );
        Some((op, if arithmetic { ty } else { BOOL }))
    }
}
