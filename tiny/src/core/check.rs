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

pub(super) struct Types {
    parent: Vec<usize>,
    scalars: Vec<usize>,
    pub(super) error: Option<String>,
}
impl Types {
    pub(super) fn new() -> Self {
        Self {
            parent: (0..=DATA).collect(),
            error: None,
            scalars: vec![],
        }
    }
    pub(super) fn fresh(&mut self) -> usize {
        let result = self.parent.len();
        self.parent.push(result);
        result
    }
    pub(super) fn root(&mut self, mut t: usize) -> usize {
        while t > DATA && self.parent[t] != t {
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
                RANGE..=FOUND => return self.fail("incompatible list types"),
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
        match ty {
            INT | BOOL | U64 | FOUND => (),
            RANGE..=DATA => return self.fail("expected a scalar value"),
            _ => self.scalars.push(ty),
        }
        Some(())
    }

    pub(super) fn finish(&mut self) -> Option<()> {
        while let Some(var) = self.scalars.pop() {
            if matches!(self.root(var), RANGE..=FLAGS | DATA) {
                return self.fail("a scalar value resolved to a list or recursive type");
            }
        }
        Some(())
    }

    pub(super) fn common(&mut self, a: usize, b: usize) -> Option<usize> {
        let (a, b) = (self.root(a), self.root(b));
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
        if matches!(op, Bin::Eq | Bin::Ne) {
            self.scalar(operand)?;
            return Some((op, BOOL));
        }
        let (op, ty) = if operand == U64 {
            let unsigned = match op {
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
        let arithmetic = matches!(op, Bin::Add | Bin::Sub | Bin::Mul);
        Some((op, if arithmetic { ty } else { BOOL }))
    }
}
