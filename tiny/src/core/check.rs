//! Scalar and recursive type constraints for a compilation.
use super::Bin;

pub(super) const INT: usize = 0;
pub(super) const BOOL: usize = 1;
pub(super) const RANGE: usize = 2;
pub(super) const ITEMS: usize = 3;
pub(super) const DATA: usize = 4;
pub(super) struct Types {
    parent: Vec<usize>,
    pub(super) error: Option<String>,
}
impl Types {
    pub(super) fn new() -> Self {
        Self {
            parent: vec![INT, BOOL, RANGE, ITEMS, DATA],
            error: None,
        }
    }
    pub(super) fn fresh(&mut self) -> usize {
        let result = self.parent.len();
        self.parent.push(result);
        result
    }
    pub(super) fn root(&mut self, mut t: usize) -> usize {
        while self.parent[t] != t {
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
                RANGE..=ITEMS => return self.fail("incompatible list types"),
                BOOL => return self.fail("cannot mix Bool and integer"),
                var => self.parent[var] = a.min(b),
            }
        }
        Some(())
    }

    pub(super) fn binary(&mut self, op: Bin, a: usize, b: usize, has_data: bool) -> Option<usize> {
        self.unify(a, b)?;
        if (RANGE..=DATA).contains(&self.root(a)) {
            return self.fail("expected scalar operands");
        }
        if !matches!(op, Bin::Eq | Bin::Ne) {
            self.unify(a, INT)?;
        } else if has_data && self.root(a) > BOOL {
            return self.fail("comparison requires known scalar types");
        }
        Some(if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            INT
        } else {
            BOOL
        })
    }
}
