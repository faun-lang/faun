//! Scalar and recursive type constraints shared by both parsers.
use super::Bin;

pub(super) const INT: usize = 0;
pub(super) const BOOL: usize = 1;
pub(super) const RANGE: usize = 2;
pub(super) const ITEMS: usize = 3;
pub(super) const DATA: usize = 4;
pub(super) struct Types(Vec<usize>);
impl Types {
    pub(super) fn new() -> Self {
        Self(vec![INT, BOOL, RANGE, ITEMS, DATA])
    }
    pub(super) fn fresh(&mut self, arity: usize) -> usize {
        let result = self.0.len();
        self.0.extend(result..=result + arity);
        result
    }
    pub(super) fn root(&mut self, mut t: usize) -> usize {
        while self.0[t] != t {
            self.0[t] = self.0[self.0[t]];
            t = self.0[t];
        }
        t
    }

    pub(super) fn unify(&mut self, a: usize, b: usize) -> Result<(), String> {
        let a = self.root(a);
        let b = self.root(b);
        if a != b {
            match a.max(b) {
                DATA => return Err("incompatible recursive type".into()),
                RANGE..=ITEMS => return Err("incompatible list types".into()),
                BOOL => return Err("cannot mix Bool and integer".into()),
                var => self.0[var] = a.min(b),
            }
        }
        Ok(())
    }

    pub(super) fn binary(
        &mut self,
        op: Bin,
        a: usize,
        b: usize,
        has_data: bool,
    ) -> Result<usize, String> {
        self.unify(a, b)?;
        if (RANGE..=DATA).contains(&self.root(a)) {
            return Err("expected scalar operands".into());
        }
        if !matches!(op, Bin::Eq | Bin::Ne) {
            self.unify(a, INT)?;
        } else if has_data && self.root(a) > BOOL {
            return Err("comparison requires known scalar types".into());
        }
        Ok(if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            INT
        } else {
            BOOL
        })
    }
}
