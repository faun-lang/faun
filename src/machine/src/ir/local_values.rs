//! Per-function facts indexed by the value IDs of a frozen program.
//! Keep one offset per global ID and only the current function's payload.

use super::{Program, ValueId};

pub(super) struct LocalValues<T> {
    slots: Vec<usize>,
    base: usize,
    values: Vec<T>,
}

impl<T> LocalValues<T> {
    pub(super) fn new(program: &Program) -> Self {
        Self {
            slots: vec![0; program.values_count()],
            base: 1,
            values: Vec::new(),
        }
    }

    /// Advancing the base makes previous slots stale without clearing them.
    pub(super) fn clear(&mut self) {
        self.base += self.values.len();
        self.values.clear();
    }

    pub(super) fn insert(&mut self, value: ValueId, fact: T) {
        self.slots[value.index()] = self.base + self.values.len();
        self.values.push(fact);
    }

    pub(super) fn get(&self, value: ValueId) -> Option<&T> {
        self.values
            .get(self.slots[value.index()].checked_sub(self.base)?)
    }
}

impl<T> std::ops::Index<ValueId> for LocalValues<T> {
    type Output = T;
    fn index(&self, value: ValueId) -> &T {
        &self.values[self.slots[value.index()] - self.base]
    }
}

impl<T> std::ops::IndexMut<ValueId> for LocalValues<T> {
    fn index_mut(&mut self, value: ValueId) -> &mut T {
        &mut self.values[self.slots[value.index()] - self.base]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reusing_a_slot_does_not_transfer_a_fact_to_another_function() {
        let (mut program, entry) = Program::new("entry");
        program.define(entry, |b, _| {
            let a = b.constant(crate::ir::Class::Word, 0);
            let _ = b.constant(crate::ir::Class::Word, 1);
            b.ret(&[a]);
        });
        let mut values = LocalValues::new(&program);
        let first = ValueId::at(0);
        let second = ValueId::at(1);
        values.insert(first, 7);
        values.clear();
        values.insert(second, 9);
        assert_eq!(values.get(first), None);
        assert_eq!(values[second], 9);
    }
}
