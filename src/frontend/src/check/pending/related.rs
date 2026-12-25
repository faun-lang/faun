//! Which pending methods can settle one another, so that a numeral's default
//! need not look at all the others again.

use super::{Checker, HashMap, Marks, Ty, View, free_variables};

/// The pending methods in groups that share no unknown type. What is learnt
/// of a type tells the methods of other groups nothing.
#[derive(Default)]
pub(super) struct Related {
    /// Leads from each unknown type to the one that names its group.
    leaders: HashMap<u32, u32>,
    methods: HashMap<u32, Vec<usize>>,
}

impl Related {
    fn leader(&self, mut variable: u32) -> Option<u32> {
        loop {
            let next = *self.leaders.get(&variable)?;
            if next == variable {
                return Some(variable);
            }
            variable = next;
        }
    }

    /// Put `method`, whose types have these `variables`, in one group with
    /// what else has any of them.
    fn add(&mut self, method: usize, variables: &[u32]) {
        let mut merged = vec![method];
        let mut largest = None;
        for &variable in variables {
            let leader = self.leader(variable);
            let Some(mut other) = leader.and_then(|leader| self.methods.remove(&leader)) else {
                continue;
            };
            if other.len() > merged.len() {
                std::mem::swap(&mut merged, &mut other);
                largest = leader;
            }
            merged.append(&mut other);
        }
        let Some(&first) = variables.first() else {
            return;
        };
        let leader = largest.unwrap_or(first);
        for &variable in variables {
            let old = self.leader(variable).unwrap_or(variable);
            self.leaders.insert(old, leader);
            self.leaders.insert(variable, leader);
        }
        self.leaders.insert(leader, leader);
        self.methods.insert(leader, merged);
    }

    /// Add to the group of `variable` the methods pushed as it settled.
    pub(super) fn extend(&mut self, variable: Ty, pushed: std::ops::Range<usize>) {
        let leader = match variable.view() {
            View::Var(variable) => self.leader(variable),
            _ => None,
        };
        if let Some(methods) = leader.and_then(|leader| self.methods.get_mut(&leader)) {
            methods.extend(pushed);
        }
    }
}

impl Checker<'_> {
    /// The pending methods since `marks` with the unknown type `variable`, or
    /// one that others connect to it.
    pub(super) fn related_methods(
        &self,
        related: &mut Related,
        marks: Marks,
        variable: Ty,
    ) -> Vec<usize> {
        let View::Var(variable) = variable.view() else {
            return Vec::new();
        };
        if related.leader(variable).is_none() {
            *related = self.group_methods();
        }
        let leader = related.leader(variable);
        let methods = leader.and_then(|leader| related.methods.get(&leader));
        let since = |method: &usize| *method >= marks.methods;
        let mut methods: Vec<_> = methods
            .into_iter()
            .flatten()
            .copied()
            .filter(since)
            .collect();
        methods.sort_unstable();
        methods
    }

    /// Methods that earlier definitions left waiting can still connect two of
    /// the later ones.
    fn group_methods(&self) -> Related {
        let mut related = Related::default();
        let work = &self.work;
        let later = work.component_methods..work.pending_methods.len();
        for index in work.held_methods.iter().copied().chain(later) {
            let pending = &work.pending_methods[index];
            let types = [pending.receiver, pending.result].into_iter();
            let variables: Vec<u32> = types
                .chain(pending.arguments.iter().copied())
                .flat_map(|ty| free_variables(self.env.infer.resolve(ty)))
                .collect();
            related.add(index, &variables);
        }
        related
    }
}

#[cfg(test)]
mod tests {
    use super::Related;

    fn group(related: &Related, variable: u32) -> Vec<usize> {
        let leader = related.leader(variable).unwrap();
        let mut methods = related.methods[&leader].clone();
        methods.sort_unstable();
        methods
    }

    #[test]
    fn only_methods_that_share_an_unknown_type_are_related() {
        let mut related = Related::default();
        related.add(0, &[10, 11]);
        related.add(1, &[20]);
        related.add(2, &[11, 12]);
        related.add(3, &[]);
        assert_eq!(group(&related, 10), [0, 2]);
        assert_eq!(group(&related, 20), [1]);
        // A method with the types of two groups joins them.
        related.add(4, &[20, 12]);
        for variable in [10, 11, 12, 20] {
            assert_eq!(group(&related, variable), [0, 1, 2, 4]);
        }
        assert_eq!(related.leader(30), None);
    }
}
