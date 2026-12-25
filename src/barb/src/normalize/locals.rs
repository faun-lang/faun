//! Maps the locals of the body being read to atoms of the body being written.

use crate::{Atom, Local};

/// The atom for each local, by level. Nested bodies extend the map in turn, and
/// each restores it at the end.
#[derive(Clone)]
pub(super) struct Locals {
    /// Locals below this level map to themselves and aren't in `atoms`.
    itself: usize,
    atoms: Vec<Atom>,
    /// The entries that [`Self::replace`] changed, oldest first.
    replaced: Vec<(usize, Atom)>,
}

/// The state of a [`Locals`] to go back to.
#[derive(Clone, Copy)]
pub(super) struct Mark {
    len: usize,
    replaced: usize,
}

impl Locals {
    /// Creates a map of `count` locals that each map to themselves.
    pub(super) const fn themselves(count: usize) -> Self {
        Self {
            itself: count,
            atoms: Vec::new(),
            replaced: Vec::new(),
        }
    }

    pub(super) const fn of(atoms: Vec<Atom>) -> Self {
        Self {
            itself: 0,
            atoms,
            replaced: Vec::new(),
        }
    }

    pub(super) const fn len(&self) -> usize {
        self.itself + self.atoms.len()
    }

    pub(super) fn read(&self, atom: Atom) -> Atom {
        let level = atom.0.index();
        level
            .checked_sub(self.itself)
            .map_or(atom, |at| self.atoms[at])
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = Atom> {
        (0..self.len()).map(|level| self.read(Atom(Local::at(level))))
    }

    pub(super) fn push(&mut self, atom: Atom) {
        self.atoms.push(atom);
    }

    pub(super) fn extend(&mut self, atoms: impl IntoIterator<Item = Atom>) {
        self.atoms.extend(atoms);
    }

    /// Changes every entry that is `before` to `after`.
    pub(super) fn replace(&mut self, before: Atom, after: Atom) {
        if before.0.index() < self.itself {
            self.atoms = self.iter().collect();
            self.itself = 0;
        }
        for (at, atom) in self.atoms.iter_mut().enumerate() {
            if *atom == before {
                *atom = after;
                self.replaced.push((self.itself + at, before));
            }
        }
    }

    pub(super) const fn mark(&self) -> Mark {
        Mark {
            len: self.len(),
            replaced: self.replaced.len(),
        }
    }

    /// Goes back to the state at `mark`. Does nothing if the map is already at
    /// an earlier state.
    pub(super) fn restore(&mut self, mark: Mark) {
        for (level, before) in self
            .replaced
            .drain(mark.replaced.min(self.replaced.len())..)
            .rev()
        {
            self.atoms[level - self.itself] = before;
        }
        self.atoms.truncate(mark.len - self.itself);
    }
}

#[cfg(test)]
mod tests {
    use super::Locals;
    use crate::{Atom, Local};

    fn atom(level: usize) -> Atom {
        Atom(Local::at(level))
    }

    fn levels(locals: &Locals) -> Vec<usize> {
        locals.iter().map(|atom| atom.0.index()).collect()
    }

    #[test]
    fn restoring_undoes_what_was_replaced_since() {
        let mut locals = Locals::themselves(3);
        locals.push(atom(1));
        let outer = locals.mark();
        locals.replace(atom(1), atom(7));
        assert_eq!(levels(&locals), [0, 7, 2, 7]);
        let inner = locals.mark();
        locals.push(atom(7));
        locals.replace(atom(7), atom(9));
        assert_eq!(levels(&locals), [0, 9, 2, 9, 9]);
        locals.restore(inner);
        assert_eq!(levels(&locals), [0, 7, 2, 7]);
        locals.restore(outer);
        assert_eq!(levels(&locals), [0, 1, 2, 1]);
        locals.restore(inner);
        assert_eq!(levels(&locals), [0, 1, 2, 1]);
    }
}
