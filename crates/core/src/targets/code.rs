//! A target's selected instructions, and the labels that tie them together.
//!
//! Every target that writes a flat sequence of instructions needs the same
//! things beside it: labels made before the code they name, bound to a
//! position once, and still naming the right instruction after others are
//! dropped. [`Code`] owns both, so no pass can move one without the other.
//! What an instruction is stays with its target: this only stores them.

use barb::index::index;

index!(pub Label);

/// Instructions in order, and the position each label is bound to.
///
/// A label stands before whatever comes next, so its position is the index
/// of the instruction after it, or the length where nothing does. Dropping
/// an instruction moves every label that stood before it to what that
/// instruction stood before.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Code<I> {
    insts: Vec<I>,
    labels: Vec<Option<usize>>,
    /// Where the label bound last stands. Labels are bound at the end, and
    /// dropping instructions never reorders them, so this is the furthest.
    last_bound: Option<usize>,
}

impl<I> Default for Code<I> {
    fn default() -> Self {
        Self {
            insts: Vec::new(),
            labels: Vec::new(),
            last_bound: None,
        }
    }
}

impl<I> Code<I> {
    /// A label, not yet bound anywhere.
    pub fn label(&mut self) -> Label {
        let label = Label::at(self.labels.len());
        self.labels.push(None);
        label
    }

    /// Bind a label before whatever is pushed next.
    ///
    /// # Panics
    ///
    /// If the label is already bound, or was made by other code.
    pub fn bind(&mut self, label: Label) {
        let position = &mut self.labels[label.index()];
        assert!(position.is_none(), "a label is bound once");
        *position = Some(self.insts.len());
        self.last_bound = *position;
    }

    pub fn push(&mut self, inst: I) {
        self.insts.push(inst);
    }

    #[must_use]
    pub fn insts(&self) -> &[I] {
        &self.insts
    }

    /// The instructions, to rewrite in place. Their count cannot change
    /// here, so no label moves.
    #[must_use]
    pub fn insts_mut(&mut self) -> &mut [I] {
        &mut self.insts
    }

    /// Where a label is bound, if it is.
    ///
    /// # Panics
    ///
    /// If the label was made by other code.
    #[must_use]
    pub fn position(&self, label: Label) -> Option<usize> {
        self.labels[label.index()]
    }

    /// Whether any label stands at `at` or after it.
    ///
    /// A rewrite of the instructions from `at` on must ask first: a jump to
    /// a label among them would skip part of what it replaced.
    #[must_use]
    pub fn labelled_from(&self, at: usize) -> bool {
        self.last_bound.is_some_and(|last| last >= at)
    }

    /// Every label made so far, with where it is bound.
    #[must_use]
    pub fn labels(&self) -> impl ExactSizeIterator<Item = (Label, Option<usize>)> + '_ {
        self.labels
            .iter()
            .enumerate()
            .map(|(at, &position)| (Label::at(at), position))
    }

    /// Drop the instruction at `at`, moving labels after it back by one.
    ///
    /// # Panics
    ///
    /// If there is no instruction at `at`.
    pub fn remove(&mut self, at: usize) -> I {
        let inst = self.insts.remove(at);
        // No label stands after the last one bound: a peephole taking back
        // what it just wrote, past every label, moves none and need not
        // look at each.
        if self.last_bound.is_none_or(|last| last <= at) {
            return inst;
        }
        for position in self
            .labels
            .iter_mut()
            .chain([&mut self.last_bound])
            .flatten()
        {
            if *position > at {
                *position -= 1;
            }
        }
        inst
    }

    /// Put `with` where the instruction at `at` was, so a label before it
    /// stands before the first of them, and every label after it moves on
    /// by as many as were added.
    ///
    /// # Panics
    ///
    /// If there is no instruction at `at`.
    pub fn replace(&mut self, at: usize, with: Vec<I>) {
        assert!(at < self.insts.len(), "an instruction to replace");
        let added = with.len();
        for position in self
            .labels
            .iter_mut()
            .chain([&mut self.last_bound])
            .flatten()
        {
            if *position > at {
                *position = *position + added - 1;
            }
        }
        self.insts.splice(at..=at, with);
    }

    /// Put each run of `runs` where the instruction at its position was, as
    /// [`Self::replace`] would one at a time, in one pass: what is rewritten
    /// is the code once and each label once, however many runs there are,
    /// where replacing each moved every instruction and label after it.
    ///
    /// # Panics
    ///
    /// If two runs replace one instruction, or a position has none.
    pub fn replace_all(&mut self, mut runs: Vec<(usize, Vec<I>)>) {
        if runs.is_empty() {
            return;
        }
        runs.sort_by_key(|&(at, _)| at);
        assert!(
            runs.windows(2).all(|pair| pair[0].0 < pair[1].0),
            "one run for each instruction replaced"
        );
        assert!(
            runs.last().is_some_and(|&(at, _)| at < self.insts.len()),
            "an instruction to replace"
        );
        let (moved, grown) = Self::moved_by(self.insts.len(), &runs);
        for position in self
            .labels
            .iter_mut()
            .chain([&mut self.last_bound])
            .flatten()
        {
            *position = moved[*position];
        }
        let old = std::mem::take(&mut self.insts);
        let mut runs = runs.into_iter().peekable();
        let mut insts = Vec::with_capacity(old.len() + grown);
        for (at, inst) in old.into_iter().enumerate() {
            match runs.next_if(|&(replaced, _)| replaced == at) {
                Some((_, run)) => insts.extend(run),
                None => insts.push(inst),
            }
        }
        self.insts = insts;
    }

    /// Where each of `count` positions stands once `runs`, in order, take
    /// the places of theirs, a label before a replaced instruction before
    /// the first of its run; and how many instructions are added in all.
    fn moved_by(count: usize, runs: &[(usize, Vec<I>)]) -> (Vec<usize>, usize) {
        let mut moved = Vec::with_capacity(count + 1);
        // Instructions put in, and those they took the places of, so far:
        // never more taken than stood before.
        let (mut added, mut removed) = (0, 0);
        let mut next = runs.iter().peekable();
        for at in 0..=count {
            moved.push(at + added - removed);
            if let Some(&&(replaced, ref run)) = next.peek()
                && replaced == at
            {
                added += run.len();
                removed += 1;
                next.next();
            }
        }
        (moved, added.saturating_sub(removed))
    }

    /// Keep the instructions `kept` says to, in order, and move every label
    /// that stood before a dropped one.
    ///
    /// # Panics
    ///
    /// If `kept` does not say for every instruction.
    pub fn keep(&mut self, kept: &[bool]) {
        assert_eq!(kept.len(), self.insts.len(), "a keep for every instruction");
        if kept.iter().all(|&retain| retain) {
            return;
        }
        let mut moved = Vec::with_capacity(kept.len() + 1);
        let mut at = 0;
        for &retain in kept {
            moved.push(at);
            at += usize::from(retain);
        }
        moved.push(at);
        for position in self
            .labels
            .iter_mut()
            .chain([&mut self.last_bound])
            .flatten()
        {
            *position = moved[*position];
        }
        let mut remaining = kept.iter();
        self.insts
            .retain(|_| *remaining.next().expect("a keep for every instruction"));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BranchWidth {
    Short,
    Long,
}

impl BranchWidth {
    #[must_use]
    pub const fn is_long(self) -> bool {
        matches!(self, Self::Long)
    }
}

#[derive(Debug)]
pub struct Layout {
    widths: Vec<BranchWidth>,
    offsets: Vec<usize>,
}

impl Layout {
    /// # Panics
    /// Panics if the instruction is outside this layout.
    #[must_use]
    pub fn width(&self, instruction: usize) -> BranchWidth {
        self.widths[instruction]
    }

    #[must_use]
    pub fn offsets(&self) -> &[usize] {
        &self.offsets
    }

    #[must_use]
    pub fn into_offsets(self) -> Vec<usize> {
        self.offsets
    }
}

/// Every branch starts short and can widen only once, so layout converges.
pub fn settle(
    count: usize,
    len: impl Fn(usize, BranchWidth) -> usize,
    misses: impl Fn(&[usize], usize) -> bool,
) -> Layout {
    let mut widths = vec![BranchWidth::Short; count];
    loop {
        let mut offsets = Vec::with_capacity(count + 1);
        let mut offset = 0;
        for (id, &width) in widths.iter().enumerate() {
            offsets.push(offset);
            offset += len(id, width);
        }
        offsets.push(offset);
        let mut changed = false;
        for (id, width) in widths.iter_mut().enumerate() {
            if *width == BranchWidth::Short && misses(&offsets, id) {
                *width = BranchWidth::Long;
                changed = true;
            }
        }
        if !changed {
            return Layout { widths, offsets };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Code;

    #[test]
    fn moves_labels_to_next_retained_instruction() {
        let mut code = Code::default();
        let first = code.label();
        let middle = code.label();
        let end = code.label();
        code.bind(first);
        code.push('a');
        code.bind(middle);
        code.push('b');
        code.push('c');
        code.bind(end);

        assert!(code.labelled_from(3) && !code.labelled_from(4));

        code.keep(&[true, false, true]);
        assert_eq!(code.insts(), ['a', 'c']);
        assert_eq!(code.position(first), Some(0));
        assert_eq!(code.position(middle), Some(1));
        assert_eq!(code.position(end), Some(2));

        assert_eq!(code.remove(0), 'a');
        assert_eq!(code.insts(), ['c']);
        assert_eq!(code.position(first), Some(0));
        assert_eq!(code.position(middle), Some(0));
        assert_eq!(code.position(end), Some(1));
        assert!(code.labelled_from(1) && !code.labelled_from(2));
    }

    /// Runs put in place all at once land where putting them in one at a
    /// time from the last puts them, and so do the labels around them: a
    /// run shrinking the code, first, one growing it, and one as long as
    /// what it replaces.
    #[test]
    fn groups_instruction_replacements_without_changing_output() {
        let build = || {
            let mut code = Code::default();
            let labels: Vec<_> = (0..6).map(|_| code.label()).collect();
            for (at, inst) in ['a', 'b', 'c', 'd', 'e'].into_iter().enumerate() {
                code.bind(labels[at]);
                code.push(inst);
            }
            code.bind(labels[5]);
            (code, labels)
        };
        let runs = vec![(0, vec![]), (1, vec!['x', 'y', 'z']), (2, vec!['m'])];
        let (mut together, labels) = build();
        together.replace_all(runs.clone());
        let (mut one_by_one, _) = build();
        for (at, run) in runs.into_iter().rev() {
            one_by_one.replace(at, run);
        }
        assert_eq!(together.insts(), one_by_one.insts());
        assert_eq!(together.insts(), ['x', 'y', 'z', 'm', 'd', 'e']);
        for &label in &labels {
            assert_eq!(together.position(label), one_by_one.position(label));
        }
    }

    #[test]
    #[should_panic(expected = "a label is bound once")]
    fn rejects_duplicate_label_binding() {
        let mut code = Code::<u8>::default();
        let label = code.label();
        code.bind(label);
        code.bind(label);
    }
}
