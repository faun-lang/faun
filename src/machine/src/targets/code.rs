//! A backend's instructions, with their labels and source lines.

use barb::index::index;

use crate::ir::Line;

index!(pub Label);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Code<I> {
    insts: Vec<I>,
    lines: Vec<Line>,
    /// The source line that the next pushed instructions get.
    writing: Line,
    labels: Vec<Option<usize>>,
    /// The highest position that a label is bound to. It lets rewrites skip the
    /// labels if none is far enough along.
    last_bound: Option<usize>,
}

impl<I> Default for Code<I> {
    fn default() -> Self {
        Self {
            insts: Vec::new(),
            lines: Vec::new(),
            writing: Line::default(),
            labels: Vec::new(),
            last_bound: None,
        }
    }
}

impl<I> Code<I> {
    pub fn label(&mut self) -> Label {
        let label = Label::at(self.labels.len());
        self.labels.push(None);
        label
    }

    /// Creates a label at a position in code that is already written.
    ///
    /// # Panics
    /// If the position is beyond the end.
    pub fn label_at(&mut self, at: usize) -> Label {
        assert!(at <= self.insts.len());
        let label = self.label();
        self.labels[label.index()] = Some(at);
        self.last_bound = self.last_bound.max(Some(at));
        label
    }

    /// Binds a label at the current end of the instructions.
    ///
    /// # Panics
    /// If the label is already bound or belongs to another sequence.
    pub fn bind(&mut self, label: Label) {
        let position = &mut self.labels[label.index()];
        assert!(position.is_none(), "a label is bound once");
        *position = Some(self.insts.len());
        self.last_bound = *position;
    }

    pub fn push(&mut self, inst: I) {
        self.insts.push(inst);
        self.lines.push(self.writing);
    }

    /// Sets the source line of the instructions pushed from now on.
    pub const fn write_at(&mut self, line: Line) {
        self.writing = line;
    }

    /// Returns the source line of each instruction. An instruction that
    /// replaces another gets that one's line.
    #[must_use]
    pub fn lines(&self) -> &[Line] {
        &self.lines
    }

    #[must_use]
    pub fn insts(&self) -> &[I] {
        &self.insts
    }

    /// Returns the instructions for rewriting in place. Their number can't
    /// change.
    #[must_use]
    pub fn insts_mut(&mut self) -> &mut [I] {
        &mut self.insts
    }

    /// Returns the position that a label is bound to, if it is bound.
    ///
    /// # Panics
    /// If the label belongs to another sequence.
    #[must_use]
    pub fn position(&self, label: Label) -> Option<usize> {
        self.labels[label.index()]
    }

    /// Returns whether a label is bound at `at` or later. A rewrite that
    /// replaces the end of the code must keep such labels valid.
    #[must_use]
    pub fn labelled_from(&self, at: usize) -> bool {
        self.last_bound.is_some_and(|last| last >= at)
    }

    pub fn labels(&self) -> impl ExactSizeIterator<Item = (Label, Option<usize>)> + '_ {
        self.labels
            .iter()
            .enumerate()
            .map(|(at, &position)| (Label::at(at), position))
    }

    /// Removes an instruction and moves the labels after it.
    ///
    /// # Panics
    /// If there is no instruction at `at`.
    pub fn remove(&mut self, at: usize) -> I {
        let inst = self.insts.remove(at);
        self.lines.remove(at);
        // No label is bound after `last_bound`, so usually none has to move.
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

    /// Replaces one instruction. A label bound to it stays before the first of
    /// the new instructions.
    ///
    /// # Panics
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
        let line = self.lines[at];
        self.lines.splice(at..=at, std::iter::repeat_n(line, added));
        self.insts.splice(at..=at, with);
    }

    /// Replaces several instructions in one pass, so that each label moves only
    /// once.
    ///
    /// # Panics
    /// If two runs replace one instruction or a replacement position has none.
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
        self.move_labels(&moved);
        let old = std::mem::take(&mut self.insts);
        let mut runs = runs.into_iter().peekable();
        let mut insts = Vec::with_capacity(old.len() + grown);
        let mut lines = Vec::with_capacity(old.len() + grown);
        for (at, inst) in old.into_iter().enumerate() {
            match runs.next_if(|&(replaced, _)| replaced == at) {
                Some((_, run)) => insts.extend(run),
                None => insts.push(inst),
            }
            lines.resize(insts.len(), self.lines[at]);
        }
        self.insts = insts;
        self.lines = lines;
    }

    /// Returns the new position of each old one, and how many more instructions
    /// there are. The runs must be sorted by position.
    fn moved_by(count: usize, runs: &[(usize, Vec<I>)]) -> (Vec<usize>, usize) {
        let mut moved = Vec::with_capacity(count + 1);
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

    /// Replaces instructions with ranges of the original code. A label at a
    /// replaced instruction moves to the start of its replacement. Unchanged
    /// instructions are copied in bulk.
    ///
    /// # Panics
    /// If positions are not strictly increasing or a position or range is invalid.
    pub fn copy_runs(&mut self, runs: &[(usize, std::ops::Range<usize>)])
    where
        I: Copy,
    {
        if runs.is_empty() {
            return;
        }
        let size =
            self.insts.len() - runs.len() + runs.iter().map(|(_, run)| run.len()).sum::<usize>();
        let mut result = Vec::with_capacity(size);
        let mut lines = Vec::with_capacity(size);
        let mut moved = Vec::with_capacity(self.insts.len() + 1);
        let mut start = 0;
        for &(at, ref run) in runs {
            let unchanged = &self.insts[start..at];
            moved.extend(result.len()..=result.len() + unchanged.len());
            result.extend_from_slice(unchanged);
            lines.extend_from_slice(&self.lines[start..at]);
            result.extend_from_slice(&self.insts[run.clone()]);
            lines.extend_from_slice(&self.lines[run.clone()]);
            start = at + 1;
        }
        moved.extend(result.len()..=size);
        result.extend_from_slice(&self.insts[start..]);
        lines.extend_from_slice(&self.lines[start..]);
        self.move_labels(&moved);
        self.insts = result;
        self.lines = lines;
    }

    /// Puts ranges of the code in a new order. A label moves with the
    /// instruction it is bound to. A label after the last instruction stays at
    /// the end.
    ///
    /// # Panics
    /// If the runs do not cover every instruction exactly once.
    pub fn reorder(&mut self, runs: &[std::ops::Range<usize>])
    where
        I: Copy,
    {
        let count = self.insts.len();
        let mut result = Vec::with_capacity(count);
        let mut lines = Vec::with_capacity(count);
        let mut moved = vec![usize::MAX; count + 1];
        for at in runs.iter().cloned().flatten() {
            assert_eq!(moved[at], usize::MAX, "each instruction in one run");
            moved[at] = result.len();
            result.push(self.insts[at]);
            lines.push(self.lines[at]);
        }
        moved[count] = count;
        assert_eq!(result.len(), count, "runs that cover the code");
        self.move_labels(&moved);
        self.insts = result;
        self.lines = lines;
    }

    fn move_labels(&mut self, moved: &[usize]) {
        for position in self
            .labels
            .iter_mut()
            .chain([&mut self.last_bound])
            .flatten()
        {
            *position = moved[*position];
        }
    }

    /// Removes the instructions that `kept` marks false. A label at one of them
    /// moves to the next instruction that is kept.
    ///
    /// # Panics
    /// If `kept` does not have one entry per instruction.
    pub fn keep(&mut self, kept: &[bool]) {
        self.keep_indexed(kept, &mut Vec::new());
    }

    /// Does the same as [`Self::keep`], and also updates a list of instruction
    /// positions. A position whose instruction is removed is dropped from the
    /// list.
    ///
    /// # Panics
    /// If a position is invalid or the mask has the wrong length.
    pub fn keep_indexed(&mut self, kept: &[bool], positions: &mut Vec<usize>) {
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
        self.move_labels(&moved);
        positions.retain_mut(|at| {
            let keep = kept[*at];
            *at = moved[*at];
            keep
        });
        let mut remaining = kept.iter();
        self.insts
            .retain(|_| *remaining.next().expect("a keep for every instruction"));
        let mut remaining = kept.iter();
        self.lines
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
    /// Creates a layout from widths and offsets that are already known.
    ///
    /// # Panics
    /// If there is not one offset more than there are widths.
    #[must_use]
    pub fn new(widths: Vec<BranchWidth>, offsets: Vec<usize>) -> Self {
        assert_eq!(offsets.len(), widths.len() + 1, "an offset past the end");
        Self { widths, offsets }
    }

    /// Returns the branch width of an instruction.
    ///
    /// # Panics
    /// If the instruction is outside this layout.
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

/// Chooses a width for each branch and returns the layout. Every branch starts
/// short and becomes long if it can't reach its target. It never becomes short
/// again, so this always ends.
pub fn settle(
    count: usize,
    len: impl Fn(usize, BranchWidth) -> usize,
    misses: impl Fn(&[usize], usize) -> bool,
) -> Layout {
    settle_aligned(count, |_, offset| offset, len, misses)
}

/// Does the same as [`settle`] for code with padding. `align` takes an
/// instruction and an offset, and returns the offset after padding. A label
/// refers to the instruction, after the padding.
pub fn settle_aligned(
    count: usize,
    align: impl Fn(usize, usize) -> usize,
    len: impl Fn(usize, BranchWidth) -> usize,
    misses: impl Fn(&[usize], usize) -> bool,
) -> Layout {
    let mut widths = vec![BranchWidth::Short; count];
    loop {
        let mut offsets = Vec::with_capacity(count + 1);
        let mut offset = 0;
        for (id, &width) in widths.iter().enumerate() {
            offset = align(id, offset);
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
    use super::{Code, Line};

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

    /// Returns the instructions `a` to `e` on the lines 1 to 5.
    fn lined() -> Code<char> {
        let (program, _) = crate::ir::Program::new("main");
        let mut code = Code::default();
        for (line, inst) in (1..).zip('a'..='e') {
            let place = program.places().on_line("main.fn", line);
            code.write_at(program.places().line(place));
            code.push(inst);
        }
        code
    }

    fn lines(code: &Code<char>) -> Vec<u32> {
        let line = |line: &Line| line.map_or(0, |at| at.line);
        code.lines().iter().map(line).collect()
    }

    #[test]
    fn an_instruction_keeps_its_line_and_a_replacement_is_at_the_line_replaced() {
        let mut code = lined();
        code.write_at(Line::default());
        code.push('f');
        assert_eq!(lines(&code), [1, 2, 3, 4, 5, 0]);

        code.remove(1);
        assert_eq!(
            (code.insts(), lines(&code)),
            (&['a', 'c', 'd', 'e', 'f'][..], vec![1, 3, 4, 5, 0])
        );
        code.replace(1, vec!['x', 'y']);
        assert_eq!(lines(&code), [1, 3, 3, 4, 5, 0]);
        code.replace_all(vec![(0, vec![]), (3, vec!['p', 'q'])]);
        assert_eq!(
            (code.insts(), lines(&code)),
            (&['x', 'y', 'p', 'q', 'e', 'f'][..], vec![3, 3, 4, 4, 5, 0])
        );
        code.keep(&[true, false, true, false, true, true]);
        assert_eq!(
            (code.insts(), lines(&code)),
            (&['x', 'p', 'e', 'f'][..], vec![3, 4, 5, 0])
        );
    }

    #[test]
    fn moved_and_copied_instructions_are_at_their_own_lines() {
        let mut code = lined();
        code.reorder(&[3..5, 0..3]);
        assert_eq!(
            (code.insts(), lines(&code)),
            (&['d', 'e', 'a', 'b', 'c'][..], vec![4, 5, 1, 2, 3])
        );
        code.copy_runs(&[(2, 0..2)]);
        assert_eq!(
            (code.insts(), lines(&code)),
            (&['d', 'e', 'd', 'e', 'b', 'c'][..], vec![4, 5, 4, 5, 2, 3])
        );
    }

    #[test]
    fn positions_follow_surviving_instructions_while_labels_follow_gaps() {
        let mut code = Code::default();
        let label = code.label();
        code.push('a');
        code.bind(label);
        code.push('b');
        code.push('c');
        code.push('d');
        let mut sites = vec![0, 1, 3];
        code.keep_indexed(&[true, false, false, true], &mut sites);
        assert_eq!(code.insts(), ['a', 'd']);
        assert_eq!(code.position(label), Some(1));
        assert_eq!(sites, [0, 1]);
        code.keep_indexed(&[false, true], &mut sites);
        assert_eq!(sites, [0]);
        assert_eq!(code.position(label), Some(0));
    }

    #[test]
    fn overlapping_copies_read_the_original_and_move_every_label_once() {
        let mut code = Code::default();
        for inst in ['a', 'b', 'c', 'd', 'e'] {
            let label = code.label();
            code.bind(label);
            code.push(inst);
        }
        let end = code.label();
        code.bind(end);
        let mut expected = code.clone();
        let runs = [(0, 1..4), (1, 0..2), (3, 2..2), (4, 1..3)];
        for (at, run) in runs.iter().rev() {
            expected.replace(*at, code.insts()[run.clone()].to_vec());
        }
        code.copy_runs(&runs);
        assert_eq!(code, expected);
    }

    #[test]
    fn reordered_runs_carry_their_labels() {
        let mut code = Code::default();
        let labels: Vec<_> = (0..4).map(|_| code.label()).collect();
        for (at, inst) in ['a', 'b', 'c'].into_iter().enumerate() {
            code.bind(labels[at]);
            code.push(inst);
        }
        code.bind(labels[3]);
        code.reorder(&[2..3, 0..2]);
        assert_eq!(code.insts(), ['c', 'a', 'b']);
        let positions: Vec<_> = labels.iter().map(|&label| code.position(label)).collect();
        assert_eq!(positions, [Some(1), Some(2), Some(0), Some(3)]);
    }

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
