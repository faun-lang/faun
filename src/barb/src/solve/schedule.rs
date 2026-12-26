//! Each call group occupies one run of positions. A sweep visits queued
//! definitions in that order. A recursive group can sweep its own run
//! again without advancing the rest of the program.

use std::ops::Range;

use crate::FnId;

pub(super) struct Schedule {
    pub(super) order: Vec<usize>,
    pub(super) repeat: Vec<Option<Range<usize>>>,
    positions: Vec<usize>,
}

impl Schedule {
    pub(super) fn new(groups: &[Vec<FnId>], recursive: &[bool]) -> Self {
        let mut order = Vec::with_capacity(recursive.len());
        let mut positions = vec![0; recursive.len()];
        let mut repeat = Vec::with_capacity(groups.len());
        for group in groups {
            let start = order.len();
            for id in group {
                positions[id.index()] = order.len();
                order.push(id.index());
            }
            repeat.push(recursive[group[0].index()].then_some(start..order.len()));
        }
        Self {
            order,
            repeat,
            positions,
        }
    }

    pub(super) fn start(&self) -> Waiting<'_> {
        Waiting {
            positions: &self.positions,
            words: vec![u64::MAX; self.order.len().div_ceil(64)],
        }
    }
}

pub(super) struct Waiting<'a> {
    positions: &'a [usize],
    words: Vec<u64>,
}

impl Waiting<'_> {
    pub(super) fn queue(&mut self, at: usize) {
        let slot = self.positions[at];
        self.words[slot / 64] |= 1 << (slot % 64);
    }

    pub(super) fn contains(&self, at: usize) -> bool {
        let slot = self.positions[at];
        self.words[slot / 64] & (1 << (slot % 64)) != 0
    }

    /// Remove and return the first queued position in this run.
    pub(super) fn take(&mut self, range: Range<usize>) -> Option<usize> {
        let mut mask = u64::MAX << (range.start % 64);
        for index in range.start / 64..range.end.div_ceil(64) {
            let word = self.words[index] & mask;
            if word != 0 {
                let bit = usize::try_from(word.trailing_zeros()).expect("a bit in a word");
                let slot = index * 64 + bit;
                if slot >= range.end {
                    return None;
                }
                self.words[index] &= !(1 << bit);
                return Some(slot);
            }
            mask = u64::MAX;
        }
        None
    }
}

#[test]
fn a_group_can_repeat_across_a_word_boundary() {
    let groups = vec![
        (0..62).map(FnId::at).collect(),
        vec![FnId::at(64), FnId::at(65), FnId::at(66)],
        vec![FnId::at(62), FnId::at(63)],
    ];
    let schedule = Schedule::new(&groups, &[true; 67]);
    let mut waiting = schedule.start();
    let group = 62..65;
    for slot in group.clone() {
        assert_eq!(waiting.take(group.clone()), Some(slot));
    }
    waiting.queue(64);
    waiting.queue(64);
    assert_eq!(waiting.take(63..65), None);
    assert_eq!(waiting.take(group.clone()), Some(62));
    assert_eq!(waiting.take(group), None);
    assert_eq!(waiting.take(65..67), Some(65));
    assert_eq!(waiting.take(66..67), Some(66));
    assert_eq!(waiting.take(65..67), None);
    assert!(waiting.contains(61));
}
