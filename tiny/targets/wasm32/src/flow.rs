//! Turn jumps into blocks and loops. The parts of a function are numbered in the order
//! of their code. A jump back goes to the start of a loop, which is the only way into it.
//!
//! A `block` ends where a jump ahead goes. All blocks that end in a loop start at its top,
//! with the longest one outside, so none can overlap.
use crate::encode::{BLOCK, EMPTY, END, LOOP};
use faun_tiny::ssa::{narrow, wide};

#[derive(Default)]
pub(crate) struct Flow {
    /// Where the loop that starts at each part ends, or 0.
    ends: Vec<u32>,
    /// The last part that a jump ahead goes to, directly in the function or in the loop
    /// at the part before, and for each such part the one before it.
    first: Vec<u32>,
    next: Vec<u32>,
    /// The depth of the block that ends at each part, and of the loop that starts there.
    blocks: Vec<u32>,
    loops: Vec<u32>,
    /// Where the open blocks and loops end.
    open: Vec<u32>,
}

/// Marks a part that a jump ahead goes to.
const WANTED: u32 = u32::MAX;

impl Flow {
    pub(crate) fn begin(&mut self, parts: usize) {
        let all = [&mut self.ends, &mut self.first, &mut self.next];
        for list in all.into_iter().chain([&mut self.blocks, &mut self.loops]) {
            list.clear();
            list.resize(parts + 1, 0);
        }
        self.open.clear();
    }

    /// Note a jump before any code is written.
    pub(crate) fn jump(&mut self, from: usize, to: usize) {
        if to <= from {
            self.ends[to] = self.ends[to].max(narrow(from + 1));
        } else {
            self.next[to] = WANTED;
        }
    }

    /// Find the blocks, once all jumps are known.
    pub(crate) fn arrange(&mut self) {
        let parts = self.ends.len() - 1;
        let open = &mut self.open;
        // A loop also has the whole of each loop that starts in it.
        for i in (0..parts).rev() {
            if self.ends[i] == 0 {
                continue;
            }
            while let Some(inner) = open.pop_if(|inner| *inner < self.ends[i]) {
                self.ends[i] = self.ends[i].max(self.ends[wide(inner)]);
            }
            open.push(narrow(i));
        }
        open.clear();
        for i in 0..parts {
            while open
                .pop_if(|top| wide(self.ends[wide(*top)]) <= i)
                .is_some()
            {}
            if self.next[i] == WANTED {
                let first = &mut self.first[open.last().map_or(0, |&top| wide(top) + 1)];
                self.next[i] = std::mem::replace(first, narrow(i));
            }
            if self.ends[i] != 0 {
                open.push(narrow(i));
            }
        }
        open.clear();
    }

    /// Open a loop around the whole function.
    pub(crate) fn repeat(&mut self, out: &mut Vec<u8>) {
        out.extend([LOOP, EMPTY]);
        self.open.push(u32::MAX);
    }

    /// Close and open what ends and starts at a part.
    pub(crate) fn arrive(&mut self, part: usize, out: &mut Vec<u8>) {
        while self.open.pop_if(|end| wide(*end) == part).is_some() {
            out.push(END);
        }
        if part == 0 {
            self.open_blocks(0, out);
        }
        let end = self.ends[part];
        if end != 0 {
            self.loops[part] = narrow(self.open.len());
            self.open.push(end);
            out.extend([LOOP, EMPTY]);
            self.open_blocks(part + 1, out);
        }
    }

    fn open_blocks(&mut self, region: usize, out: &mut Vec<u8>) {
        let mut to = self.first[region];
        while to != 0 {
            self.blocks[wide(to)] = narrow(self.open.len());
            self.open.push(to);
            out.extend([BLOCK, EMPTY]);
            to = self.next[wide(to)];
        }
    }

    /// How many blocks and loops a jump leaves before the one that it names.
    pub(crate) fn depth(&self, from: usize, to: usize) -> u32 {
        let place = if to <= from {
            &self.loops
        } else {
            &self.blocks
        }[to];
        debug_assert_eq!(
            self.open[wide(place)],
            if to <= from {
                self.ends[to]
            } else {
                narrow(to)
            }
        );
        self.outermost() - place
    }

    /// The same for the loop around the function.
    pub(crate) const fn outermost(&self) -> u32 {
        narrow(self.open.len() - 1)
    }

    /// Close everything. Return whether anything was open.
    pub(crate) fn finish(&mut self, out: &mut Vec<u8>) -> bool {
        let count = self.open.len();
        out.resize(out.len() + count, END);
        self.open.clear();
        count != 0
    }
}
