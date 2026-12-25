//! Chooses the order of the code in the image, so that fewer branches cross a
//! page.
//!
//! A page is 256 bytes. A branch that is taken costs one cycle more if its
//! target is on another page. A loop's branch is taken on every iteration but
//! the last, so a loop that crosses a page boundary pays that cycle again and
//! again. How often each loop runs isn't known here, so all loops count the
//! same.
//!
//! The image is cut into runs. Execution never falls from one run into the
//! next, so runs can be reordered. The first run is the program's start, which
//! can move like any other. The others are functions and tables, and a long
//! function may be several runs. The later pieces of a function are called
//! joined, and they follow its first piece in order.
//!
//! Runs are placed one after another, in the order they were written unless a
//! branch would cross a page:
//!
//! - If a function's first piece or a table would cross a page at the current
//!   end of the image, it waits. It is placed when later runs have moved the
//!   end to an address where fewer of its branches cross.
//! - A joined piece can't wait. If it would cross a page, another whole
//!   function or table is placed before it to move it, if one has the right
//!   size.
//!
//! There is no padding between runs, so the image doesn't grow. Some branches
//! may still cross a page.

/// The distance that a branch covers: the offsets of its target and of the byte
/// after the branch, with the lower one first. Offsets are measured from the
/// start of the run.
pub(crate) type Span = (usize, usize);

/// The number of loops and of other branches in a run that cross a page. Costs
/// are compared in that order, so loops matter more.
type Cost = (usize, usize);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Run {
    pub(crate) size: usize,
    /// The backward branches.
    pub(crate) loops: Vec<Span>,
    pub(crate) forward: Vec<Span>,
}

impl Run {
    /// Returns the cost of the run if it starts at address `at`. A branch that
    /// covers 256 bytes or more crosses a page at any address, so it isn't
    /// counted.
    fn cost(&self, at: usize) -> Cost {
        let crossing = |spans: &[Span]| {
            spans
                .iter()
                .filter(|&&(low, high)| high - low < 0x100 && (at + low) >> 8 != (at + high) >> 8)
                .count()
        };
        (crossing(&self.loops), crossing(&self.forward))
    }

    /// Returns the lowest cost of the run at any address.
    fn least(&self) -> Cost {
        let mut least = self.cost(0);
        for at in 1..0x100 {
            if least == (0, 0) {
                break;
            }
            least = least.min(self.cost(at));
        }
        least
    }
}

/// Returns the offset of each run from `base`, the address where the image is
/// loaded. A run whose `joined` flag is set continues the function of the run
/// before it, and is placed after that run.
pub(crate) fn place(base: usize, runs: &[Run], joined: &[bool]) -> Vec<usize> {
    let mut layout = Placing {
        runs,
        joined,
        end: base,
        least: runs.iter().map(Run::least).collect(),
        placed: vec![None; runs.len()],
        waiting: Vec::new(),
    };
    for at in 0..runs.len() {
        layout.next(at);
    }
    // The end never reached a good address for these runs, so they are placed
    // last.
    while !layout.waiting.is_empty() {
        let (at, _) = layout.waiting.remove(0);
        layout.put(at);
        layout.follow(at);
    }
    layout
        .placed
        .into_iter()
        .map(|at| at.expect("every run placed") - base)
        .collect()
}

struct Placing<'a> {
    runs: &'a [Run],
    joined: &'a [bool],
    end: usize,
    /// The lowest cost of each run at any address.
    least: Vec<Cost>,
    placed: Vec<Option<usize>>,
    /// The runs that would have cost more than their lowest cost when their
    /// turn came, and the cost they would have had then.
    waiting: Vec<(usize, Cost)>,
}

impl Placing<'_> {
    /// Places a run at the end of the image.
    fn put(&mut self, at: usize) {
        debug_assert!(self.placed[at].is_none(), "each run placed once");
        self.placed[at] = Some(self.end);
        self.end += self.runs[at].size;
    }

    /// Returns whether the run has its lowest cost at `address`.
    fn fits(&self, at: usize, address: usize) -> bool {
        self.runs[at].cost(address) == self.least[at]
    }

    /// Returns whether the run is a whole function or table, rather than one of
    /// several pieces.
    fn single(&self, at: usize) -> bool {
        !self.joined[at] && self.joined.get(at + 1) != Some(&true)
    }

    fn next(&mut self, at: usize) {
        if self.placed[at].is_some() || self.joined[at] {
            return;
        }
        if !self.fits(at, self.end) {
            self.waiting.push((at, self.runs[at].cost(self.end)));
            return;
        }
        self.put(at);
        self.follow(at);
        self.wake();
    }

    /// Places the remaining pieces of the function whose first piece is `at`.
    ///
    /// If a piece doesn't have its lowest cost at the end, a whole run may be
    /// placed before it. That run must have its own lowest cost there and must
    /// end at an address where the piece has its lowest cost. The smallest such
    /// run is used.
    fn follow(&mut self, at: usize) {
        let mut piece = at + 1;
        while self.joined.get(piece) == Some(&true) {
            let end = self.end;
            if !self.fits(piece, end) {
                let fits = (0..self.runs.len())
                    .filter(|&other| {
                        self.placed[other].is_none()
                            && self.single(other)
                            && self.fits(other, end)
                            && self.fits(piece, end + self.runs[other].size)
                    })
                    .min_by_key(|&other| (self.runs[other].size, other));
                if let Some(other) = fits {
                    self.waiting.retain(|&(waiting, _)| waiting != other);
                    self.put(other);
                }
            }
            self.put(piece);
            piece += 1;
        }
    }

    /// Places a waiting run if it has its lowest cost at the end, and repeats
    /// until no run is ready.
    ///
    /// A run is also ready if only its loops are at their lowest, as long as
    /// fewer loops cross a page than when its turn came, and no more of its
    /// other branches do.
    fn wake(&mut self) {
        let end = self.end;
        let ready = self.waiting.iter().position(|&(at, arrival)| {
            let (cost, least) = (self.runs[at].cost(end), self.least[at]);
            cost == least || (cost.0 == least.0 && least.0 < arrival.0 && cost.1 <= arrival.1)
        });
        if let Some(ready) = ready {
            let (at, _) = self.waiting.remove(ready);
            self.put(at);
            self.follow(at);
            self.wake();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Run, place};

    fn run(size: usize, loops: &[(usize, usize)]) -> Run {
        Run {
            size,
            loops: loops.to_vec(),
            forward: Vec::new(),
        }
    }

    #[test]
    fn keeps_the_written_order_when_no_loop_crosses() {
        let runs = [
            run(0x10, &[(0, 0x08)]),
            run(0x20, &[(0x04, 0x10)]),
            run(0x08, &[]),
        ];
        assert_eq!(place(0, &runs, &[false, false, false]), [0, 0x10, 0x30]);
    }

    #[test]
    fn moves_a_loop_past_a_later_table() {
        let runs = [run(0xF0, &[]), run(0x40, &[(0, 0x20)]), run(0x10, &[])];
        assert_eq!(place(0, &runs, &[false, false, false]), [0, 0x100, 0xF0]);
    }

    #[test]
    fn waits_for_the_end_to_reach_a_place_no_loop_crosses() {
        // One table isn't enough to move the loop past 0x100, so it waits for
        // both.
        let runs = [
            run(0xF0, &[]),
            run(0x40, &[(0, 0x20)]),
            run(0x08, &[]),
            run(0x08, &[]),
        ];
        assert_eq!(
            place(0, &runs, &[false, false, false, false]),
            [0, 0x100, 0xF0, 0xF8]
        );
    }

    #[test]
    fn moves_a_loop_past_a_larger_table() {
        let runs = [run(0xF0, &[]), run(0x40, &[(0, 0x20)]), run(0x30, &[])];
        assert_eq!(place(0, &runs, &[false, false, false]), [0, 0x120, 0xF0]);
    }

    #[test]
    fn leaves_a_loop_crossing_when_nothing_after_it_helps() {
        // There is no later run to place before the loop.
        let runs = [run(0xF0, &[]), run(0x40, &[(0, 0x20)])];
        assert_eq!(place(0, &runs, &[false, false]), [0, 0xF0]);
    }

    #[test]
    fn leads_a_piece_of_a_function_in_with_a_smaller_run() {
        // The function's second piece would cross a page, so the table goes
        // before it.
        let runs = [
            run(0x10, &[]),
            run(0xE0, &[]),
            run(0x20, &[(0, 0x18)]),
            run(0x10, &[]),
        ];
        let placed = place(0, &runs, &[false, false, true, false]);
        assert_eq!(placed, [0, 0x10, 0x100, 0xF0]);
    }

    #[test]
    fn places_a_waiting_run_once_when_a_piece_leads_in_with_it() {
        // Both functions wait. When the first is placed at the end, the second
        // is used to move its second piece, and must then no longer be waiting.
        let runs = [
            run(0xF0, &[]),
            run(0x10, &[(0x08, 0x10)]),
            run(0x108, &[(0x80, 0x104)]),
            run(0x80, &[(0x08, 0x18)]),
        ];
        let placed = place(0, &runs, &[false, false, true, false]);
        assert_eq!(placed, [0, 0xF0, 0x180, 0x100]);
    }

    #[test]
    fn goes_once_its_loop_crosses_no_page_though_another_branch_still_does() {
        // When its turn comes, the loop and one other branch cross a page.
        // After the table, only one branch does.
        let looping = Run {
            size: 0x40,
            loops: vec![(0, 0x20)],
            forward: vec![(0x08, 0x10), (0x30, 0x38)],
        };
        let runs = [run(0xF4, &[]), looping, run(0xD8, &[]), run(0x10, &[])];
        assert_eq!(place(0, &runs, &[false; 4]), [0, 0x1CC, 0xF4, 0x20C]);
    }

    #[test]
    fn moves_the_start_like_any_other_run() {
        let runs = [run(0x20, &[(0x08, 0x18)]), run(0x10, &[])];
        assert_eq!(place(0xF0, &runs, &[false, false]), [0x10, 0]);
    }

    #[test]
    fn ignores_a_branch_of_a_page_or_more() {
        let runs = [run(0xF8, &[]), run(0x180, &[(0, 0x120)]), run(0x08, &[])];
        assert_eq!(place(0, &runs, &[false, false, false]), [0, 0xF8, 0x278]);
    }

    #[test]
    fn counts_pages_from_where_the_image_loads() {
        let runs = [run(0x10, &[]), run(0x20, &[(0, 0x18)]), run(0x10, &[])];
        let flags = [false; 3];
        assert_eq!(place(0x2F0, &runs, &flags), [0, 0x10, 0x30]);
        assert_eq!(place(0x2E8, &runs, &flags), [0, 0x20, 0x10]);
    }
}
