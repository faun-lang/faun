//! Where each run of code goes, so that fewer branches cross a page.
//!
//! A taken branch to another page costs a cycle more, and a loop's back
//! branch is taken on every turn, so a loop that straddles a page boundary
//! pays a cycle a turn for nothing but where it happened to land. Which
//! branches run most is not known here, so every one counts the same.
//!
//! The image is cut into runs that nothing falls into and no branch leaves:
//! the start, which the reset routine falls through and which is where the
//! image is entered wherever it goes, then whole functions and tables, and
//! the further pieces of each, which follow it in order. Runs keep the order
//! they were written in, so an image whose branches cross no page is laid
//! out as written. A run with a branch that would cross where it comes up
//! waits until the runs after it bring the end to a place where none does. A piece that may not wait goes
//! after the smallest run still to place that ends just where none of the
//! piece's branches cross. Runs are laid end to end with nothing between them,
//! so the image is as large as it was written: what still crosses once every
//! run is placed is left crossing.

/// A branch is the bytes between just past it and its target, the lower
/// first, measured from the start of its run.
pub(crate) type Span = (usize, usize);

/// How many of a run's loops, then of its other branches, cross a page.
type Cost = (usize, usize);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Run {
    pub(crate) size: usize,
    /// The branches back to a head at or before them.
    pub(crate) loops: Vec<Span>,
    pub(crate) forward: Vec<Span>,
}

impl Run {
    /// What the run's branches cost with the run at `at`. A loop is taken
    /// on every turn but the last, so it counts before any other branch.
    /// One spanning a page or more crosses one wherever it goes, so it is
    /// left out.
    fn cost(&self, at: usize) -> Cost {
        let crossing = |spans: &[Span]| {
            spans
                .iter()
                .filter(|&&(low, high)| high - low < 0x100 && (at + low) >> 8 != (at + high) >> 8)
                .count()
        };
        (crossing(&self.loops), crossing(&self.forward))
    }

    /// The least the run's branches cost wherever it goes in a page.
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

/// Where each run starts, from `base`, the image's first address. Runs keep
/// the order they were written in unless a branch would cross a page. A
/// `joined` run is the next piece of the run before it, and follows it in
/// order.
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
    // What still waits goes at the end, crossing as it must.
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
    /// The least each run's branches cost wherever it goes.
    least: Vec<Cost>,
    placed: Vec<Option<usize>>,
    /// Runs whose branches would cost more than their least where they came
    /// up, waiting for the end to reach a place where they cost no more.
    /// Each with what it would have cost there.
    waiting: Vec<(usize, Cost)>,
}

impl Placing<'_> {
    /// Places the run at `at` at the end.
    fn put(&mut self, at: usize) {
        debug_assert!(self.placed[at].is_none(), "each run placed once");
        self.placed[at] = Some(self.end);
        self.end += self.runs[at].size;
    }

    /// Whether the run at `at` costs its least at `address`.
    fn fits(&self, at: usize, address: usize) -> bool {
        self.runs[at].cost(address) == self.least[at]
    }

    /// A run with no pieces joined to it, which may go anywhere whole.
    fn single(&self, at: usize) -> bool {
        !self.joined[at] && self.joined.get(at + 1) != Some(&true)
    }

    fn next(&mut self, at: usize) {
        if self.placed[at].is_some() || self.joined[at] {
            return;
        }
        // A run that would cost more than its least where it came up waits
        // for the end to reach a place where it does not, moving only itself.
        if !self.fits(at, self.end) {
            self.waiting.push((at, self.runs[at].cost(self.end)));
            return;
        }
        self.put(at);
        self.follow(at);
        self.wake();
    }

    /// Places the pieces joined to the run at `at`, each in turn at the end.
    /// One that would cost more than its least there first takes the
    /// smallest run that costs its least at the end and ends just where the
    /// piece costs its least.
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

    /// A waiting run goes as soon as the end is a place it costs its least,
    /// or where its loops cost their least and crossed more where it came up:
    /// a loop counts before any other branch.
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
        // Neither table alone moves the loop past 0x100, so it waits for both.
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
        // Nothing follows the loop, and nothing pads it past the page.
        let runs = [run(0xF0, &[]), run(0x40, &[(0, 0x20)])];
        assert_eq!(place(0, &runs, &[false, false]), [0, 0xF0]);
    }

    #[test]
    fn leads_a_piece_of_a_function_in_with_a_smaller_run() {
        // The function's second piece would cross, so the table goes first.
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
        // Both functions wait; once the first goes at the end, its second
        // piece takes the other as its lead-in, which then waits no more.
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
        // Where it comes up both the loop and a branch out of it cross; past
        // the table the loop crosses nothing, and one branch still crosses.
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
