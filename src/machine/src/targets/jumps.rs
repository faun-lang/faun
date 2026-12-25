//! Taking out the jumps that lowering did not need to write.
//!
//! Lowering writes each block without knowing what is around it, so a jump
//! may lead to another jump or to the next instruction. [`tidy`] takes those
//! out, with the code nothing reaches:
//!
//! ```text
//!       if 1 over                unless 1 away
//!       jump away          over: step
//! over: step               away: return
//! away: return
//! ```
//!
//! Were a call to lead to the jump to `away`, it and the branch would stay.
//! [`thread`] also replaces a jump with the code it leads to where that is
//! short, which leaves more to tidy.
//!
//! A target describes its instructions through [`Transfer`].

use std::ops::Range;

use super::code::{Code, Label};

/// Where control goes after an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    /// To the next instruction.
    Next,
    /// To the next instruction, though it names a label that control may
    /// reach meanwhile or later, as a call does.
    Names(Label),
    /// To a label or to the next instruction.
    Branch(Label),
    /// To a label.
    Jump(Label),
    /// Nowhere in this code that a label says, as after a return.
    Leaves,
}

impl Flow {
    /// The label it says control reaches, if any.
    const fn label(self) -> Option<Label> {
        match self {
            Self::Names(label) | Self::Branch(label) | Self::Jump(label) => Some(label),
            Self::Next | Self::Leaves => None,
        }
    }

    /// Whether control never goes on to the next instruction.
    #[must_use]
    pub const fn ends_path(self) -> bool {
        matches!(self, Self::Jump(_) | Self::Leaves)
    }
}

/// An instruction that may transfer control.
pub trait Transfer {
    fn flow(&self) -> Flow;

    /// Make a jump or a branch go to `label`.
    fn retarget(&mut self, label: Label);

    /// Make a branch taken exactly where it was not.
    fn invert(&mut self);
}

/// Take out needless jumps, replacing some with the code they lead to.
///
/// Control enters at the first instruction and at the labels in `entered`.
/// Neither they nor any label that a remaining instruction names is lost.
///
/// # Panics
/// If an instruction or `entered` names a label that is not bound.
pub fn thread<I: Transfer + Copy>(code: &mut Code<I>, entered: &[Label]) {
    // A replaced jump is gone and no replacement adds one, but for the jump
    // that ends a moved run, whose original nothing reaches any more. So each
    // round leaves fewer jumps, and this ends, in practice within a few rounds.
    loop {
        tidy(code, entered);
        if !replace_jumps(code, entered) {
            return;
        }
    }
}

/// How many instructions and labels in `entered` lead to each
/// position by name. The last count is of the position past the code.
///
/// # Panics
/// If an instruction or `entered` names a label that is not bound.
#[must_use]
pub fn landings<I: Transfer>(code: &Code<I>, entered: &[Label]) -> Vec<usize> {
    let mut landings = vec![0; code.insts().len() + 1];
    let named = code.insts().iter().filter_map(|inst| inst.flow().label());
    for label in named.chain(entered.iter().copied()) {
        landings[position(code, label)] += 1;
    }
    landings
}

/// Lead each jump past the jumps it leads to, and drop the code nothing
/// reaches and the jumps to what follows them. A branch over one jump becomes
/// that jump, inverted.
///
/// # Panics
/// As [`thread`] does.
pub fn tidy<I: Transfer>(code: &mut Code<I>, entered: &[Label]) {
    skip_jumps(code);
    let reached = Reached::from(code, entered);
    let kept = fold(code, reached);
    code.keep(&kept);
}

/// Lead each jump and branch to where the jumps at its label end.
fn skip_jumps<I: Transfer>(code: &mut Code<I>) {
    let mut ends = Ends {
        found: vec![None; code.labels().len()],
        passed: Vec::new(),
    };
    for at in 0..code.insts().len() {
        if let Flow::Jump(label) | Flow::Branch(label) = code.insts()[at].flow() {
            let end = ends.follow(code, label);
            code.insts_mut()[at].retarget(end);
        }
    }
}

/// Where the jumps at each label end, found once however many lead there.
struct Ends {
    found: Vec<Option<Label>>,
    /// Kept between calls for its allocation.
    passed: Vec<Label>,
}

impl Ends {
    fn follow<I: Transfer>(&mut self, code: &Code<I>, label: Label) -> Label {
        let mut end = label;
        while self.found[end.index()].is_none()
            && let Some(inst) = code.insts().get(position(code, end))
            && let Flow::Jump(next) = inst.flow()
        {
            // Jumps that lead back here never end, and here is as good a
            // place as any in their loop.
            self.found[end.index()] = Some(end);
            self.passed.push(end);
            end = next;
        }
        let end = self.found[end.index()].unwrap_or(end);
        for label in self.passed.drain(..) {
            self.found[label.index()] = Some(end);
        }
        end
    }
}

/// What control reaches.
struct Reached {
    /// Whether it reaches each instruction.
    live: Vec<bool>,
    /// Whether a live instruction or a label entered leads to each position by
    /// name.
    landed: Vec<bool>,
}

impl Reached {
    fn from<I: Transfer>(code: &Code<I>, entered: &[Label]) -> Self {
        let insts = code.insts();
        let mut live = vec![false; insts.len()];
        let mut landed = vec![false; insts.len() + 1];
        let mut pending = vec![0];
        for &label in entered {
            let at = position(code, label);
            landed[at] = true;
            pending.push(at);
        }
        while let Some(start) = pending.pop() {
            for at in start..insts.len() {
                if live[at] {
                    break;
                }
                live[at] = true;
                let flow = insts[at].flow();
                if let Some(label) = flow.label() {
                    let to = position(code, label);
                    landed[to] = true;
                    pending.push(to);
                }
                if flow.ends_path() {
                    break;
                }
            }
        }
        Self { live, landed }
    }
}

/// Invert each branch over one jump, and return which instructions to keep:
/// the live ones, but for those jumps and the jumps to what follows them.
///
/// Whether a jump is needless depends only on what survives after it, so
/// this walks backwards, and one walk finds every such jump. It misses a
/// branch to where the jump after it goes, which is slower and not wrong.
///
/// What is landed on may change as jumps go, but not for a jump that remains.
/// Jumps and branches lead past it already, unless it is in a loop of jumps,
/// and then one in the loop leads to it for good. An inverted branch lands
/// where the jump it replaces did.
fn fold<I: Transfer>(code: &mut Code<I>, reached: Reached) -> Vec<bool> {
    let Reached {
        live: mut kept,
        landed,
    } = reached;
    let count = kept.len();
    // The first survivor from each position on, of those walked.
    let mut survivor: Vec<usize> = (0..=count).collect();
    // The next two survivors.
    let (mut next, mut after) = (count, count);
    for at in (0..count).rev() {
        if !kept[at] {
            survivor[at] = next;
            continue;
        }
        let flow = code.insts()[at].flow();
        if let Flow::Jump(label) | Flow::Branch(label) = flow
            && let to = position(code, label)
            && to > at
        {
            let to = survivor[to];
            if to == next {
                kept[at] = false;
                survivor[at] = next;
                continue;
            }
            if to == after
                && matches!(flow, Flow::Branch(_))
                && !landed[next]
                && let Flow::Jump(over) = code.insts()[next].flow()
            {
                let inst = &mut code.insts_mut()[at];
                inst.invert();
                inst.retarget(over);
                // Nothing lands on it, so `survivor` is not asked about it.
                kept[next] = false;
                next = after;
            }
        }
        (next, after) = (at, next);
    }
    kept
}

/// The most instructions moved to a jump, not counting the jump or return
/// that ends them. Moving adds no code, so this only bounds the search. It
/// has not been tuned.
const MOVED: usize = 24;

/// The most instructions before a return that are copied with it, however
/// many jumps lead there. Each copy saves a jump on its path, and adds at most
/// this many instructions, since the return takes the jump's place.
const COPIED: usize = 1;

/// Replace each jump that a short run can stand in for with that run, and
/// return whether there were any.
fn replace_jumps<I: Transfer + Copy>(code: &mut Code<I>, entered: &[Label]) -> bool {
    let landings = landings(code, entered);
    let runs: Vec<_> = (code.insts().iter().enumerate())
        .filter_map(|(at, inst)| match inst.flow() {
            Flow::Jump(label) => Some((at, stand_in(code, position(code, label), &landings)?)),
            _ => None,
        })
        .collect();
    code.copy_runs(&runs);
    !runs.is_empty()
}

/// The run that can take the place of a jump to `start`.
///
/// Where only that jump leads to it, the run moves: [`tidy`] drops the
/// original, so no code grows. Such a run cannot end in a jump to its own
/// start, which would be a second one. Otherwise it is a copy, and may name
/// no label: copying a jump saves none, and whether copying a call pays has not
/// been measured.
fn stand_in<I: Transfer>(code: &Code<I>, start: usize, landings: &[usize]) -> Option<Range<usize>> {
    let insts = code.insts();
    let falls_in = start == 0 || !insts[start - 1].flow().ends_path();
    if landings[start] == 1 && !falls_in {
        return run(code, start, MOVED, landings);
    }
    run(code, start, COPIED, landings).filter(|run| {
        let mut flows = insts[run.clone()].iter().map(Transfer::flow);
        flows.all(|flow| flow.label().is_none())
    })
}

/// The instructions from `start` through the first that ends their path, if
/// at most `most` come before it and nothing lands among them.
fn run<I: Transfer>(
    code: &Code<I>,
    start: usize,
    most: usize,
    landings: &[usize],
) -> Option<Range<usize>> {
    let insts = code.insts();
    let within = start..insts.len().min(start + most + 1);
    let last = within
        .take_while(|&at| at == start || landings[at] == 0)
        .find(|&at| insts[at].flow().ends_path())?;
    Some(start..last + 1)
}

fn position<I>(code: &Code<I>, label: Label) -> usize {
    code.position(label).expect("a label named is bound")
}

#[cfg(test)]
mod tests {
    use rustc_hash::FxHashMap as HashMap;
    use std::fmt::Write as _;

    use super::{COPIED, Flow, MOVED, Transfer, thread, tidy};
    use crate::targets::code::{Code, Label};

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Toy {
        Step(usize),
        Call(Label),
        Jump(Label),
        /// Taken where the condition numbered `on` is `when`.
        Branch {
            on: usize,
            when: bool,
            to: Label,
        },
        Return,
    }

    impl Transfer for Toy {
        fn flow(&self) -> Flow {
            match *self {
                Self::Step(_) => Flow::Next,
                Self::Call(to) => Flow::Names(to),
                Self::Jump(to) => Flow::Jump(to),
                Self::Branch { to, .. } => Flow::Branch(to),
                Self::Return => Flow::Leaves,
            }
        }

        fn retarget(&mut self, label: Label) {
            if let Self::Jump(to) | Self::Branch { to, .. } = self {
                *to = label;
            }
        }

        fn invert(&mut self) {
            if let Self::Branch { when, .. } = self {
                *when = !*when;
            }
        }
    }

    /// Reads lines such as `loop: if 1 out`, for a branch to `out` where
    /// condition 1 holds. `unless` is its inverse.
    fn parse(text: &str) -> Code<Toy> {
        let mut code = Code::default();
        let mut labels = HashMap::<&str, Label>::default();
        for line in text.lines().map(str::trim) {
            let mut words = line.split_whitespace().peekable();
            while let Some(name) = words.next_if(|word| word.ends_with(':')) {
                let name = name.trim_end_matches(':');
                let label = *labels.entry(name).or_insert_with(|| code.label());
                code.bind(label);
            }
            let words: Vec<_> = words.collect();
            let mut to = |name| *labels.entry(name).or_insert_with(|| code.label());
            let number = |word: &str| word.parse().expect("a number");
            let inst = match words[..] {
                [] => continue,
                ["step", id] => Toy::Step(number(id)),
                ["call", name] => Toy::Call(to(name)),
                ["jump", name] => Toy::Jump(to(name)),
                [way @ ("if" | "unless"), on, name] => Toy::Branch {
                    on: number(on),
                    when: way == "if",
                    to: to(name),
                },
                ["return"] => Toy::Return,
                _ => panic!("not an instruction: {line}"),
            };
            code.push(inst);
        }
        code
    }

    /// One instruction a line, naming each target `@` its position.
    fn show(code: &Code<Toy>) -> String {
        let mut text = String::new();
        let at = |label| code.position(label).expect("a bound label");
        for inst in code.insts() {
            match *inst {
                Toy::Step(id) => writeln!(text, "step {id}"),
                Toy::Call(to) => writeln!(text, "call @{}", at(to)),
                Toy::Jump(to) => writeln!(text, "jump @{}", at(to)),
                Toy::Branch { on, when, to } => {
                    let way = if when { "if" } else { "unless" };
                    writeln!(text, "{way} {on} @{}", at(to))
                }
                Toy::Return => writeln!(text, "return"),
            }
            .expect("a string takes any text");
        }
        text
    }

    #[track_caller]
    fn assert_tidied(before: &str, after: &[&str]) {
        let mut code = parse(before);
        tidy(&mut code, &[]);
        assert_eq!(show(&code).lines().collect::<Vec<_>>(), after);
    }

    #[track_caller]
    fn assert_threaded(before: &str, after: &[&str]) {
        let mut code = parse(before);
        thread(&mut code, &[]);
        assert_eq!(show(&code).lines().collect::<Vec<_>>(), after);
    }

    #[test]
    fn a_jump_to_a_jump_goes_where_that_one_does() {
        assert_tidied(
            "if 1 first
             return
             first: jump second
             step 1
             second: step 2
             return",
            &["if 1 @2", "return", "step 2", "return"],
        );
    }

    #[test]
    fn a_branch_over_one_jump_becomes_that_jump_inverted() {
        assert_tidied(
            "if 1 over
             jump away
             over: step 1
             away: return",
            &["unless 1 @2", "step 1", "return"],
        );
        // Another branch to the jump goes past it.
        assert_tidied(
            "if 2 jump
             if 1 over
             jump: jump away
             over: step 1
             away: return",
            &["if 2 @3", "unless 1 @3", "step 1", "return"],
        );
        // A call leads to the jump.
        assert_tidied(
            "call jump
             if 1 over
             jump: jump away
             over: step 1
             away: return",
            &["call @2", "if 1 @3", "jump @4", "step 1", "return"],
        );
    }

    #[test]
    fn a_jump_across_code_that_goes_leads_to_what_follows() {
        assert_tidied(
            "if 1 end
             if 2 end
             jump end
             step 1
             end: return",
            &["return"],
        );
    }

    #[test]
    fn code_that_only_unreached_code_leads_to_goes_with_it() {
        assert_tidied(
            "return
             first: step 1
             jump second
             second: step 2
             jump first",
            &["return"],
        );
    }

    #[test]
    fn a_loop_of_jumps_stays_a_loop() {
        assert_tidied(
            "if 1 first
             return
             first: jump second
             step 1
             second: jump first",
            &["if 1 @2", "return", "jump @2"],
        );
    }

    #[test]
    fn code_entered_from_outside_stays() {
        let mut code = parse("return\n inside: return\n return");
        let inside = code.label_at(1);
        tidy(&mut code, &[inside]);
        assert_eq!(show(&code), "return\nreturn\n");
        assert_eq!(code.position(inside), Some(1));
    }

    #[test]
    fn a_run_entered_from_outside_does_not_move() {
        let mut code = parse(
            "if 1 other
             step 1
             jump inside
             other: step 2
             return
             inside: step 3
             step 4
             return
             step 5
             return",
        );
        let entered = [5, 8].map(|at| code.label_at(at));
        let before = show(&code);
        thread(&mut code, &entered);
        assert_eq!(show(&code), before);
    }

    #[test]
    fn a_run_only_one_jump_leads_to_moves_there() {
        assert_threaded(
            "if 1 other
             step 1
             jump run
             other: step 2
             return
             run: step 3
             step 4
             return",
            &[
                "if 1 @5", "step 1", "step 3", "step 4", "return", "step 2", "return",
            ],
        );
        // A branch lands inside it.
        assert_threaded(
            "if 1 other
             step 1
             jump run
             other: if 2 middle
             return
             run: step 3
             step 4
             middle: step 5
             step 6
             return",
            &[
                "if 1 @3", "step 1", "jump @5", "if 2 @7", "return", "step 3", "step 4", "step 5",
                "step 6", "return",
            ],
        );
    }

    #[test]
    fn a_run_too_long_to_move_stays() {
        for length in [MOVED, MOVED + 1] {
            let run = "step 2\n".repeat(length);
            let mut code = parse(&format!(
                "if 1 other\n step 1\n jump run\n other: step 1\n return\n run: {run} return"
            ));
            thread(&mut code, &[]);
            let moved = code.insts()[2] == Toy::Step(2);
            assert_eq!(moved, length == MOVED, "{length} instructions");
        }
    }

    #[test]
    fn a_short_return_is_copied_to_every_jump() {
        for length in [COPIED, COPIED + 1] {
            let run = "step 3\n".repeat(length);
            let mut code = parse(&format!(
                "if 1 other\n step 1\n jump out\n other: step 2\n jump out\n step 4\n out: {run} return"
            ));
            thread(&mut code, &[]);
            let copied = !code.insts().iter().any(|inst| matches!(inst, Toy::Jump(_)));
            assert_eq!(copied, length == COPIED, "{length} instructions");
        }
    }

    #[test]
    fn a_shared_run_that_names_a_label_is_not_copied() {
        for run in ["step 3\n jump other", "call away\n return"] {
            let mut code = parse(&format!(
                "if 1 other
                 step 1
                 jump run
                 other: if 2 run
                 away: return
                 run: {run}"
            ));
            let before = show(&code);
            thread(&mut code, &[]);
            assert_eq!(show(&code), before);
        }
    }

    /// How a run of the code ended.
    #[derive(Debug, PartialEq, Eq)]
    enum Ending {
        Returned,
        PastTheEnd,
        /// It was still going, whether or not it took steps.
        Running,
    }

    /// The steps taken from `start`, up to eight, and how the run ended.
    /// Condition `on` is bit `on` of `conditions` for the whole run.
    fn execute(code: &Code<Toy>, start: Label, conditions: usize) -> (Vec<usize>, Ending) {
        let position = |label| code.position(label).expect("a bound label");
        let (mut steps, mut callers) = (Vec::new(), Vec::new());
        let mut at = position(start);
        // Of four instructions, this many without eight steps never end.
        for _ in 0..200 {
            let Some(&inst) = code.insts().get(at) else {
                return (steps, Ending::PastTheEnd);
            };
            at += 1;
            match inst {
                Toy::Step(id) => steps.push(id),
                Toy::Call(to) => {
                    callers.push(at);
                    at = position(to);
                }
                Toy::Branch { on, when, to } if (conditions >> on & 1 == 1) == when => {
                    at = position(to);
                }
                Toy::Branch { .. } => {}
                Toy::Jump(to) => at = position(to),
                Toy::Return => match callers.pop() {
                    Some(caller) => at = caller,
                    None => return (steps, Ending::Returned),
                },
            }
            if steps.len() == 8 {
                break;
            }
        }
        (steps, Ending::Running)
    }

    const LENGTH: usize = 4;
    /// A step, a return, and a call, a jump or a branch to each position.
    const CHOICES: usize = 2 + 3 * (LENGTH + 1);

    /// The program that the digits of `number` choose, and its positions.
    fn numbered(mut number: usize) -> (Code<Toy>, [Label; LENGTH + 1]) {
        let mut code = Code::default();
        let labels = [(); LENGTH + 1].map(|()| code.label());
        for (at, &label) in labels.iter().enumerate() {
            code.bind(label);
            if at == LENGTH {
                break;
            }
            let choice = number % CHOICES;
            number /= CHOICES;
            code.push(match choice.checked_sub(2).map(|way| (way / 3, way % 3)) {
                None if choice == 0 => Toy::Step(at),
                None => Toy::Return,
                Some((to, 0)) => Toy::Call(labels[to]),
                Some((to, 1)) => Toy::Jump(labels[to]),
                Some((to, _)) => Toy::Branch {
                    on: at,
                    when: true,
                    to: labels[to],
                },
            });
        }
        (code, labels)
    }

    #[track_caller]
    fn assert_same_runs(before: &Code<Toy>, after: &Code<Toy>, start: Label) {
        let is_tested = |on| matches!(before.insts().get(on), Some(Toy::Branch { .. }));
        let tested: usize = (0..LENGTH).map(|on| usize::from(is_tested(on)) << on).sum();
        for conditions in (0..=tested).filter(|conditions| conditions & !tested == 0) {
            assert_eq!(
                execute(after, start, conditions),
                execute(before, start, conditions),
                "with conditions {conditions:b}, from\n{}to\n{}",
                show(before),
                show(after)
            );
        }
    }

    #[test]
    fn every_program_of_four_instructions_runs_as_before() {
        let programs = CHOICES.pow(u32::try_from(LENGTH).expect("a small number"));
        for number in 0..programs {
            let (before, labels) = numbered(number);
            // They take turns to be entered at each instruction, too.
            let entered = [labels[number % LENGTH]];
            let mut tidied = before.clone();
            tidy(&mut tidied, &entered);
            let mut again = tidied.clone();
            tidy(&mut again, &entered);
            assert_eq!(again.insts().len(), tidied.insts().len(), "once is enough");
            let mut threaded = before.clone();
            thread(&mut threaded, &entered);
            for start in [labels[0], entered[0]] {
                assert_same_runs(&before, &tidied, start);
                assert_same_runs(&before, &threaded, start);
            }
        }
    }
}
