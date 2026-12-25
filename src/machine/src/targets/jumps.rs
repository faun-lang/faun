//! Removes unneeded jumps from allocated code.
//!
//! Lowering emits one block at a time, so its output has jumps to other jumps
//! and jumps to the next instruction. [`tidy`] removes them, along with
//! unreachable code. Here a branch skips a jump, and one branch with the
//! opposite condition can do the work of both:
//!
//! ```text
//!       if 1 over                unless 1 away
//!       jump away          over: step
//! over: step               away: return
//! away: return
//! ```
//!
//! If a call also led to `jump away`, both instructions would have to stay.
//!
//! [`thread`] goes further. If the code at a jump's target soon returns or
//! jumps, that code can take the place of the jump.

use std::ops::Range;

use super::code::{Code, Label};

/// Where control goes after an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    /// To the next instruction.
    Next,
    /// To the next instruction, with a label that is also reachable, such as
    /// the target of a call.
    Names(Label),
    /// To a label if a condition holds, and otherwise to the next instruction.
    Branch(Label),
    /// To a label.
    Jump(Label),
    /// Out of this code, such as a return.
    Leaves,
}

impl Flow {
    const fn label(self) -> Option<Label> {
        match self {
            Self::Names(label) | Self::Branch(label) | Self::Jump(label) => Some(label),
            Self::Next | Self::Leaves => None,
        }
    }

    /// Whether the next instruction is unreachable from this one.
    #[must_use]
    pub const fn ends_path(self) -> bool {
        matches!(self, Self::Jump(_) | Self::Leaves)
    }
}

/// An instruction that may transfer control.
pub trait Transfer {
    fn flow(&self) -> Flow;

    /// Changes the target of a jump or a branch.
    fn retarget(&mut self, label: Label);

    /// Negates the condition of a branch.
    fn invert(&mut self);
}

/// Removes unneeded jumps as [`tidy`] does. It also replaces a jump with the
/// code at its target if that code is short and ends in a jump or a return.
///
/// Execution can start at the first instruction or at any label in `entered`.
///
/// # Panics
/// If an instruction or `entered` names a label that is not bound.
pub fn thread<I: Transfer + Copy>(code: &mut Code<I>, entered: &[Label]) {
    // This ends because each round leaves fewer jumps. A copied run contains no
    // jumps, and `tidy` removes the original of a run that moved.
    loop {
        tidy(code, entered);
        if !replace_jumps(code, entered) {
            return;
        }
    }
}

/// Counts the instructions that name each position, plus the labels in
/// `entered` that are bound there. The last count is for the end of the code.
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

/// Removes jumps to other jumps, jumps to the next instruction, and
/// unreachable code. A branch over a single jump becomes one branch with the
/// opposite condition.
///
/// Execution can start at the first instruction or at any label in `entered`.
///
/// # Panics
/// If an instruction or `entered` names a label that is not bound.
pub fn tidy<I: Transfer>(code: &mut Code<I>, entered: &[Label]) {
    skip_jumps(code);
    let reached = Reached::from(code, entered);
    let kept = fold(code, reached);
    code.keep(&kept);
}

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

/// The final target of the chain of jumps that starts at each label.
struct Ends {
    found: Vec<Option<Label>>,
    /// Empty between calls. It is a field to reuse its allocation.
    passed: Vec<Label>,
}

impl Ends {
    fn follow<I: Transfer>(&mut self, code: &Code<I>, label: Label) -> Label {
        let mut end = label;
        while self.found[end.index()].is_none()
            && let Some(inst) = code.insts().get(position(code, end))
            && let Flow::Jump(next) = inst.flow()
        {
            // Ends the search if the chain is a loop.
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

struct Reached {
    /// Whether each instruction is reachable.
    live: Vec<bool>,
    /// Whether each position is entered from outside or is the target of a
    /// reachable instruction.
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

/// Merges each branch over a single jump into one branch, and returns which
/// instructions to keep.
///
/// This goes from the last instruction to the first. After it removes a jump,
/// an earlier jump may lead to its own next instruction, and going backwards
/// finds that one too.
fn fold<I: Transfer>(code: &mut Code<I>, reached: Reached) -> Vec<bool> {
    let Reached {
        live: mut kept,
        landed,
    } = reached;
    let count = kept.len();
    // The first kept instruction at or after each position.
    let mut survivor: Vec<usize> = (0..=count).collect();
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
                // `survivor[next]` can stay, since nothing jumps there.
                kept[next] = false;
                next = after;
            }
        }
        (next, after) = (at, next);
    }
    kept
}

/// The most instructions that can move from a jump's target to the jump, not
/// counting the jump or return that ends them. Moving adds no code, so this
/// limit only keeps the search short.
const MOVED: usize = 24;

/// The most instructions that can be copied from a jump's target to the jump,
/// not counting the return that ends them. This is also the most instructions
/// that each copy adds, since the return takes the place of the jump.
const COPIED: usize = 1;

/// Returns whether it replaced any jump.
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

/// The instructions that can replace a jump to `start`.
///
/// If that jump is the only way to reach them, they can move, because [`tidy`]
/// then removes the originals. Otherwise they are copied, and must not include
/// a jump or a call. Copying a jump would save nothing, and we haven't measured
/// whether copying a call helps.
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

/// The instructions from `start` to the first jump or return, if at most
/// `most` come before it and nothing jumps into the middle.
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
        /// Taken if condition `on` equals `when`.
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

    /// Parses lines such as `loop: if 1 out`, a branch to `out` that is taken
    /// if condition 1 holds. `unless` branches if it does not.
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

    /// Prints one instruction per line, with `@2` for a target at position 2.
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
        assert_tidied(
            "if 2 jump
             if 1 over
             jump: jump away
             over: step 1
             away: return",
            &["if 2 @3", "unless 1 @3", "step 1", "return"],
        );
        // The jump has to stay for the call.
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

    #[derive(Debug, PartialEq, Eq)]
    enum Ending {
        Returned,
        PastTheEnd,
        Running,
    }

    /// Runs the code from `start` until it ends or has taken eight steps.
    /// Bit `on` of `conditions` is the value of condition `on`.
    fn execute(code: &Code<Toy>, start: Label, conditions: usize) -> (Vec<usize>, Ending) {
        let position = |label| code.position(label).expect("a bound label");
        let (mut steps, mut callers) = (Vec::new(), Vec::new());
        let mut at = position(start);
        // Four instructions that run this long without eight steps are in a loop.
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
    /// A step, a return, and a call, a jump and a branch to each position.
    const CHOICES: usize = 2 + 3 * (LENGTH + 1);

    /// The program whose instructions are the digits of `number` in base
    /// [`CHOICES`], with a label at each position.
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
