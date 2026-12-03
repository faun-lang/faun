//! Jumps the way lowering writes them, taken the way a reader would: a
//! jump to a jump is a jump to where the second goes, a jump to the next
//! instruction is nothing, a conditional jump over one other jump is that
//! jump taken the other way, and a jump to a return is the return.

use crate::machine::{Inst, Label};
use faun_core::targets::code::Code;

/// Rewrite `code` until none of those shapes is left, keeping whatever
/// `kept` names, such as where each function starts.
pub(crate) fn thread(code: &mut Code<Inst>, kept: &[Label]) {
    // Each round drops an instruction or stops: a run taking a jump's place
    // leaves the run it was copied from reached by nothing.
    loop {
        while retarget(code) | drop_redundant(code, kept) {}
        if !copy_short_runs(code, kept) {
            break;
        }
    }
}

/// The most instructions a jump is replaced by, beside the jump or return
/// ending them.
const COPIED: usize = 8;

/// Where one jump alone reaches a short run ending in a jump or a return,
/// and nothing falls into it, the run takes that jump's place: one jump
/// fewer on the way, and the run left behind is reached by nothing.
fn copy_short_runs(code: &mut Code<Inst>, kept: &[Label]) -> bool {
    let mut reached = vec![0u32; code.insts().len() + 1];
    let targets = code
        .insts()
        .iter()
        .filter_map(|inst| inst.target())
        .chain(kept.iter().copied());
    for label in targets {
        if let Some(position) = code.position(label) {
            reached[position] += 1;
        }
    }
    let runs: Vec<(usize, Vec<Inst>)> = (0..code.insts().len())
        .filter_map(|at| {
            let Inst::Jump { target } = code.insts()[at] else {
                return None;
            };
            let start = code.position(target)?;
            if reached[start] != 1 || start == 0 || !code.insts()[start - 1].ends_flow() {
                return None;
            }
            short_run(code, start, &reached).map(|run| (at, run))
        })
        .collect();
    let copied = !runs.is_empty();
    for (at, run) in runs.into_iter().rev() {
        code.replace(at, run);
    }
    copied
}

/// The instructions from `start` to the jump or return ending them, where
/// nothing lands among them and the jump leads elsewhere.
fn short_run(code: &Code<Inst>, start: usize, reached: &[u32]) -> Option<Vec<Inst>> {
    let mut run = Vec::new();
    for (at, inst) in code
        .insts()
        .get(start..)?
        .iter()
        .enumerate()
        .take(COPIED + 1)
    {
        if at > 0 && reached[start + at] > 0 {
            return None;
        }
        match *inst {
            Inst::Jump { target } => {
                if code.position(target) == Some(start) {
                    return None;
                }
                run.push(*inst);
                return (run.len() > 1).then_some(run);
            }
            Inst::Return => {
                run.push(*inst);
                return (run.len() > 1).then_some(run);
            }
            // A literal or an address worked out from where it stands
            // moves with it, which the encoding allows for; a call keeps
            // its own place.
            Inst::Call { .. } => return None,
            _ => run.push(*inst),
        }
    }
    None
}

/// Where a jump to `label` ends up, following unconditional jumps.
fn destination(code: &Code<Inst>, label: Label) -> Label {
    let mut current = label;
    for _ in 0..16 {
        let Some(at) = code.position(current) else {
            return current;
        };
        match code.insts().get(at) {
            Some(&Inst::Jump { target }) if target != current => current = target,
            _ => return current,
        }
    }
    current
}

fn retarget(code: &mut Code<Inst>) -> bool {
    let mut changed = false;
    for at in 0..code.insts().len() {
        let inst = code.insts()[at];
        let Some(target) = inst.target() else {
            continue;
        };
        if matches!(inst, Inst::Call { .. } | Inst::Adr { .. }) {
            continue;
        }
        let to = destination(code, target);
        if to != target {
            code.insts_mut()[at].retarget(to);
            changed = true;
        }
        // A jump to a return returns.
        if let Inst::Jump { target } = code.insts()[at]
            && let Some(position) = code.position(target)
            && code.insts().get(position) == Some(&Inst::Return)
        {
            code.insts_mut()[at] = Inst::Return;
            changed = true;
        }
    }
    changed
}

/// Whether a label something reaches stands at each position, and one
/// past the last: a label nothing jumps to, calls or names a function by
/// stands for nothing.
fn labelled(code: &Code<Inst>, kept: &[Label]) -> Vec<bool> {
    let mut labelled = vec![false; code.insts().len() + 1];
    let reached = code
        .insts()
        .iter()
        .filter_map(|inst| inst.target())
        .chain(kept.iter().copied());
    for label in reached {
        if let Some(position) = code.position(label) {
            labelled[position] = true;
        }
    }
    labelled
}

/// Drop the instruction at `at`, keeping `labelled` beside the code: the
/// labels after it move back by one.
fn remove(code: &mut Code<Inst>, labelled: &mut Vec<bool>, at: usize) {
    code.remove(at);
    let moved = labelled.remove(at + 1);
    labelled[at] |= moved;
}

fn drop_redundant(code: &mut Code<Inst>, kept: &[Label]) -> bool {
    let mut changed = false;
    let mut at = 0;
    let mut labels = labelled(code, kept);
    let labelled_at = |labels: &Vec<bool>, at: usize| labels[at];
    while at < code.insts().len() {
        let inst = code.insts()[at];
        // A jump to the next instruction.
        if let Some(target) = inst.target()
            && !matches!(inst, Inst::Call { .. } | Inst::Adr { .. })
            && code.position(target) == Some(at + 1)
        {
            remove(code, &mut labels, at);
            changed = true;
            continue;
        }
        // A conditional jump over one unconditional jump.
        if inst.branches()
            && let Some(Inst::Jump { target: other }) = code.insts().get(at + 1).copied()
            && code.position(inst.target().expect("a branch")) == Some(at + 2)
            && !labelled_at(&labels, at + 1)
            && let Some(inverted) = inst.inverted(other)
        {
            code.insts_mut()[at] = inverted;
            remove(code, &mut labels, at + 1);
            changed = true;
            continue;
        }
        // What follows a jump or a return, up to a label, is never reached.
        if inst.ends_flow() && at + 1 < code.insts().len() && !labelled_at(&labels, at + 1) {
            remove(code, &mut labels, at + 1);
            changed = true;
            continue;
        }
        at += 1;
    }
    changed
}
