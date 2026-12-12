//! Jump threading over the jumps that lowering writes.
//!
//! A jump to a jump becomes a jump to the second jump's target. A jump to
//! the next instruction is removed. A conditional jump over one other jump
//! becomes that jump with the condition inverted. A jump to a return becomes
//! the return.

use crate::machine::{Inst, Label};
use faun_machine::targets::code::Code;

/// Keeps every label in `kept`, such as where each function starts.
pub(crate) fn thread(code: &mut Code<Inst>, kept: &[Label]) {
    // Each round drops an instruction or stops. A run that replaces a jump
    // leaves the original run unreachable.
    loop {
        while retarget(code) | drop_redundant(code, kept) {}
        if !copy_short_runs(code, kept) {
            break;
        }
    }
}

/// The limit does not count the jump or return that ends the run.
const COPIED: usize = 8;

/// Copying a run over the only jump that reaches it removes one jump from
/// the path.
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
            if reached[start] != 1 || start == 0 || !code.insts()[start - 1].has_no_fallthrough() {
                return None;
            }
            short_run(code, start, &reached).map(|run| (at, run))
        })
        .collect();
    let copied = !runs.is_empty();
    code.replace_all(runs);
    copied
}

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
            // A PC-relative literal or address moves with the run, which the
            // encoding allows for. A call stays in its own place.
            Inst::Call { .. } => return None,
            _ => run.push(*inst),
        }
    }
    None
}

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
        if let Some(target) = inst.target()
            && !matches!(inst, Inst::Call { .. } | Inst::Adr { .. })
            && code.position(target) == Some(at + 1)
        {
            remove(code, &mut labels, at);
            changed = true;
            continue;
        }
        if inst.is_conditional_jump()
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
        // Code after a jump or a return, up to a label, is unreachable.
        if inst.has_no_fallthrough() && at + 1 < code.insts().len() && !labelled_at(&labels, at + 1)
        {
            remove(code, &mut labels, at + 1);
            changed = true;
            continue;
        }
        at += 1;
    }
    changed
}
