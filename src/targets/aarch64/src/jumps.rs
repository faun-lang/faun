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

/// One walk marks what to drop, so that each label moves once. A label on an
/// instruction dropped is one on the next instruction kept.
fn drop_redundant(code: &mut Code<Inst>, kept: &[Label]) -> bool {
    let labelled = labelled(code, kept);
    let count = code.insts().len();
    let mut retained = vec![true; count];
    let mut at = 0;
    while at < count {
        // Everything between `at` and `next` is dropped.
        let mut next = at + 1;
        let mut landed = labelled[next];
        loop {
            let inst = code.insts()[at];
            let target = inst
                .target()
                .filter(|_| !matches!(inst, Inst::Call { .. } | Inst::Adr { .. }))
                .and_then(|target| code.position(target));
            if target.is_some_and(|target| at < target && target <= next) {
                retained[at] = false;
                break;
            }
            let Some(&following) = code.insts().get(next).filter(|_| !landed) else {
                break;
            };
            if inst.is_conditional_jump()
                && let Inst::Jump { target: other } = following
                && target == Some(next + 1)
                && let Some(inverted) = inst.inverted(other)
            {
                code.insts_mut()[at] = inverted;
            } else if !inst.has_no_fallthrough() {
                break;
            }
            // Code after a jump or a return, up to a label, is unreachable.
            retained[next] = false;
            next += 1;
            landed = labelled[next];
        }
        at = next;
    }
    code.keep(&retained);
    retained.contains(&false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::Cond;

    fn branch(target: Label) -> Inst {
        Inst::JumpIf {
            cond: Cond::Eq,
            target,
        }
    }

    /// A branch over a jump becomes the jump once what neither reaches is
    /// dropped, and the labels bound there move to what follows.
    #[test]
    fn drops_a_jump_past_what_nothing_reaches() {
        let mut code = Code::default();
        let [near, past, far] = [(); 3].map(|()| code.label());
        code.push(branch(near));
        code.push(Inst::Jump { target: far });
        code.bind(near);
        code.push(Inst::Jump { target: past });
        code.push(Inst::Return);
        code.bind(past);
        code.push(Inst::Return);
        code.bind(far);
        code.push(Inst::Return);
        assert!(drop_redundant(&mut code, &[]));
        let inverted = branch(near).inverted(far).unwrap();
        assert_eq!(code.insts(), [inverted, Inst::Return, Inst::Return]);
        let positions = [near, past, far].map(|label| code.position(label));
        assert_eq!(positions, [Some(1), Some(1), Some(2)]);
    }

    #[test]
    fn keeps_what_a_label_reaches_after_a_jump() {
        let mut code = Code::default();
        let [start, kept, end] = [(); 3].map(|()| code.label());
        code.bind(start);
        code.push(branch(end));
        code.bind(kept);
        code.push(Inst::Jump { target: start });
        code.bind(end);
        code.push(Inst::Return);
        let before = code.clone();
        assert!(!drop_redundant(&mut code, &[start, kept]));
        assert_eq!(code, before);
    }
}
