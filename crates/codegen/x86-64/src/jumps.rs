//! Jump threading for code as lowering writes it.
//!
//! Lowering writes each structured branch without knowing its neighbours, so
//! an arm may jump to the next instruction or to another jump. `thread`
//! retargets jumps to jumps, drops jumps to the next instruction and code
//! nothing reaches, and inverts a conditional jump over one other jump.
//! An edge's copies are a few moves and a jump; such a run that one jump
//! reaches, and nothing falls into, replaces that jump without adding code.
//! Nothing a jump or call lands on is dropped, nor anything before the first
//! jump or return, so the entry stays the first instruction.

use rustc_hash::FxHashSet as HashSet;

use super::machine::{Alu, Condition, Inst, Reg};
use faun_machine::targets::code::{Code, Label};

/// The most instructions a jump is replaced by, not counting the jump or
/// return that ends them.
const COPIED: usize = 24;

pub(crate) fn thread(code: &mut Code<Inst>) {
    // Each round drops an instruction or stops, so this ends: a run that
    // takes a jump's place leaves the run it was copied from unreachable.
    loop {
        let incoming = simplify(code);
        if !(copy_short_runs(code, &incoming) | copy_returns(code)) {
            break;
        }
    }
    // Dropping a branch leaves only a jump or two to fold and nothing to
    // copy, because each copied run is already in place.
    if drop_repeated_compares(code) {
        simplify(code);
    }
}

/// The most instructions before a return that are copied, however many
/// jumps reach it: `pop rbp` is no longer than the jump it saves.
const RETURN_COPIED: usize = 1;

/// Every path out of a function's arms jumps to its one return, so a copy
/// saves a jump on each path for an instruction or two of code. A copy
/// holds no jump, so each round leaves one jump fewer.
fn copy_returns(code: &mut Code<Inst>) -> bool {
    let landed = landed_on(code);
    let runs: Vec<(usize, Vec<Inst>)> = (0..code.insts().len())
        .filter_map(|at| {
            let Inst::Jump {
                condition: None,
                target,
            } = code.insts()[at]
            else {
                return None;
            };
            Some((at, return_run(code, target, &landed)?))
        })
        .collect();
    let copied = !runs.is_empty();
    code.replace_all(runs);
    copied
}

fn return_run(code: &Code<Inst>, label: Label, landed: &[u8]) -> Option<Vec<Inst>> {
    let start = code.position(label)?;
    for (at, inst) in code
        .insts()
        .get(start..)?
        .iter()
        .enumerate()
        .take(RETURN_COPIED + 1)
    {
        if at > 0 && landed[start + at] != 0 {
            return None;
        }
        match *inst {
            Inst::Return => {
                return Some(code.insts()[start..=start + at].to_vec());
            }
            Inst::Jump { .. } | Inst::Call { .. } | Inst::CallRegister { .. } => return None,
            _ => {}
        }
    }
    None
}

/// Moving only a run that one jump reaches, and nothing falls into, leaves
/// the original unreachable, so no code grows.
fn copy_short_runs(code: &mut Code<Inst>, incoming: &[u8]) -> bool {
    // All runs are chosen over the unchanged code, so a moved run is never
    // moved again. A run copied whole keeps the jump it ended with, which
    // still lands where it did.
    let runs: Vec<(usize, Vec<Inst>)> = (0..code.insts().len())
        .filter_map(|at| {
            let Inst::Jump {
                condition: None,
                target,
            } = code.insts()[at]
            else {
                return None;
            };
            let start = code.position(target)?;
            if incoming[start] != 1 || has_fallthrough_into(code, start) {
                return None;
            }
            short_run(code, start, incoming).map(|run| (at, run))
        })
        .collect();
    let copied = !runs.is_empty();
    code.replace_all(runs);
    copied
}

fn has_fallthrough_into(code: &Code<Inst>, at: usize) -> bool {
    at > 0
        && !matches!(
            code.insts()[at - 1],
            Inst::Jump {
                condition: None,
                ..
            } | Inst::Return
        )
}

fn short_run(code: &Code<Inst>, start: usize, landed: &[u8]) -> Option<Vec<Inst>> {
    for (at, inst) in code
        .insts()
        .get(start..)?
        .iter()
        .enumerate()
        .take(COPIED + 1)
    {
        if at > 0 && landed[start + at] != 0 {
            return None;
        }
        match *inst {
            Inst::Jump {
                condition: None,
                target,
            } => {
                if code.position(target) == Some(start) {
                    return None;
                }
                return (at > 0).then(|| code.insts()[start..=start + at].to_vec());
            }
            Inst::Return => {
                return (at > 0).then(|| code.insts()[start..=start + at].to_vec());
            }
            _ => {}
        }
    }
    None
}

/// Count the incoming jumps and calls at their final positions. Keep only
/// changed jumps until the scan ends so every chain sees the same code.
fn simplify(code: &mut Code<Inst>) -> Vec<u8> {
    loop {
        let mut incoming = vec![0u8; code.insts().len() + 1];
        let mut landed = vec![None; code.labels().len()];
        let mut changes = Vec::new();
        for (at, inst) in code.insts().iter().enumerate() {
            let target = match *inst {
                Inst::Jump { condition, target } => {
                    let end = follow_jumps(code, target, &mut landed);
                    if end != target {
                        changes.push((
                            at,
                            Inst::Jump {
                                condition,
                                target: end,
                            },
                        ));
                    }
                    end
                }
                Inst::Call { target } => target,
                _ => continue,
            };
            if let Some(position) = code.position(target) {
                // Only zero, one and many are distinct.
                incoming[position] = incoming[position].saturating_add(1);
            }
        }
        let moved = !changes.is_empty();
        for (at, jump) in changes {
            code.insts_mut()[at] = jump;
        }
        if !drop_redundant(code, &incoming) && !moved {
            return incoming;
        }
    }
}

/// Labels passed on a chain that ends are cached in `landed`, so a chain
/// that many jumps land in is followed once rather than once for each.
fn follow_jumps(code: &Code<Inst>, mut label: Label, landed: &mut [Option<Label>]) -> Label {
    let mut seen = Vec::new();
    let mut passed = HashSet::default();
    let mut ended = true;
    while let Some(at) = code.position(label)
        && let Some(&Inst::Jump {
            condition: None,
            target,
        }) = code.insts().get(at)
    {
        if let Some(end) = landed[label.index()] {
            label = end;
            break;
        }
        if passed.contains(&target.index()) {
            ended = false;
            break;
        }
        passed.insert(label.index());
        seen.push(label);
        label = target;
    }
    if ended {
        for passed in seen {
            landed[passed.index()] = Some(label);
        }
    }
    label
}

fn drop_redundant(code: &mut Code<Inst>, labelled: &[u8]) -> bool {
    let count = code.insts().len();
    let mut kept = vec![true; count];
    let mut reached = true;
    for at in 0..count {
        reached |= labelled[at] != 0;
        if !reached {
            kept[at] = false;
            continue;
        }
        match code.insts()[at] {
            Inst::Jump { condition, target } => {
                if code.position(target) == Some(at + 1) {
                    kept[at] = false;
                } else if let Some(condition) = condition
                    && let Some(&Inst::Jump {
                        condition: None,
                        target: over,
                    }) = code.insts().get(at + 1)
                    && labelled[at + 1] == 0
                    && code.position(target) == Some(at + 2)
                {
                    code.insts_mut()[at] = Inst::Jump {
                        condition: Some(condition.inverse()),
                        target: over,
                    };
                    kept[at + 1] = false;
                }
                reached = condition.is_some();
            }
            Inst::Return => reached = false,
            _ => {}
        }
    }
    let dropped = kept.iter().any(|&keep| !keep);
    if dropped {
        code.keep(&kept);
    }
    dropped
}

struct Comparison {
    instruction: Inst,
    untaken: Vec<Condition>,
}

impl Comparison {
    const fn new(instruction: Inst) -> Self {
        Self {
            instruction,
            untaken: Vec::new(),
        }
    }

    fn record_jump(&mut self, condition: Condition) -> bool {
        if self.untaken.contains(&condition) {
            return false;
        }
        self.untaken.push(condition);
        true
    }
}

struct Registers {
    left: Reg,
    right: Option<Reg>,
}

/// Two shifts by one distance each test whether it is under the word size,
/// and the two tests are written one after the other, with the first
/// branch between them.
fn drop_repeated_compares(code: &mut Code<Inst>) -> bool {
    let labelled = landed_on(code);
    let mut kept = vec![true; code.insts().len()];
    let mut flags = None::<Comparison>;
    for (at, &inst) in code.insts().iter().enumerate() {
        if labelled[at] != 0 {
            flags = None;
        }
        if compared_registers(inst).is_some() {
            match &flags {
                Some(comparison) if comparison.instruction == inst => kept[at] = false,
                _ => flags = Some(Comparison::new(inst)),
            }
            continue;
        }
        let Some(comparison) = &mut flags else {
            continue;
        };
        match inst {
            Inst::Jump {
                condition: Some(condition),
                ..
            } => {
                kept[at] = comparison.record_jump(condition);
            }
            _ => match quiet_write(inst) {
                Quiet::Nothing => {}
                Quiet::Writes(reg) if !has_operand(comparison.instruction, reg) => {}
                Quiet::Writes(_) | Quiet::Loud => flags = None,
            },
        }
    }
    let dropped = kept.iter().any(|&keep| !keep);
    if dropped {
        code.keep(&kept);
    }
    dropped
}

const fn compared_registers(inst: Inst) -> Option<Registers> {
    match inst {
        Inst::Alu {
            op: Alu::Compare | Alu::Test,
            dst,
            src,
            ..
        } => Some(Registers {
            left: dst,
            right: Some(src),
        }),
        Inst::AluImmediate {
            op: Alu::Compare | Alu::Test,
            dst,
            ..
        } => Some(Registers {
            left: dst,
            right: None,
        }),
        _ => None,
    }
}

fn has_operand(inst: Inst, reg: Reg) -> bool {
    compared_registers(inst)
        .is_some_and(|Registers { left, right }| left == reg || right == Some(reg))
}

/// What an instruction writes when it leaves the flags and control flow
/// alone.
enum Quiet {
    /// Memory only, or nothing.
    Nothing,
    Writes(Reg),
    /// It may change the flags or transfer control.
    Loud,
}

const fn quiet_write(inst: Inst) -> Quiet {
    match inst {
        Inst::Store { .. }
        | Inst::StoreIndexed { .. }
        | Inst::StoreImmediate { .. }
        | Inst::StoreFrame { .. }
        | Inst::PushImmediate(_)
        | Inst::PushRegister { .. } => Quiet::Nothing,
        Inst::Move { dst, .. }
        | Inst::Pop { dst }
        | Inst::MoveImmediate32 { dst, .. }
        | Inst::MoveSignExtendedImmediate32 { dst, .. }
        | Inst::MoveImmediate64 { dst, .. }
        | Inst::Load { dst, .. }
        | Inst::LoadIndexed { dst, .. }
        | Inst::LoadFrame { dst, .. }
        | Inst::LoadStack { dst, .. }
        | Inst::LoadStackNarrow { dst, .. }
        | Inst::SetIf { dst, .. }
        | Inst::LoadDataAddress { dst, .. }
        | Inst::Scale { dst, .. }
        | Inst::Add3 { dst, .. } => Quiet::Writes(dst),
        _ => Quiet::Loud,
    }
}

/// A label that nothing names any more marks only where something used to
/// land, so positions come from the jumps and calls.
fn landed_on(code: &Code<Inst>) -> Vec<u8> {
    let mut labelled = vec![0; code.insts().len() + 1];
    for inst in code.insts() {
        if let Inst::Jump { target, .. } | Inst::Call { target } = *inst
            && let Some(position) = code.position(target)
        {
            labelled[position] = 1;
        }
    }
    labelled
}

#[cfg(test)]
mod tests {
    use super::*;

    fn jump(condition: Option<Condition>, target: Label) -> Inst {
        Inst::Jump { condition, target }
    }

    #[test]
    fn threads_jump_through_jump() {
        let mut code = Code::default();
        let (first, second) = (code.label(), code.label());
        code.push(jump(Some(Condition::Equal), first));
        code.push(Inst::Return);
        code.bind(first);
        code.push(jump(None, second));
        code.push(Inst::XorSelf { dst: Reg::Rax });
        code.bind(second);
        code.push(Inst::Return);
        thread(&mut code);
        assert_eq!(
            code.insts(),
            [
                jump(Some(Condition::Equal), second),
                Inst::Return,
                Inst::Return
            ]
        );
        assert_eq!(code.position(second), Some(2));
    }

    #[test]
    fn incoming_counts_calls_and_jumps_to_the_same_position() {
        let mut code = Code::default();
        let (callee, alias) = (code.label(), code.label());
        code.push(Inst::Call { target: callee });
        code.push(jump(Some(Condition::Equal), alias));
        code.push(Inst::Return);
        code.bind(callee);
        code.bind(alias);
        code.push(Inst::Return);
        let incoming = simplify(&mut code);
        assert_eq!(incoming[3], 2);
    }

    #[test]
    fn many_calls_cannot_wrap_to_a_single_incoming_edge() {
        let mut code = Code::default();
        let callee = code.label();
        for _ in 0..257 {
            code.push(Inst::Call { target: callee });
        }
        code.bind(callee);
        code.push(Inst::Return);
        let incoming = simplify(&mut code);
        assert!(incoming[257] > 1);
    }

    #[test]
    fn removes_jump_to_next_instruction() {
        let mut code = Code::default();
        let next = code.label();
        code.push(jump(None, next));
        code.bind(next);
        code.push(Inst::Return);
        thread(&mut code);
        assert_eq!(code.insts(), [Inst::Return]);
    }

    #[test]
    fn short_run_with_one_jump_replaces_it() {
        let mut code = Code::default();
        let (other, run, away) = (code.label(), code.label(), code.label());
        let moved = Inst::Move {
            dst: Reg::Rax,
            src: Reg::Rcx,
            width: crate::machine::RegisterWidth::Word,
        };
        code.push(jump(Some(Condition::Equal), other));
        code.push(Inst::XorSelf { dst: Reg::Rdi });
        code.push(jump(None, run));
        code.bind(other);
        code.push(Inst::XorSelf { dst: Reg::Rdx });
        code.push(Inst::Return);
        code.bind(run);
        code.push(moved);
        code.push(jump(None, away));
        code.push(Inst::XorSelf { dst: Reg::Rsi });
        code.bind(away);
        code.push(Inst::Return);
        thread(&mut code);
        assert_eq!(
            code.insts(),
            [
                jump(Some(Condition::Equal), other),
                Inst::XorSelf { dst: Reg::Rdi },
                moved,
                Inst::Return,
                Inst::XorSelf { dst: Reg::Rdx },
                Inst::Return
            ]
        );
    }

    #[test]
    fn run_is_copied_unless_jumped_into() {
        for landed in [false, true] {
            let mut code = Code::default();
            let (other, run, middle) = (code.label(), code.label(), code.label());
            code.push(jump(Some(Condition::Equal), other));
            code.push(Inst::XorSelf { dst: Reg::Rdi });
            code.push(jump(None, run));
            code.bind(other);
            if landed {
                code.push(jump(Some(Condition::Below), middle));
            }
            code.push(Inst::Return);
            code.bind(run);
            code.push(Inst::PushImmediate(1));
            code.push(Inst::Pop { dst: Reg::Rax });
            code.bind(middle);
            code.push(Inst::XorSelf { dst: Reg::Rdx });
            code.push(Inst::Return);
            thread(&mut code);
            let copied = code.insts()[2] == Inst::PushImmediate(1);
            assert_eq!(copied, !landed, "landed in the middle: {landed}");
        }
    }

    #[test]
    fn short_run_with_two_jumps_stays() {
        let mut code = Code::default();
        let run = code.label();
        let moved = Inst::Move {
            dst: Reg::Rax,
            src: Reg::Rcx,
            width: crate::machine::RegisterWidth::Word,
        };
        code.push(jump(Some(Condition::Equal), run));
        code.push(jump(None, run));
        code.bind(run);
        code.push(moved);
        code.push(Inst::Return);
        thread(&mut code);
        assert_eq!(code.insts(), [moved, Inst::Return]);
    }

    #[test]
    fn jump_to_return_becomes_return() {
        for kept in [0, 1, 2] {
            let mut code = Code::default();
            let (other, out) = (code.label(), code.label());
            code.push(jump(Some(Condition::Equal), other));
            code.push(Inst::XorSelf { dst: Reg::Rdi });
            code.push(jump(None, out));
            code.bind(other);
            code.push(Inst::XorSelf { dst: Reg::Rdx });
            code.push(jump(None, out));
            code.push(Inst::XorSelf { dst: Reg::Rsi });
            code.bind(out);
            for _ in 0..kept {
                code.push(Inst::Pop { dst: Reg::Rbp });
            }
            code.push(Inst::Return);
            thread(&mut code);
            let jumps = code
                .insts()
                .iter()
                .filter(|inst| {
                    matches!(
                        inst,
                        Inst::Jump {
                            condition: None,
                            ..
                        }
                    )
                })
                .count();
            assert_eq!(
                jumps,
                usize::from(kept > RETURN_COPIED),
                "{kept} before the return"
            );
        }
    }

    #[test]
    fn drops_repeated_comparison() {
        for written in [Reg::Rcx, Reg::Rax] {
            let mut code = Code::default();
            let away = code.label();
            let compare = Inst::AluImmediate {
                op: Alu::Compare,
                dst: Reg::Rax,
                immediate: 64,
                bits: 32,
            };
            code.push(compare);
            code.push(Inst::SetIf {
                condition: Condition::Below,
                dst: written,
            });
            code.push(jump(Some(Condition::NotBelow), away));
            code.push(compare);
            code.push(jump(Some(Condition::NotBelow), away));
            code.push(Inst::XorSelf { dst: Reg::Rdx });
            code.bind(away);
            code.push(Inst::Return);
            thread(&mut code);
            let kept = if written == Reg::Rax { 7 } else { 5 };
            assert_eq!(code.insts().len(), kept, "{written:?} written between");
        }
    }

    #[test]
    fn inverts_branch_over_jump() {
        let mut code = Code::default();
        let (over, away) = (code.label(), code.label());
        code.push(jump(Some(Condition::Below), over));
        code.push(jump(None, away));
        code.bind(over);
        code.push(Inst::XorSelf { dst: Reg::Rax });
        code.bind(away);
        code.push(Inst::Return);
        thread(&mut code);
        assert_eq!(
            code.insts(),
            [
                jump(Some(Condition::NotBelow), away),
                Inst::XorSelf { dst: Reg::Rax },
                Inst::Return
            ]
        );
    }
}
