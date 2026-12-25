//! What an x86-64 program can still save once its jumps are tidy.
//!
//! [`finish`] takes out needless jumps as every target does. Here a loop's
//! test is then copied to each jump that leads to it, and a compare whose
//! answer the flags still hold is dropped. Last, [`crate::vector_loops`]
//! schedules the loops over vectors.

use std::ops::Range;

use super::machine::{Alu, Condition, Inst, Reg};
use faun_machine::targets::code::{Code, Label};
use faun_machine::targets::jumps::{landings, thread, tidy};

pub(crate) fn finish(code: &mut Code<Inst>) {
    thread(code, &[]);
    if copy_loop_tests(code) | drop_repeated_compares(code) {
        tidy(code, &[]);
    }
    crate::vector_loops::schedule(code);
}

// Several arms can jump to a common loop test. Copy it once per edge so
// the next iteration needs just the conditional branch. The exit must
// transfer control too, since the copy has a different successor.
fn copy_loop_tests(code: &mut Code<Inst>) -> bool {
    let mut runs = Vec::new();
    for (at, &inst) in code.insts().iter().enumerate() {
        let Inst::Jump {
            condition: None,
            target,
        } = inst
        else {
            continue;
        };
        if let Some(run) = loop_test(code, target, at) {
            runs.push((at, run));
        }
    }
    code.copy_runs(&runs);
    !runs.is_empty()
}

fn loop_test(code: &Code<Inst>, label: Label, at: usize) -> Option<Range<usize>> {
    let start = code.position(label)?;
    let insts = code.insts();
    let test = *insts.get(start)?;
    if !matches!(test, Inst::CompareMemory { .. }) {
        compared_registers(test)?;
    }
    let Inst::Jump {
        condition: Some(_),
        target,
    } = *insts.get(start + 1)?
    else {
        return None;
    };
    if code.position(target)? >= start.min(at) {
        return None;
    }
    let mut exit = start + 2;
    if matches!(insts.get(exit), Some(Inst::Move { .. })) {
        exit += 1;
    }
    let Inst::Jump {
        condition: None, ..
    } = insts.get(exit)?
    else {
        return None;
    };
    Some(start..exit + 1)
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

    /// Whether the flags answer the compare `inst` too, with `next`, which
    /// reads it, changed where they say it another way.
    ///
    /// Where the first of two floats is not above the second, the second is
    /// above the first unless the two are equal or unordered, which the flags
    /// both call equal.
    fn answers(&self, inst: Inst, next: Option<&mut Inst>) -> bool {
        if self.instruction == inst {
            return true;
        }
        let Inst::FloatCompare { left, right, bits } = inst else {
            return false;
        };
        let (left, right) = (right, left);
        self.instruction == Inst::FloatCompare { left, right, bits }
            && self.untaken.contains(&Condition::Above)
            && next.is_some_and(test_equal)
    }
}

struct Registers {
    left: Reg,
    right: Option<Reg>,
}

/// Two shifts by one distance each test whether it is under the word size,
/// and the two tests are written one after the other, with the first
/// branch between them. The test that one float is below another is two
/// compares, one each way, and the flags of the first answer both.
fn drop_repeated_compares(code: &mut Code<Inst>) -> bool {
    let labelled = landings(code, &[]);
    let mut kept = vec![true; code.insts().len()];
    let mut flags = None::<Comparison>;
    let insts = code.insts_mut();
    for at in 0..insts.len() {
        let inst = insts[at];
        if labelled[at] != 0 {
            flags = None;
        }
        if compared_registers(inst).is_some() {
            let next = insts.get_mut(at + 1).filter(|_| labelled[at + 1] == 0);
            match &flags {
                Some(comparison) if comparison.answers(inst, next) => kept[at] = false,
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
        Inst::FloatCompare { left, right, .. } => Some(Registers {
            left,
            right: Some(right),
        }),
        _ => None,
    }
}

/// Make a jump where floats are above, or are not, one where they are not
/// equal, or are.
const fn test_equal(inst: &mut Inst) -> bool {
    let Inst::Jump {
        condition: Some(condition),
        ..
    } = inst
    else {
        return false;
    };
    *condition = match condition {
        Condition::Above => Condition::NotEqual,
        Condition::NotAbove => Condition::Equal,
        _ => return false,
    };
    true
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
        | Inst::SetIf { dst, .. }
        | Inst::LoadDataAddress { dst, .. }
        | Inst::Scale { dst, .. }
        | Inst::Add3 { dst, .. } => Quiet::Writes(dst),
        _ => Quiet::Loud,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::RegisterWidth;

    fn jump(condition: Option<Condition>, target: Label) -> Inst {
        Inst::Jump { condition, target }
    }

    #[test]
    fn copies_a_loop_test_only_with_its_exit_jump() {
        for closed in [false, true] {
            let mut code = Code::default();
            let (head, test, exit) = (code.label(), code.label(), code.label());
            code.bind(head);
            code.push(Inst::XorSelf { dst: Reg::Rcx });
            code.push(jump(None, test));
            code.bind(test);
            let compare = Inst::AluImmediate {
                op: Alu::Compare,
                dst: Reg::Rax,
                immediate: 1,
                bits: 64,
            };
            code.push(compare);
            code.push(jump(Some(Condition::Below), head));
            if closed {
                code.push(jump(None, exit));
            }
            code.bind(exit);
            code.push(Inst::Return);
            assert_eq!(copy_loop_tests(&mut code), closed);
            if closed {
                assert_eq!(
                    &code.insts()[1..4],
                    &[
                        compare,
                        jump(Some(Condition::Below), head),
                        jump(None, exit)
                    ]
                );
                assert_eq!(code.position(exit), Some(7));
            }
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
            finish(&mut code);
            let kept = if written == Reg::Rax { 7 } else { 5 };
            assert_eq!(code.insts().len(), kept, "{written:?} written between");
        }
    }

    /// The jump on `last` after a compare of two floats the other way round
    /// from one before it, if that one's flags answer it. A jump on `first`
    /// is between them, and `between`, with a landing before it if `lands`.
    fn reversed([first, last]: [Condition; 2], between: Inst, lands: bool) -> Option<Condition> {
        let mut code = Code::default();
        let label = code.label();
        let compare = |left, right| Inst::FloatCompare {
            left,
            right,
            bits: 64,
        };
        code.push(compare(Reg::Xmm1, Reg::Xmm2));
        code.push(jump(Some(first), label));
        if lands {
            code.bind(label);
        }
        code.push(between);
        code.push(compare(Reg::Xmm2, Reg::Xmm1));
        code.push(jump(Some(last), label));
        if !lands {
            code.bind(label);
        }
        code.push(Inst::Return);
        let dropped = drop_repeated_compares(&mut code);
        let Inst::Jump {
            condition: Some(condition),
            ..
        } = code.insts()[if dropped { 3 } else { 4 }]
        else {
            unreachable!("the last jump");
        };
        dropped.then_some(condition)
    }

    #[test]
    fn floats_not_above_are_below_equal_or_unordered() {
        use Condition::{Above, Below, Equal, NotAbove, NotEqual};
        let copy = |dst| Inst::Move {
            dst,
            src: Reg::Xmm3,
            width: RegisterWidth::Word,
        };
        let other = copy(Reg::Xmm4);
        assert_eq!(reversed([Above; 2], other, false), Some(NotEqual));
        assert_eq!(reversed([Above, NotAbove], other, false), Some(Equal));
        // Above, or not known; an operand written; and a jump on a flag the
        // first compare gives another meaning.
        assert_eq!(reversed([NotAbove, Above], other, false), None);
        assert_eq!(reversed([Above; 2], other, true), None);
        assert_eq!(reversed([Above; 2], copy(Reg::Xmm1), false), None);
        assert_eq!(reversed([Above; 2], copy(Reg::Xmm2), false), None);
        assert_eq!(reversed([Above, Below], other, false), None);
    }
}
