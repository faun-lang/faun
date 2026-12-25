//! Rewrites jumps and compares once a program's instructions are all written.
//!
//! [`finish`] runs the shared jump pass, copies a loop's test to the jumps that
//! lead to it, and removes a compare if the flags already hold its result. Then
//! [`crate::vector_loops`] schedules the loops over vectors.

use std::ops::Range;

use super::machine::{Alu, Condition, Inst};
use faun_machine::targets::code::{Code, Label};
use faun_machine::targets::jumps::{landings, thread, tidy};

pub(crate) fn finish(code: &mut Code<Inst>) {
    thread(code, &[]);
    let copied = copy_loop_tests(code);
    let dropped = drop_repeated_compares(code);
    if copied || dropped {
        tidy(code, &[]);
    }
    crate::vector_loops::schedule(code);
}

/// Replaces a jump to the test of a loop with the test itself, so that each
/// iteration has one jump and not two:
///
/// ```text
/// body: ...               body: ...
///       jump test               compare
///       ...                     if below body
/// test: compare                 jump out
///       if below body           ...
///       jump out          test: ...
/// ```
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

/// Finds the test at `label`, for a jump at `at`. The range ends with the jump
/// out of the loop. Without that jump, a copy would continue into whatever code
/// follows it.
fn loop_test(code: &Code<Inst>, label: Label, at: usize) -> Option<Range<usize>> {
    let start = code.position(label)?;
    let insts = code.insts();
    let test = *insts.get(start)?;
    if !is_register_compare(test) && !matches!(test, Inst::CompareMemory { .. }) {
        return None;
    }
    let Inst::Jump {
        condition: Some(_),
        target,
    } = *insts.get(start + 1)?
    else {
        return None;
    };
    // A jump before the body runs only once, as the loop starts. A loop whose
    // test comes before its body is left as it is.
    if code.position(target)? >= start.min(at) {
        return None;
    }
    let mut exit = start + 2;
    // A loop can move its result to another register as it ends.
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

/// The comparison that set the flags.
struct Comparison {
    instruction: Inst,
    /// Conditions that do not hold, because the code would have jumped.
    untaken: Vec<Condition>,
}

impl Comparison {
    const fn new(instruction: Inst) -> Self {
        Self {
            instruction,
            untaken: Vec::new(),
        }
    }

    /// Returns whether the jump is needed. A second one on the same condition
    /// is never taken.
    fn record_jump(&mut self, condition: Condition) -> bool {
        if self.untaken.contains(&condition) {
            return false;
        }
        self.untaken.push(condition);
        true
    }

    /// Whether the flags still describe the compared registers after `inst`.
    fn holds_after(&self, inst: Inst) -> bool {
        let effects = inst.effects();
        let compared = self.instruction.effects().reads;
        !effects.changes_flags && !effects.writes.intersects(compared)
    }

    /// Returns how this comparison makes `inst` unnecessary, or `None` if it
    /// doesn't. `tested` is the condition of the jump after `inst`.
    ///
    /// Say that `a` was compared with `b`, and was not above it. Then `b` is
    /// above `a` unless the two are equal or one is a NaN, and the flags are
    /// `Equal` in both of those cases. So a comparison of `b` with `a` is
    /// unnecessary if the jump tests `NotEqual` in place of `Above`.
    ///
    /// Lowering writes a float comparison for each jump, so nothing after that
    /// jump reads the flags of the comparison removed here.
    fn repeats(&self, inst: Inst, tested: Option<Condition>) -> Option<Repeat> {
        if self.instruction == inst {
            return Some(Repeat::Same);
        }
        let Inst::FloatCompare { left, right, bits } = inst else {
            return None;
        };
        let reversed = Inst::FloatCompare {
            left: right,
            right: left,
            bits,
        };
        if self.instruction != reversed || !self.untaken.contains(&Condition::Above) {
            return None;
        }
        match tested? {
            Condition::Above => Some(Repeat::Reversed(Condition::NotEqual)),
            Condition::NotAbove => Some(Repeat::Reversed(Condition::Equal)),
            _ => None,
        }
    }
}

enum Repeat {
    Same,
    /// The next jump has to test this condition instead.
    Reversed(Condition),
}

/// Removes a comparison if the flags already hold its result. For example, two
/// shifts by the same count each compare it with 64, with only the jump of the
/// first between them. A test of `a < b` on floats compares them once each way.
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
        match inst {
            _ if is_register_compare(inst) => {
                // A jump that others land on is needed as it is.
                let next = insts.get_mut(at + 1).filter(|_| labelled[at + 1] == 0);
                let tested = next.and_then(tested_condition);
                let repeat = flags
                    .as_ref()
                    .and_then(|held| held.repeats(inst, tested.as_deref().copied()));
                kept[at] = repeat.is_none();
                match (repeat, tested) {
                    (Some(Repeat::Reversed(condition)), Some(tested)) => *tested = condition,
                    (Some(_), _) => {}
                    (None, _) => flags = Some(Comparison::new(inst)),
                }
            }
            Inst::Jump {
                condition: Some(condition),
                ..
            } => {
                if let Some(held) = &mut flags {
                    kept[at] = held.record_jump(condition);
                }
            }
            _ => flags = flags.filter(|held| held.holds_after(inst)),
        }
    }
    let dropped = kept.iter().any(|&keep| !keep);
    if dropped {
        code.keep(&kept);
    }
    dropped
}

/// The condition that a jump tests.
const fn tested_condition(jump: &mut Inst) -> Option<&mut Condition> {
    match jump {
        Inst::Jump { condition, .. } => condition.as_mut(),
        _ => None,
    }
}

/// Whether `inst` compares a register with a register or a constant.
const fn is_register_compare(inst: Inst) -> bool {
    matches!(
        inst,
        Inst::Alu {
            op: Alu::Compare | Alu::Test,
            ..
        } | Inst::AluImmediate {
            op: Alu::Compare,
            ..
        } | Inst::FloatCompare { .. }
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::{Against, FrameSlot, Memory, MemoryWidth, Reg, RegisterWidth};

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

    #[derive(Clone, Copy)]
    enum Part {
        Body,
        /// A jump to the test.
        Jump,
        Test,
    }

    /// Whether the jump of a loop with these `parts`, in order, is replaced by
    /// a copy of the loop's test. The test is `compare`, a jump to the body,
    /// `after` and a jump out of the loop.
    fn copies(parts: [Part; 3], compare: Inst, after: Option<Inst>) -> bool {
        let mut code = Code::default();
        let [body, test, exit] = [(); 3].map(|()| code.label());
        for part in parts {
            match part {
                Part::Body => {
                    code.bind(body);
                    code.push(Inst::XorSelf { dst: Reg::Rcx });
                }
                Part::Jump => code.push(jump(None, test)),
                Part::Test => {
                    code.bind(test);
                    code.push(compare);
                    code.push(jump(Some(Condition::Below), body));
                    if let Some(inst) = after {
                        code.push(inst);
                    }
                    code.push(jump(None, exit));
                }
            }
        }
        code.bind(exit);
        code.push(Inst::Return);
        copy_loop_tests(&mut code)
    }

    #[test]
    fn copies_a_loop_test_to_a_jump_only_after_the_body() {
        use Part::{Body, Jump, Test};
        let compare = Inst::CompareMemory {
            width: MemoryWidth::Word,
            memory: Memory::Frame(FrameSlot::at(0)),
            against: Against::Immediate(1),
        };
        let result = Inst::Move {
            dst: Reg::Rax,
            src: Reg::Rcx,
            width: RegisterWidth::Word,
        };
        let loops = [Body, Jump, Test];
        assert!(copies(loops, compare, None));
        assert!(copies(loops, compare, Some(result)));
        let other = Inst::Increment { dst: Reg::Rax };
        assert!(!copies(loops, compare, Some(other)));
        assert!(!copies(loops, other, None));
        assert!(!copies([Jump, Body, Test], compare, None));
        assert!(!copies([Test, Body, Jump], compare, None));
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

    #[test]
    fn keeps_a_reversed_comparison_whose_jump_is_jumped_to() {
        let mut code = Code::default();
        let [away, last] = [(); 2].map(|()| code.label());
        let compare = |left, right| Inst::FloatCompare {
            left,
            right,
            bits: 64,
        };
        code.push(jump(Some(Condition::Equal), last));
        code.push(compare(Reg::Xmm1, Reg::Xmm2));
        code.push(jump(Some(Condition::Above), away));
        code.push(compare(Reg::Xmm2, Reg::Xmm1));
        code.bind(last);
        code.push(jump(Some(Condition::Above), away));
        code.bind(away);
        code.push(Inst::Return);
        assert!(!drop_repeated_compares(&mut code));
    }

    /// Writes a comparison of two floats, a jump on `first`, `between`, the
    /// comparison the other way round and a jump on `last`. If the second
    /// comparison is dropped, returns the condition of the last jump. If
    /// `lands`, the first jump goes to `between`.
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
        // The first float is above the second, or could be.
        assert_eq!(reversed([NotAbove, Above], other, false), None);
        assert_eq!(reversed([Above; 2], other, true), None);
        // The flags change.
        let zero = Inst::XorSelf { dst: Reg::Rax };
        assert_eq!(reversed([Above; 2], zero, false), None);
        // An operand changes.
        assert_eq!(reversed([Above; 2], copy(Reg::Xmm1), false), None);
        assert_eq!(reversed([Above; 2], copy(Reg::Xmm2), false), None);
        assert_eq!(reversed([Above, Below], other, false), None);
    }
}
