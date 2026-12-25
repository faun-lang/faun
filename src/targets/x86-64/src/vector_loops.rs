//! Schedule a counted AVX floating-point loop after jump threading.
//! At this point we know its back edge, all register assignments and
//! whether another edge could enter after the invariant setup.

use crate::machine::{Alu, ByteVector, Inst, Memory, Packed, Reg};
use faun_machine::targets::code::Code;
use faun_machine::targets::code::Label;
use faun_machine::targets::jumps::landings;
use std::ops::Range;

pub(crate) fn schedule(code: &mut Code<Inst>) {
    let incoming = landings(code, &[]);
    let mut runs = Vec::new();
    let mut next = 0;
    let mut bodies = Vec::new();
    for end in 0..code.insts().len() {
        let Inst::Jump {
            condition: Some(condition),
            target,
        } = code.insts()[end]
        else {
            continue;
        };
        let Some((start, invariants)) = counted(code, &incoming, target, end) else {
            continue;
        };

        // Entry keeps its label and executes setup. Only this branch
        // skips it. Labels follow their instructions through reorder, so
        // with no setup to hold the label, entry must fall through.
        runs.push(next..start + invariants);
        let first = if invariants == 0 && incoming[start] > 1 {
            runs.push(start..end - 3);
            start
        } else {
            broadcasts(&mut runs, code.insts(), start + invariants..end - 3)
        };
        // Increment, compare and branch before clearing the upper halves.
        runs.extend([end - 2..end + 1, end - 3..end - 2]);
        next = end + 1;
        let target = code.label_at(first);
        bodies.push((target, end - 3));
        code.insts_mut()[end] = Inst::Jump {
            condition: Some(condition),
            target,
        };
    }
    if !runs.is_empty() {
        runs.push(next..code.insts().len());
        code.reorder(&runs);
        fold_loads(code, &bodies);
    }
}

// Moving a broadcast can expose a load immediately before the arithmetic
// that consumes it. If the result replaces the loaded right operand, no
// later instruction sees the load. No jump enters between the two.
fn fold_loads(code: &mut Code<Inst>, bodies: &[(Label, usize)]) {
    let mut kept = None;
    for &(head, end) in bodies {
        let start = code.position(head).expect("bound loop header");
        for at in start..end {
            let [
                Inst::Packed {
                    op: Packed::LoadFloats(from),
                    dst,
                    ..
                },
                Inst::Packed {
                    op: Packed::Float(float, left),
                    dst: out,
                    src,
                },
                ..,
            ] = code.insts()[at..end]
            else {
                continue;
            };
            if dst == src && dst == out && left != dst {
                kept.get_or_insert_with(|| vec![true; code.insts().len()])[at] = false;
                code.insts_mut()[at + 1] = Inst::Packed {
                    op: Packed::FloatMemory(float, from),
                    dst,
                    src: left,
                };
            }
        }
    }
    if let Some(kept) = kept {
        code.keep(&kept);
    }
}

// Only the counter changes in the integer bank after the initial invariants.
// No legacy SSE, call or side exit may intervene before vzeroupper.
fn counted(
    code: &Code<Inst>,
    incoming: &[usize],
    target: Label,
    end: usize,
) -> Option<(usize, usize)> {
    let start = code.position(target)?;
    let body = code.insts().get(start..end)?;
    let [
        prefix @ ..,
        Inst::Packed {
            op: Packed::StoreFloats(..),
            ..
        },
        Inst::Bytes {
            op: ByteVector::ZeroUpper,
            ..
        },
        Inst::AluImmediate {
            op: Alu::Add,
            dst: counter,
            ..
        },
        Inst::Alu {
            op: Alu::Compare, ..
        },
    ] = body
    else {
        return None;
    };
    if incoming[start + 1..=end].iter().any(|&n| n != 0) {
        return None;
    }
    Some((start, setup_length(prefix, *counter)?))
}

fn setup_length(prefix: &[Inst], counter: Reg) -> Option<usize> {
    // A private spill slot is invariant too. The body has no frame
    // writes, stack adjustments or calls, and the only store targets
    // the mapped buffer. Exclude vector reloads and the stack pointer.
    let mut invariants = 0;
    for (at, &inst) in prefix.iter().enumerate() {
        match inst {
            Inst::MoveImmediate64 { dst, .. }
            | Inst::MoveImmediate32 { dst, .. }
            | Inst::XorSelf { dst }
            | Inst::Load {
                dst,
                from: Memory::Frame(_),
                ..
            } if dst != counter && dst != Reg::Rsp && !dst.is_xmm() && invariants == at => {
                invariants += 1;
            }
            Inst::Packed {
                op: Packed::Broadcast(_),
                src,
                ..
            } if src == counter => return None,
            Inst::Packed {
                op:
                    Packed::LoadFloats(..)
                    | Packed::EvenFloats(..)
                    | Packed::Expand(..)
                    | Packed::FloatMemory(..)
                    | Packed::Float(..)
                    | Packed::Broadcast(..)
                    | Packed::Positive(..),
                ..
            } => (),
            _ => return None,
        }
    }
    Some(invariants)
}

// Move broadcasts whose results survive the loop next to the invariants.
// The final store always stays in the loop.
fn broadcasts(runs: &mut Vec<Range<usize>>, insts: &[Inst], packed: Range<usize>) -> usize {
    let base = runs.len();
    for at in packed.clone() {
        if let Inst::Packed {
            op: Packed::Broadcast(_),
            dst,
            src,
        } = insts[at]
            && preserved(&insts[packed.clone()], at - packed.start, dst, src)
        {
            runs.push(at..at + 1);
        }
    }
    let mut first = packed.start;
    let mut from = first;
    for i in base..runs.len() {
        let at = runs[i].start;
        if first == at {
            first += 1;
        }
        if from != at {
            runs.push(from..at);
        }
        from = at + 1;
    }
    runs.push(from..packed.end);
    first
}

// Earlier instructions must not touch the destination. Later ones may
// only read it. None may write the source. Positive also writes xmm10 as
// an implicit temporary.
fn preserved(packed: &[Inst], at: usize, reg: Reg, from: Reg) -> bool {
    reg != Reg::Xmm10
        && packed.iter().enumerate().all(|(i, inst)| match *inst {
            Inst::Packed {
                op: Packed::StoreFloats(..),
                ..
            } => true,
            Inst::Packed { op, dst, src } if i != at => {
                dst != reg
                    && dst != from
                    && (i > at
                        || (src != reg && !matches!(op, Packed::Float(_, left) if left == reg)))
            }
            _ => true,
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::{Address, Assembler, Condition, MemoryWidth};
    use barb::float::{Float, Format::Binary64, Operation::Sub};

    fn counted_loop(source: Reg, result: Reg, side_entry: bool) -> Vec<Inst> {
        scheduled(source, result, side_entry, Some(1.0))
    }

    fn scheduled(source: Reg, result: Reg, side_entry: bool, setup: Option<f64>) -> Vec<Inst> {
        let mut a = Assembler::default();
        let head = a.label();
        let load = a.label();
        let address = Address::at(Reg::Rdi, 24).indexed(Reg::Rax, 3);
        if side_entry {
            a.jump_if(Condition::Below, load);
            a.mov_imm64(Reg::Rcx, 1);
        }
        a.bind(head);
        if let Some(setup) = setup {
            a.mov_imm64(Reg::Rdx, setup.to_bits());
        }
        a.bind(load);
        a.packed(Packed::LoadFloats(address), Reg::Xmm0, Reg::Xmm0);
        a.packed(Packed::Broadcast(Binary64), Reg::Xmm1, source);
        let sub = Float {
            operation: Sub,
            format: Binary64,
        };
        a.packed(Packed::Float(sub, Reg::Xmm1), result, Reg::Xmm0);
        a.packed(Packed::StoreFloats(address), result, result);
        a.alu_immediate(Alu::Add, Reg::Rax, 4, 64);
        a.alu(Alu::Compare, Reg::Rax, Reg::Rsi, 64);
        a.jump_if(Condition::NotEqual, head);
        let program = a.finish().unwrap();
        let instructions = program.instructions();
        let Inst::Jump { target, .. } = instructions
            .iter()
            .rev()
            .find(|inst| matches!(inst, Inst::Jump { .. }))
            .unwrap()
        else {
            unreachable!()
        };
        instructions[program.label_position(*target)..].to_vec()
    }

    #[test]
    fn accepts_only_invariant_integer_spill_reloads() {
        use crate::machine::FrameSlot;
        let reload = |dst| Inst::Load {
            width: MemoryWidth::Word,
            dst,
            from: Memory::Frame(FrameSlot::at(0)),
        };
        let setup = |dst| setup_length(&[reload(dst)], Reg::Rax);
        assert_eq!(setup(Reg::Rdx), Some(1));
        assert_eq!(setup(Reg::Xmm0), None);
        assert_eq!(setup(Reg::Rax), None);
        assert_eq!(setup(Reg::Rsp), None);
        let write = Inst::Store {
            width: MemoryWidth::Word,
            src: Reg::Rcx,
            to: Memory::Frame(FrameSlot::at(0)),
        };
        assert_eq!(setup_length(&[reload(Reg::Rdx), write], Reg::Rax), None);
    }

    #[test]
    fn folds_the_right_load_and_clears_only_after_the_branch() {
        for source in [Reg::Rdx, Reg::Xmm2] {
            let body = counted_loop(source, Reg::Xmm0, false);
            assert!(matches!(
                body.as_slice(),
                [
                    Inst::Packed {
                        op: Packed::FloatMemory(Float { operation: Sub, .. }, ..),
                        dst: Reg::Xmm0,
                        src: Reg::Xmm1,
                    },
                    Inst::Packed {
                        op: Packed::StoreFloats(..),
                        ..
                    },
                    Inst::AluImmediate { .. },
                    Inst::Alu { .. },
                    Inst::Jump { .. },
                    Inst::Bytes {
                        op: ByteVector::ZeroUpper,
                        ..
                    }
                ]
            ));
        }
    }

    #[test]
    fn a_loop_without_setup_moves_its_broadcast_unless_jumped_to() {
        for jumped_to in [false, true] {
            let body = scheduled(Reg::Rdx, Reg::Xmm0, jumped_to, None);
            let broadcasts = |inst: &Inst| {
                let op = Packed::Broadcast(Binary64);
                matches!(inst, Inst::Packed { op: found, .. } if *found == op)
            };
            assert_eq!(body.iter().any(broadcasts), jumped_to);
        }
    }

    #[test]
    fn repeats_a_broadcast_whose_register_or_source_is_overwritten() {
        for (source, result) in [(Reg::Rdx, Reg::Xmm1), (Reg::Xmm0, Reg::Xmm0)] {
            let body = counted_loop(source, result, false);
            assert!(matches!(
                body[1],
                Inst::Packed {
                    op: Packed::Broadcast(_),
                    ..
                }
            ));
        }
    }

    #[test]
    fn leaves_counter_broadcasts_and_side_entries_alone() {
        for (source, side_entry) in [(Reg::Rax, false), (Reg::Rdx, true)] {
            let body = counted_loop(source, Reg::Xmm0, side_entry);
            assert!(matches!(body[0], Inst::MoveImmediate64 { .. }));
            assert!(matches!(body.last(), Some(Inst::Jump { .. })));
        }
    }
}
