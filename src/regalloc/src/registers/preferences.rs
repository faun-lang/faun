//! The registers each value would best be in.
//!
//! An instruction or a return asks for fixed registers, and an operand's
//! specification for a bank. A tied operand can take its result's register,
//! and an argument its parameter's, so what is asked of one is asked of the
//! other ([`propagate`]).

use super::called::Clobbers;
use super::code::Edge;
use super::{BlockId, Code, Constraint, Input, Inst, Liveness, Terminator, VReg};
use crate::{FunctionId, RegSet, Register};

/// Where each value would best be, as the code around it asks.
pub(super) struct Preferences<R> {
    /// A value has one only when every fixed use of it agrees on one
    /// register.
    pub(super) registers: Vec<Option<R>>,
    /// The parameters each value is passed to.
    pub(super) passed: Vec<Vec<PassedAs>>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct PassedAs {
    pub(super) target: BlockId,
    pub(super) param: VReg,
}

#[derive(Clone, Copy)]
struct Link {
    input: VReg,
    result: VReg,
}

impl<R: Register> Preferences<R> {
    pub(super) fn new(code: &Code<R>) -> Self {
        let mut passed = vec![Vec::new(); code.values];
        let mut preferences = Vec::new();
        for block in &code.blocks {
            for Edge { target, args } in block.terminator.edges() {
                for (&arg, &param) in code.args(args).iter().zip(code.params(target)) {
                    passed[arg.index()].push(PassedAs { target, param });
                    preferences.push(Link {
                        input: arg,
                        result: param,
                    });
                }
            }
        }
        Self {
            passed,
            registers: preferred_registers(code, preferences),
        }
    }
}

/// Passes over `links` until nothing changes, which takes as many passes as
/// the longest chain of links in their order. Links in reverse order of the
/// code take few. The first preference wins, so visit parameters first and
/// ties in reverse instruction order.
fn propagate(links: &[Link], mut learn: impl FnMut(usize, usize) -> bool) {
    loop {
        let mut changed = false;
        for link in links {
            changed |= learn(link.input.index(), link.result.index());
        }
        if !changed {
            return;
        }
    }
}

fn first_tie<R: Register>(code: &Code<R>, inst: &Inst) -> Option<Link> {
    let result = inst.result?;
    let &input = code.reads(inst).first()?;
    (code.read_specs(inst).first()?.constraint == Constraint::Tied)
        .then_some(Link { input, result })
}

fn preferred_registers<R: Register>(code: &Code<R>, mut links: Vec<Link>) -> Vec<Option<R>> {
    // A disagreement cancels the direct request. A tie can still supply one.
    let mut requested = vec![None; code.values];
    let mut request = |value: VReg, reg: R| {
        let entry = &mut requested[value.index()];
        *entry = match *entry {
            None => Some(Some(reg)),
            Some(before) if before == Some(reg) => Some(before),
            Some(_) => Some(None),
        };
    };
    for inst in code.instructions.iter().rev() {
        links.extend(first_tie(code, inst));
        for (&value, spec) in code.reads(inst).iter().zip(code.read_specs(inst)) {
            if let Constraint::Fixed(reg) = spec.constraint {
                request(value, reg);
            }
        }
    }
    for block in &code.blocks {
        if let Terminator::Return {
            values, registers, ..
        } = block.terminator
        {
            for (&value, &reg) in code.operands[values.range()].iter().zip(registers) {
                request(value, reg);
            }
        }
    }
    let mut preferred: Vec<_> = requested.into_iter().map(Option::flatten).collect();
    propagate(&links, |input, result| {
        if preferred[input].is_none() && preferred[result].is_some() {
            preferred[input] = preferred[result];
            return true;
        }
        false
    });
    preferred
}

/// Each value that `blocks` pass to a block that does not read it as itself,
/// and what it is there, last block first.
fn passed_on<R: Register>(code: &Code<R>, live: &Liveness, blocks: &[BlockId]) -> Vec<Link> {
    let mut links = Vec::new();
    for &id in blocks.iter().rev() {
        for Edge { target, args } in code.blocks[id].terminator.edges() {
            let entering = live.live(live.blocks[target.index()].entry);
            for (&input, &result) in code.args(args).iter().zip(code.params(target)) {
                if input != result && !entering.contains(input) {
                    links.push(Link { input, result });
                }
            }
        }
    }
    links
}

/// The registers overwritten while each value of `function`, or what it is
/// passed on as, is live.
pub(super) fn find_hazards<R: Register>(
    input: Input<'_, R>,
    clobbers: &Clobbers,
    function: FunctionId,
    hazards: &mut [RegSet],
) {
    let Input {
        code,
        liveness: live,
        flow,
    } = input;
    let blocks = &flow.functions[function.index()];
    let mut links = passed_on(code, live, blocks);
    for id in blocks.iter().rev() {
        let layout = &live.blocks[id.index()];
        for points in layout.instructions.iter().rev() {
            let inst = &code.instructions[points.instruction];
            let after = live.live(points.late);
            if let Some(link) = first_tie(code, inst)
                && !after.contains(link.input)
            {
                links.push(link);
            }
            let mut disturbed = clobbers[points.instruction].union(inst.scratch);
            for spec in &code.specs[inst.specs.range()] {
                if let Constraint::Fixed(reg) = spec.constraint {
                    disturbed.insert(reg);
                }
            }
            if disturbed.is_empty() {
                continue;
            }
            // Liveness removes only the result between the late and early points.
            for value in after.iter() {
                if Some(value) != inst.result {
                    hazards[value.index()] |= disturbed;
                }
            }
        }
    }
    propagate(&links, |input, result| {
        let (before, added) = (hazards[input], hazards[result]);
        hazards[input] |= added;
        !added.is_subset(before)
    });
}

/// The registers each value is to be in.
pub(super) struct Banks {
    /// Where it is kept: the bank it is defined in, and there what its first
    /// use takes. A later use taking another bank gets a transfer.
    pub(super) homes: Vec<RegSet>,
    /// Those every instruction reading it takes.
    pub(super) uses: Vec<RegSet>,
}

/// `set`, and of that only what is in `by` if anything is.
const fn narrowed(set: RegSet, by: RegSet) -> RegSet {
    let both = set.intersection(by);
    if both.is_empty() { set } else { both }
}

pub(super) fn preferred_banks<R: Register>(code: &Code<R>) -> Banks {
    let file = RegSet::of(&code.registers);
    let mut homes = vec![file; code.values];
    let mut uses = vec![file; code.values];
    // What the first use takes, and of that what each later one takes too.
    let mut agreed = vec![file; code.values];
    let mut ties = Vec::new();
    for (&value, spec) in code.block_params.iter().zip(&code.block_param_specs) {
        homes[value.index()] &= spec.allowed;
    }
    for inst in code.instructions.iter().rev() {
        if let (Some(value), Some(spec)) = (inst.result, code.result_spec(inst)) {
            homes[value.index()] &= spec.allowed;
        }
        for (&input, spec) in code.reads(inst).iter().zip(code.read_specs(inst)) {
            uses[input.index()] &= spec.allowed;
            agreed[input.index()] = narrowed(spec.allowed, agreed[input.index()]);
            if spec.constraint == Constraint::Tied {
                ties.push(Link {
                    input,
                    result: inst.result.expect("verified tie"),
                });
            }
        }
    }
    for block in &code.blocks {
        if let Terminator::Branch {
            condition, allowed, ..
        } = block.terminator
        {
            uses[condition.index()] &= allowed;
            agreed[condition.index()] &= allowed;
        }
    }
    for (home, agreed) in homes.iter_mut().zip(agreed) {
        *home = narrowed(*home, agreed);
    }
    narrow_ties(code, &mut ties, &mut homes);
    Banks { homes, uses }
}

/// A value read once, by an instruction that writes its result over it, or
/// passed to a block, takes the bank the result or parameter has where both
/// allow it: a load that only feeds a float parameter then loads straight
/// into a vector register rather than through an integer one.
fn narrow_ties<R: Register>(code: &Code<R>, ties: &mut Vec<Link>, homes: &mut [RegSet]) {
    let mut reads = vec![0u8; code.values];
    for &value in &code.operands {
        reads[value.index()] = reads[value.index()].saturating_add(1);
    }
    for block in &code.blocks {
        if let Terminator::Branch { condition, .. } = block.terminator {
            reads[condition.index()] = reads[condition.index()].saturating_add(1);
        }
    }
    ties.retain(|link| reads[link.input.index()] == 1);
    for block in &code.blocks {
        for Edge { target, args } in block.terminator.edges() {
            for (&input, &result) in code.args(args).iter().zip(code.params(target)) {
                ties.push(Link { input, result });
            }
        }
    }
    propagate(ties, |input, result| {
        let common = homes[input].intersection(homes[result]);
        if !common.is_empty() && common != homes[input] {
            homes[input] = common;
            return true;
        }
        false
    });
}
