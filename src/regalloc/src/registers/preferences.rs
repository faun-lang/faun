//! Finds which registers suit each value before allocation starts.
//!
//! A call may need its first argument in a certain register, and a float
//! instruction needs its operands in float registers. Computing a value there
//! in the first place saves a move.
//!
//! The same registers suit related values. If `v1` is tied to `v2`, meaning
//! that the instruction writes `v2` over `v1`, then a register that suits
//! `v2` suits `v1`. The same is true of an argument and the block parameter
//! it is passed to. [`propagate`] applies this along whole chains of such
//! links.

use super::called::Called;
use super::code::Edge;
use super::{BlockId, Code, Constraint, Input, Inst, Liveness, Terminator, VReg};
use crate::{FunctionId, RegSet, Register};

/// For each value, the register that suits it and the block parameters it is
/// passed to.
pub(super) struct Preferences<R> {
    /// The one register that suits each value. If its uses need different
    /// fixed registers, it has none of its own, but may still get one through
    /// a link.
    pub(super) registers: Vec<Option<R>>,
    /// The block parameters that each value is passed to.
    heads: Vec<usize>,
    passed: Vec<(PassedAs, usize)>,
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
        let mut passed = Vec::new();
        let mut preferences = Vec::new();
        for block in &code.blocks {
            for Edge { target, args } in block.terminator.edges() {
                for (&arg, &param) in code.args(args).iter().zip(code.params(target)) {
                    passed.push((PassedAs { target, param }, usize::MAX));
                    preferences.push(Link {
                        input: arg,
                        result: param,
                    });
                }
            }
        }
        // Link the parameters backwards so the scan sees each argument's
        // destinations in program order. Most values have none.
        let mut heads = vec![usize::MAX; code.values];
        for (at, link) in preferences.iter().enumerate().rev() {
            passed[at].1 = std::mem::replace(&mut heads[link.input.index()], at);
        }
        Self {
            heads,
            passed,
            registers: preferred_registers(code, preferences),
        }
    }

    pub(super) fn destinations(&self, value: VReg) -> impl Iterator<Item = PassedAs> {
        let mut at = self.heads[value.index()];
        std::iter::from_fn(move || {
            let &(destination, next) = self.passed.get(at)?;
            at = next;
            Some(destination)
        })
    }
}

/// Calls `learn` on each link until no call returns true. This takes fewer
/// passes if the links at the end of a chain come first, so callers list
/// instructions from last to first.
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
    // `Some(None)` marks a value whose uses need different registers. A value
    // keeps the first register it gets, so links to parameters come before
    // ties.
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

/// A link for each argument that `blocks` pass and that isn't live in the
/// target block, in reverse order.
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

/// Adds to `hazards` the registers that each value of `function` can't stay
/// in, because they are overwritten while the value is live. If its last use
/// passes it to a parameter or ties it to a result, that one's hazards are
/// added too. Returns the registers the function overwrites before
/// accounting for the registers chosen by the scan.
pub(super) fn find_hazards<R: Register>(
    input: Input<'_, R>,
    called: &mut Called,
    function: FunctionId,
    hazards: &mut [RegSet],
) -> RegSet {
    let code = input.code;
    let live = input.liveness;
    let blocks = &input.flow.functions[function.index()];
    let mut links = passed_on(code, live, blocks);
    let mut written = RegSet::EMPTY;
    for &id in blocks.iter().rev() {
        if let Terminator::Return {
            becomes: Some(next),
            ..
        } = code.blocks[id].terminator
        {
            written |= called.overwritten(next);
        }
        let layout = &live.blocks[id.index()];
        for points in layout.instructions.iter().rev() {
            let inst = &code.instructions[points.instruction];
            let after = live.live(points.late);
            if let Some(link) = first_tie(code, inst)
                && !after.contains(link.input)
            {
                links.push(link);
            }
            keep_operands_apart(code, inst, hazards);
            let overwritten = called.resolve(points.instruction, inst);
            written |= overwritten;
            let disturbed = overwritten.union(code.fixed_registers(inst));
            if disturbed.is_empty() {
                continue;
            }
            // At the late point, every live value except the result is live
            // across the instruction.
            for value in after.iter() {
                if Some(value) != inst.result {
                    hazards[value.index()] |= disturbed;
                }
            }
        }
    }
    inherit_hazards(&links, hazards);
    written
}

fn inherit_hazards(links: &[Link], hazards: &mut [RegSet]) {
    propagate(links, |input, result| {
        let (before, added) = (hazards[input], hazards[result]);
        hazards[input] |= added;
        !added.is_subset(before)
    });
}

/// Adds each register that `inst` reads an operand in to the hazards of its
/// other operands. `mulx` reads one factor in rdx, so the other factor can't
/// be there.
fn keep_operands_apart<R: Register>(code: &Code<R>, inst: &Inst, hazards: &mut [RegSet]) {
    let operands = code.reads(inst);
    for (&fixed, spec) in operands.iter().zip(code.read_specs(inst)) {
        let Constraint::Fixed(reg) = spec.constraint else {
            continue;
        };
        for &value in operands.iter().filter(|&&value| value != fixed) {
            hazards[value.index()].insert(reg);
        }
    }
}

/// The sets of registers that suit each value. On a machine with separate
/// integer and float registers, this is usually one set or the other.
pub(super) struct Banks {
    /// The registers to keep each value in. This starts as the set that its
    /// definition allows. Each use narrows it, from first to last, unless no
    /// register would be left. Links to results and parameters narrow it
    /// further.
    pub(super) homes: Vec<RegSet>,
    /// The registers that every instruction reading the value allows. This is
    /// empty if they disagree.
    pub(super) uses: Vec<RegSet>,
}

/// The intersection of `set` and `by`, or `set` if they are disjoint.
const fn narrowed(set: RegSet, by: RegSet) -> RegSet {
    let both = set.intersection(by);
    if both.is_empty() { set } else { both }
}

pub(super) fn preferred_banks<R: Register>(code: &Code<R>) -> Banks {
    let file = RegSet::of(&code.registers);
    let mut homes = vec![file; code.values];
    let mut uses = vec![file; code.values];
    // The registers that the first use allows, narrowed by each later use
    // that overlaps them.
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

/// Narrows the set of a value to match the parameter it is passed to, or the
/// result it is tied to if it has no other reader. A load that only feeds a
/// float parameter then writes a float register directly.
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
