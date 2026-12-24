//! A tied operand can take its result's register. An argument can take
//! its parameter's. Collect these links once, before propagating requests
//! and the registers that would be clobbered along the way.

use super::called::Called;
use super::{
    BlockId, Code, Constraint, Inst, Liveness, PassedAs, RegSet, Register, Terminator, VReg, edges,
};
use crate::FunctionId;

pub(super) struct Preferences<R> {
    pub(super) registers: Vec<Option<R>>,
    pub(super) passed: Vec<Vec<PassedAs>>,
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
            for (target, args) in edges(block.terminator) {
                let params = &code.block_params[code.blocks[target].params.range()];
                for (&arg, &param) in code.operands[args.range()].iter().zip(params) {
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

/// Every pass changes at least one value or finishes. The first preference
/// wins, so visit parameters first and ties in reverse instruction order.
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
    let &input = code.operands[inst.operands.range()].first()?;
    (code.spec(inst, 1)?.constraint == Constraint::Tied(0)).then_some(Link { input, result })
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
        let uses = &code.specs[inst.specs.range()][usize::from(inst.result.is_some())..];
        for (&value, spec) in code.operands[inst.operands.range()].iter().zip(uses) {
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
/// and what it is there.
fn passed_on<R: Register>(code: &Code<R>, live: &Liveness, blocks: &[BlockId]) -> Vec<Link> {
    let mut links = Vec::new();
    for &id in blocks {
        for (target, args) in edges(code.blocks[id].terminator) {
            let params = &code.block_params[code.blocks[target].params.range()];
            let entering = live.live(live.blocks[target.index()].entry);
            for (&input, &result) in code.operands[args.range()].iter().zip(params) {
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
    code: &Code<R>,
    live: &Liveness,
    called: &Called,
    function: FunctionId,
    hazards: &mut [RegSet],
) {
    let mut links = passed_on(code, live, called.blocks(function));
    for id in called.blocks(function).iter().rev() {
        let layout = &live.blocks[id.index()];
        for points in layout.instructions.iter().rev() {
            let inst = &code.instructions[points.instruction];
            let after = live.live(points.late);
            if let Some(link) = first_tie(code, inst)
                && !after.contains(link.input)
            {
                links.push(link);
            }
            let mut disturbed = called.clobbers(points.instruction).0 | inst.scratch.0;
            for spec in &code.specs[inst.specs.range()] {
                if let Constraint::Fixed(reg) = spec.constraint {
                    disturbed |= RegSet::of(&[reg]).0;
                }
            }
            if disturbed == 0 {
                continue;
            }
            // Liveness removes only the result between the late and early points.
            for value in after.iter() {
                if Some(value) != inst.result {
                    hazards[value.index()].0 |= disturbed;
                }
            }
        }
    }
    propagate(&links, |input, result| {
        let before = hazards[input].0;
        hazards[input].0 |= hazards[result].0;
        hazards[input].0 != before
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
    match set.0 & by.0 {
        0 => set,
        both => RegSet(both),
    }
}

pub(super) fn preferred_banks<R: Register>(code: &Code<R>) -> Banks {
    let file = RegSet::of(&code.registers);
    let mut homes = vec![file; code.values];
    let mut uses = vec![file; code.values];
    // What the first use takes, and of that what each later one takes too.
    let mut agreed = vec![file; code.values];
    let mut ties = Vec::new();
    for (&value, spec) in code.block_params.iter().zip(&code.block_param_specs) {
        homes[value.index()].0 &= spec.allowed.0;
    }
    for inst in code.instructions.iter().rev() {
        let mut specs = code.specs[inst.specs.range()].iter();
        if let Some(value) = inst.result {
            homes[value.index()].0 &= specs.next().expect("result spec").allowed.0;
        }
        for (&input, spec) in code.operands[inst.operands.range()].iter().zip(specs) {
            uses[input.index()].0 &= spec.allowed.0;
            agreed[input.index()] = narrowed(spec.allowed, agreed[input.index()]);
            if spec.constraint == Constraint::Tied(0) {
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
            uses[condition.index()].0 &= allowed.0;
            agreed[condition.index()].0 &= allowed.0;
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
        for (target, args) in edges(block.terminator) {
            let params = &code.block_params[code.blocks[target].params.range()];
            for (&input, &result) in code.operands[args.range()].iter().zip(params) {
                ties.push(Link { input, result });
            }
        }
    }
    propagate(ties, |input, result| {
        let common = homes[input].0 & homes[result].0;
        if common != 0 && common != homes[input].0 {
            homes[input].0 = common;
            return true;
        }
        false
    });
}
