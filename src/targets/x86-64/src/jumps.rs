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
use std::ops::Range;

use super::machine::{Alu, Condition, Inst, Reg};
use faun_machine::targets::code::{Code, Label};

/// The most instructions a jump is replaced by, not counting the jump or
/// return that ends them.
const COPIED: usize = 24;

pub(crate) fn thread(code: &mut Code<Inst>) {
    // Each round drops an instruction or stops, so this ends: a run that
    // takes a jump's place leaves the run it was copied from unreachable.
    let (mut incoming, mut sites) = loop {
        let (incoming, sites) = simplify(code);
        if !(copy_short_runs(code, &incoming, &sites) | copy_returns(code)) {
            break (incoming, sites);
        }
    };
    if copy_loop_tests(code) | drop_repeated_compares(code) {
        (incoming, sites) = simplify(code);
    }
    crate::vector_loops::schedule(code, &incoming, &sites);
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

/// The most instructions before a return that are copied, however many
/// jumps reach it: `pop rbp` is no longer than the jump it saves.
const RETURN_COPIED: usize = 1;

/// Every path out of a function's arms jumps to its one return, so a copy
/// saves a jump on each path for an instruction or two of code. A copy
/// holds no jump, so each round leaves one jump fewer.
fn copy_returns(code: &mut Code<Inst>) -> bool {
    let landed = landed_on(code);
    let runs: Vec<_> = (0..code.insts().len())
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
    code.copy_runs(&runs);
    copied
}

fn return_run(code: &Code<Inst>, label: Label, landed: &[u8]) -> Option<Range<usize>> {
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
                return Some(start..start + at + 1);
            }
            Inst::Jump { .. } | Inst::Call { .. } | Inst::CallRegister { .. } => return None,
            _ => {}
        }
    }
    None
}

/// Moving only a run that one jump reaches, and nothing falls into, leaves
/// the original unreachable, so no code grows.
fn copy_short_runs(code: &mut Code<Inst>, incoming: &[usize], sites: &[usize]) -> bool {
    // All runs are chosen over the unchanged code, so a moved run is never
    // moved again. A run copied whole keeps the jump it ended with, which
    // still lands where it did.
    let runs: Vec<_> = sites
        .iter()
        .filter_map(|&at| {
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
    code.copy_runs(&runs);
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

fn short_run(code: &Code<Inst>, start: usize, landed: &[usize]) -> Option<Range<usize>> {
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
                return (at > 0).then(|| start..start + at + 1);
            }
            Inst::Return => {
                return (at > 0).then(|| start..start + at + 1);
            }
            _ => {}
        }
    }
    None
}

/// Folding and deletion can move or remove a control transfer, but never
/// create one. Only copying runs needs a fresh index.
fn control_sites(code: &Code<Inst>) -> Vec<usize> {
    code.insts()
        .iter()
        .enumerate()
        .filter_map(|(at, inst)| {
            matches!(inst, Inst::Jump { .. } | Inst::Call { .. } | Inst::Return).then_some(at)
        })
        .collect()
}

fn simplify(code: &mut Code<Inst>) -> (Vec<usize>, Vec<usize>) {
    let mut sites = control_sites(code);
    loop {
        let mut folds = Folds::new(code.insts().len());
        let pending = folds.count_edges(code, &sites);
        folds.drop_unreachable(code, pending);
        folds.fold_jumps(code, &sites);
        let count = code.insts().len();
        code.keep_indexed(&folds.kept, &mut sites);
        if folds.retry {
            continue;
        }
        if code.insts().len() != count {
            // The final count belongs to labels past the last instruction.
            let mut mask = folds.kept.into_iter();
            folds.incoming.retain(|_| mask.next().unwrap_or(true));
        }
        return (folds.incoming, sites);
    }
}

struct Removal {
    at: usize,
    next: usize,
}

struct Folds {
    incoming: Vec<usize>,
    kept: Vec<bool>,
    gaps: Vec<usize>,
    removed: Vec<Removal>,
    retry: bool,
}

impl Folds {
    fn new(count: usize) -> Self {
        Self {
            incoming: vec![0; count + 1],
            kept: vec![true; count],
            gaps: Vec::new(),
            removed: Vec::new(),
            retry: false,
        }
    }

    // Labels bound together share a count. Defer retargeting so every
    // chain sees the same instructions.
    fn count_edges(&mut self, code: &mut Code<Inst>, sites: &[usize]) -> Vec<usize> {
        let mut landed = vec![None; code.labels().len()];
        let mut changes = Vec::new();
        let mut pending = Vec::new();
        for &at in sites {
            let target = match code.insts()[at] {
                Inst::Jump { condition, target } => {
                    if condition.is_none() {
                        pending.push(at + 1);
                    }
                    let end = follow_jumps(code, target, &mut landed);
                    if end.label != target {
                        self.retry |= end.cyclic;
                        changes.push((at, condition, end.label));
                    }
                    end.label
                }
                Inst::Call { target } => target,
                Inst::Return => {
                    pending.push(at + 1);
                    continue;
                }
                _ => continue,
            };
            if let Some(position) = code.position(target) {
                self.incoming[position] += 1;
            }
        }
        for (at, condition, target) in changes {
            code.insts_mut()[at] = Inst::Jump { condition, target };
        }
        pending
    }

    // Losing a call can remove the last path to an earlier run.
    fn drop_unreachable(&mut self, code: &Code<Inst>, mut pending: Vec<usize>) {
        while let Some(at) = pending.pop() {
            if at == 0 || at == self.kept.len() || !self.kept[at] || self.incoming[at] != 0 {
                continue;
            }
            if self.kept[at - 1] && has_fallthrough_into(code, at) {
                continue;
            }
            if self.kept[at - 1] {
                self.gaps.push(at);
            }
            self.kept[at] = false;
            pending.push(at + 1);
            if let Inst::Jump { target, .. } | Inst::Call { target } = code.insts()[at]
                && let Some(to) = code.position(target)
            {
                self.incoming[to] -= 1;
                if self.incoming[to] == 0 {
                    pending.push(to);
                }
            }
        }
    }

    // Each fold replaces a taken edge with fallthrough, preserving reachability.
    // Only the two preceding instructions can see a new fold across a gap.
    fn fold_jumps(&mut self, code: &mut Code<Inst>, sites: &[usize]) {
        self.fold_round(code, sites, Layout::Original);
        let mut pending = Vec::new();
        while !self.gaps.is_empty() || !self.removed.is_empty() {
            pending.clear();
            for at in self.gaps.drain(..).chain(self.removed.iter().map(|r| r.at)) {
                pending.extend((0..at).rev().filter(|&i| self.kept[i]).take(2));
            }
            self.apply(code);
            if self.retry {
                return;
            }
            pending.sort_unstable();
            pending.dedup();
            self.fold_round(code, &pending, Layout::Surviving);
        }
    }

    // Consecutive removals must transfer their labels from left to right.
    fn apply(&mut self, code: &Code<Inst>) {
        for Removal { at, next } in self.removed.drain(..) {
            self.kept[at] = false;
            // A label can become an alias for the head of a jump cycle.
            // Thread it again to preserve the choice of label.
            if self.incoming[at] != 0
                && matches!(
                    code.insts().get(next),
                    Some(Inst::Jump {
                        condition: None,
                        ..
                    })
                )
            {
                self.retry = true;
            }
            self.incoming[next] += self.incoming[at];
        }
    }

    fn fold_round(&mut self, code: &mut Code<Inst>, sites: &[usize], layout: Layout) {
        for &at in sites {
            if !self.kept[at] || self.removed.last().is_some_and(|r| r.at == at) {
                continue;
            }
            let Inst::Jump { condition, target } = code.insts()[at] else {
                continue;
            };
            let Some(to) = code.position(target).filter(|&to| to > at) else {
                continue;
            };
            let next = layout.following(&self.kept, at);
            // A label in the gap lands on the next surviving instruction.
            if to <= next {
                self.incoming[next] -= 1;
                self.removed.push(Removal { at, next });
            } else if let Some(condition) = condition
                && let Some(&Inst::Jump {
                    condition: None,
                    target: over,
                }) = code.insts().get(next)
                && self.incoming[next] == 0
            {
                let after = layout.following(&self.kept, next);
                if to > after {
                    continue;
                }
                code.insts_mut()[at] = Inst::Jump {
                    condition: Some(condition.inverse()),
                    target: over,
                };
                self.incoming[after] -= 1;
                self.removed.push(Removal {
                    at: next,
                    next: after,
                });
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Layout {
    Original,
    Surviving,
}

impl Layout {
    fn following(self, kept: &[bool], at: usize) -> usize {
        let mut next = at + 1;
        if matches!(self, Self::Surviving) {
            while kept.get(next) == Some(&false) {
                next += 1;
            }
        }
        next
    }
}

struct Destination {
    label: Label,
    cyclic: bool,
}

/// Labels passed on a chain that ends are cached in `landed`, so a chain
/// that many jumps land in is followed once rather than once for each.
fn follow_jumps(code: &Code<Inst>, mut label: Label, landed: &mut [Option<Label>]) -> Destination {
    let mut seen = Vec::new();
    let mut passed = HashSet::default();
    let mut cyclic = false;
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
            cyclic = true;
            break;
        }
        passed.insert(label.index());
        seen.push(label);
        label = target;
    }
    if !cyclic {
        for passed in seen {
            landed[passed.index()] = Some(label);
        }
    }
    Destination { label, cyclic }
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
    let labelled = landed_on(code);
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
        let (incoming, _) = simplify(&mut code);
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
        let (incoming, _) = simplify(&mut code);
        assert!(incoming[257] > 1);
    }

    #[test]
    fn folds_across_successive_gaps() {
        let mut code = Code::default();
        let end = code.label();
        for _ in 0..64 {
            code.push(jump(Some(Condition::Equal), end));
        }
        code.bind(end);
        code.push(Inst::Return);
        let (incoming, sites) = simplify(&mut code);
        assert_eq!(code.insts(), [Inst::Return]);
        assert_eq!(sites, [0]);
        assert_eq!(incoming, [0, 0]);
    }

    #[test]
    fn rethreads_a_label_that_becomes_a_loop_entry() {
        let mut code = Code::default();
        let (alias, entry) = (code.label(), code.label());
        code.push(jump(Some(Condition::Below), alias));
        code.push(Inst::Return);
        code.bind(alias);
        code.push(jump(Some(Condition::Equal), entry));
        code.bind(entry);
        code.push(jump(None, entry));
        let (incoming, _) = simplify(&mut code);
        assert_eq!(code.position(alias), code.position(entry));
        assert_eq!(code.insts()[0], jump(Some(Condition::Below), entry));
        assert_eq!(incoming[2], 2);
    }

    #[test]
    fn a_call_prevents_inversion_across_a_gap() {
        let mut code = Code::default();
        let (called, over, away) = (code.label(), code.label(), code.label());
        code.push(Inst::Call { target: called });
        code.push(jump(Some(Condition::Equal), over));
        code.bind(called);
        code.push(jump(None, away));
        code.push(Inst::PushImmediate(1));
        code.bind(over);
        code.push(Inst::PushImmediate(2));
        code.bind(away);
        code.push(Inst::Return);
        let (incoming, _) = simplify(&mut code);
        assert_eq!(code.position(over), Some(3));
        assert_eq!(code.insts()[1], jump(Some(Condition::Equal), over));
        assert_eq!(code.insts()[2], jump(None, away));
        assert_eq!(incoming[2], 1);
    }

    #[test]
    fn losing_the_last_call_removes_a_backward_chain_in_one_round() {
        let mut code = Code::default();
        code.push(Inst::Return);
        let mut previous = code.label();
        code.bind(previous);
        code.push(Inst::Return);
        for _ in 0..256 {
            let next = code.label();
            code.bind(next);
            code.push(Inst::Call { target: previous });
            code.push(Inst::Return);
            previous = next;
        }
        let mut folds = Folds::new(code.insts().len());
        let sites = control_sites(&code);
        let pending = folds.count_edges(&mut code, &sites);
        folds.drop_unreachable(&code, pending);
        assert!(folds.kept[0]);
        assert!(!folds.kept[1..].contains(&true));
    }

    #[test]
    fn losing_one_call_preserves_another_call_through_an_alias() {
        let mut code = Code::default();
        let (callee, alias) = (code.label(), code.label());
        code.push(Inst::Call { target: callee });
        code.push(Inst::Return);
        code.bind(callee);
        code.bind(alias);
        code.push(Inst::Return);
        code.push(Inst::Call { target: alias });
        let (incoming, _) = simplify(&mut code);
        assert_eq!(incoming[2], 1);
        assert_eq!(
            code.insts(),
            [Inst::Call { target: callee }, Inst::Return, Inst::Return]
        );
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
            width: RegisterWidth::Word,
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
            width: RegisterWidth::Word,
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
