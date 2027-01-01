//! Do several steps of a loop at once: four with doubles, or 16 with bytes.
//!
//! Before a step, test that the next ones would all take the same path. An index
//! grows by one on each step, so its first or its last value decides for all.
//! They also say how many more steps are safe, so a loop inside does those without
//! a test of its own. If a test fails, the outer loop does one step as before.
use super::{Loops, narrow, wide};
use crate::{
    check::{BYTES, F64, TEXT, item, list_of, payload},
    ssa::{Bin, Block, BlockId, End, Inst, Repr, Ssa, Val},
};
use std::ops::Range;

/// How a value differs between the steps.
#[derive(Clone, Copy)]
enum Lane {
    Same(Val),
    /// It grows by one. This is the first.
    Step(Val),
    /// A vector with all of them. Numbers are at most this large.
    Wide(Val, u16),
    /// Nothing else in the step can use it.
    Gone,
}
use Lane::{Gone, Same, Step, Wide};

/// A double that each step adds an item to.
#[derive(Clone, Copy)]
struct Sum {
    param: Val,
    result: Val,
    item: Val,
}

/// The parts of a step that does several at once. Lengths, indices and tests go
/// before everything else, so the loop can still go back to a single step.
#[derive(Default)]
struct Parts {
    /// What each value of the loop is here. The last entry counts.
    lanes: Vec<(Val, Lane)>,
    /// The parameters that joins get on the way.
    joined: Vec<(Val, Val)>,
    sums: Vec<Sum>,
    /// Each test, and where the code before it ends.
    tests: Vec<(usize, Val)>,
    code: Vec<(Val, Inst)>,
    /// The indices that have to stay below something, and how many times all of them
    /// can grow by one before a test fails.
    bounded: Vec<Val>,
    room: Option<Val>,
    /// Words in the last lane that can wrap.
    wraps: Vec<Val>,
    /// Indices, and what they are in the last lane.
    ends: Vec<(Val, Val)>,
    body: Vec<(Val, Inst)>,
    /// Each list and index that the body reads or writes.
    reads: Vec<(Val, Val)>,
    stores: Vec<(Val, Val)>,
}

/// The loop inside that repeats the new step.
struct Steps {
    params: Range<u32>,
    test: Val,
    /// The parameters that change: at first, after a step, and at the end with all others.
    enter: Vec<Val>,
    next: Vec<Val>,
    exit: Vec<Val>,
}

/// The code of that loop.
struct Inner {
    code: Vec<(Val, Inst)>,
    /// Each value that changes, and what it is in the loop.
    moved: Vec<(Val, Val)>,
}

impl Inner {
    fn to(&self, v: Val) -> Val {
        self.moved.iter().find(|m| m.0 == v).map_or(v, |m| m.1)
    }
}

struct Widen<'a> {
    f: &'a mut Ssa,
    values: &'a mut Vec<(Val, u32)>,
    header: usize,
    last: usize,
    /// The vectors that the loop needs, and how many lanes they have.
    wide: Repr,
    lanes: u8,
    parts: Parts,
}

impl Loops {
    /// Change the innermost loops that allow it.
    pub(super) fn widen(&mut self, f: &mut Ssa) {
        if !f.repr.iter().any(|r| matches!(*r, Repr::DOUBLE | Repr::U8)) {
            return;
        }
        let mut next = u32::MAX;
        for l in self.all.iter().rev() {
            if next > l.last {
                let mut widen = Widen {
                    f,
                    values: &mut self.values,
                    header: wide(l.header),
                    last: wide(l.last),
                    wide: Repr::DOUBLES,
                    lanes: 4,
                    parts: Parts::default(),
                };
                widen.run();
            }
            next = l.header;
        }
    }
}

impl Widen<'_> {
    fn run(&mut self) -> Option<()> {
        let (header, last) = (self.header, self.last);
        let block = self.f.blocks[header].clone();
        let (op, index, limit, yes, no) = block.test(&self.f.code)?;
        let End::Jump(_, next) = self.f.blocks[last].end else {
            return None;
        };
        if block.code.len() != 1 || (yes.index(), no.index()) != (header + 1, last + 1) {
            return None;
        }
        self.choose()?;
        let path = self.path()?;
        let start = self.start()?;
        self.values.resize(self.f.repr.len(), (Val::NONE, 0));
        let next: Vec<Val> = self.f.args(next).iter().map(|&v| self.resolve(v)).collect();
        for ((p, &next), start) in block.params().zip(&next).zip(start) {
            let lane = self.parameter(p, next, start)?;
            self.parts.lanes.push((p, lane));
        }
        self.agree(op, index, limit)?;
        self.step(path)?;
        self.useful().then_some(())?;
        let args = self.after(&block, next)?;
        let steps = self.steps(&block, index, &args)?;
        self.splice(&block, steps);
        Some(())
    }

    /// Choose vectors for the items that the loop computes.
    fn choose(&mut self) -> Option<()> {
        let blocks = &self.f.blocks[self.header..=self.last];
        let code = &self.f.code[blocks[0].range().start..blocks.last()?.range().end];
        let named = |c: &&(Val, Inst)| c.0 != Val::NONE;
        let mut types = code.iter().filter(named).map(|c| self.f.repr[c.0.index()]);
        if !types.clone().any(|t| t == Repr::DOUBLE) {
            (self.wide, self.lanes) = (Repr::SHORTS, 16);
            types.any(|t| t == Repr::U8).then_some(())?;
        }
        Some(())
    }

    /// The code of a step, for all the lanes.
    fn step(&mut self, path: Vec<(usize, Option<bool>)>) -> Option<()> {
        for (at, taken) in path {
            let block = self.f.blocks[at].clone();
            let tests = usize::from(taken.is_some());
            for i in block.range().start..block.range().end - tests {
                let (v, inst) = self.f.code[i];
                let sum = self.parts.sums.iter().position(|s| s.result == v);
                let lane = match sum {
                    Some(k) => self.add(k)?,
                    None => self.instruction(v, inst)?,
                };
                self.parts.lanes.push((v, lane));
            }
            if let Some(taken) = taken {
                let (op, a, b, ..) = block.test(&self.f.code)?;
                self.agree(if taken { op } else { opposite(op)? }, a, b)?;
            }
        }
        Some(())
    }

    /// Whether it does anything, and no step writes an item that a later one reads
    /// or writes.
    fn useful(&self) -> bool {
        let Parts {
            reads,
            stores,
            sums,
            ..
        } = &self.parts;
        let apart = |&(list, at): &_| {
            let same = |&(l, i): &_| l != list || i == at;
            reads.iter().all(same) && stores.iter().all(same)
        };
        !(stores.is_empty() && sums.is_empty()) && stores.iter().all(apart)
    }

    /// The parameters for the step after these four.
    fn after(&mut self, header: &Block, next: Vec<Val>) -> Option<Vec<Val>> {
        let mut args = vec![];
        for (p, next) in header.params().zip(next) {
            args.push(match self.lane(p) {
                Same(p) => p,
                Step(p) => {
                    let by = self.number(self.lanes);
                    self.scalar(Inst::Binary(Bin::Add, p, by), self.f.repr[p.index()])
                }
                Wide(..) => {
                    let step = self.whole(self.added(p, next)?)?;
                    let by = (step * f64::from(self.lanes)).to_bits().cast_signed();
                    let by = self.push(Inst::Num(by), Repr::DOUBLE);
                    self.push(Inst::Binary(Bin::Add, p, by), Repr::DOUBLE)
                }
                Gone => self.resolve(next),
            });
        }
        Some(args)
    }

    /// The blocks that a step usually goes through, and which way each test goes.
    fn path(&mut self) -> Option<Vec<(usize, Option<bool>)>> {
        let mut path = vec![];
        let mut at = self.header + 1;
        loop {
            match self.f.blocks[at].end {
                End::Return(_) => return None,
                End::Jump(to, args) => {
                    path.push((at, None));
                    if to.index() <= at {
                        return (at == self.last).then_some(path);
                    }
                    let args = self.f.args(args).iter().copied();
                    let params = self.f.blocks[to.index()].params();
                    self.parts.joined.extend(params.zip(args));
                    at = to.index();
                }
                End::Branch(..) => {
                    let (op, _, _, yes, no) = self.f.blocks[at].test(&self.f.code)?;
                    let (yes, no) = (yes.index(), no.index());
                    let taken = match op {
                        Bin::Eq => false,
                        Bin::Ne => true,
                        // The arm for an index out of range has no code.
                        _ => (yes..no).any(|b| !self.f.blocks[b].code.is_empty()),
                    };
                    path.push((at, Some(taken)));
                    at = if taken { yes } else { no };
                }
            }
        }
    }

    /// The parameters at the start, if there is one way in and one way back.
    fn start(&self) -> Option<Vec<Val>> {
        let mut ways = self.f.blocks.iter().enumerate().filter_map(|(i, b)| {
            let End::Jump(to, args) = b.end else {
                return None;
            };
            (to.index() == self.header && i != self.last).then_some(args)
        });
        let args = ways.next()?;
        ways.next().is_none().then(|| self.f.args(args).to_vec())
    }

    /// The value that a join passes on.
    fn resolve(&self, mut v: Val) -> Val {
        while let Some(j) = self.parts.joined.iter().rev().find(|j| j.0 == v) {
            v = j.1;
        }
        v
    }

    /// The instruction for a value, if it is in the loop or the first block.
    fn defined(&self, v: Val) -> Option<Inst> {
        let blocks = &self.f.blocks;
        let inside = wide(blocks[self.header].code.start)..wide(blocks[self.last].code.end);
        let code = &self.f.code;
        let mut code = code[inside].iter().chain(&code[blocks[0].range()]);
        code.find(|c| c.0 == v).map(|c| c.1)
    }

    fn constant(&self, v: Val) -> Option<i64> {
        match self.defined(v)? {
            Inst::Num(n) => Some(n),
            _ => None,
        }
    }

    /// A small whole number as a double. These add up exactly in any order.
    fn whole(&self, v: Val) -> Option<f64> {
        let x = f64::from_bits(self.constant(v)?.cast_unsigned());
        (x.fract() == 0.0 && x.abs() < 1024.0 && x.to_bits() != (-0.0_f64).to_bits()).then_some(x)
    }

    /// What a step adds to a parameter.
    fn added(&self, p: Val, next: Val) -> Option<Val> {
        let Inst::Binary(Bin::Add, a, b) = self.defined(next)? else {
            return None;
        };
        let (a, b) = (self.resolve(a), self.resolve(b));
        if a == p {
            Some(b)
        } else {
            (b == p).then_some(a)
        }
    }

    fn parameter(&mut self, p: Val, next: Val, start: Val) -> Option<Lane> {
        if next == p {
            return Some(Same(p));
        }
        let item = self.added(p, next)?;
        let repr = self.f.repr[p.index()];
        if repr != Repr::DOUBLE {
            // It can't get large enough to wrap.
            let start = self.constant(start)?;
            let small = u32::try_from(start).is_ok() && self.constant(item)? == 1;
            return (small && (repr == Repr::WORD || repr.exact() || repr == Repr::NUMERAL))
                .then_some(Step(p));
        }
        if let (Some(step), Some(_)) = (self.whole(item), self.whole(start)) {
            let first = narrow(self.f.literals.len());
            let steps = (0..self.lanes).map(|k| (step * f64::from(k)).to_bits().cast_signed());
            self.f.literals.extend(steps);
            let steps = Inst::Literal(first, self.lanes.into());
            let steps = self.push(steps, Repr::of(list_of(F64)?));
            let zero = self.number(0);
            let steps = self.push(Inst::Read(steps, zero, 0), Repr::DOUBLES);
            let p = self.repeat(p);
            let all = self.push(Inst::Binary(Bin::Add, p, steps), Repr::DOUBLES);
            return Some(Wide(all, 0));
        }
        let result = next;
        self.parts.sums.push(Sum {
            param: p,
            result,
            item,
        });
        Some(Gone)
    }

    fn fresh(&mut self, repr: Repr) -> Val {
        let v = Val::new(self.f.repr.len());
        self.f.repr.push(repr);
        self.values.push((v, 0));
        v
    }

    /// Append to the code between the tests.
    fn scalar(&mut self, inst: Inst, repr: Repr) -> Val {
        let v = self.fresh(repr);
        self.parts.code.push((v, inst));
        v
    }

    /// Append to the code after the tests.
    fn push(&mut self, inst: Inst, repr: Repr) -> Val {
        let v = self.fresh(repr);
        self.parts.body.push((v, inst));
        v
    }

    fn number(&mut self, n: u8) -> Val {
        self.scalar(Inst::Num(n.into()), Repr::NUMERAL)
    }

    /// A value without an entry comes from outside the loop.
    fn lane(&self, v: Val) -> Lane {
        let v = self.resolve(v);
        let lane = self.parts.lanes.iter().rev().find(|l| l.0 == v);
        lane.map_or(Same(v), |l| l.1)
    }

    /// A vector with the same item in each lane.
    fn repeat(&mut self, v: Val) -> Val {
        self.push(Inst::Binary(Bin::To, v, v), self.wide)
    }

    fn vector(&mut self, v: Val) -> Option<(Val, u16)> {
        match self.lane(v) {
            Wide(v, most) => Some((v, most)),
            Same(v) if self.wide == Repr::DOUBLES => Some((self.repeat(v), 0)),
            Same(v) => {
                let most = match self.constant(v) {
                    Some(n) => u16::try_from(n).ok()?,
                    None if self.f.repr[v.index()] == Repr::U8 => 255,
                    None => return None,
                };
                Some((self.repeat(v), most))
            }
            Step(_) | Gone => None,
        }
    }

    /// An index in the last lane.
    fn ahead(&mut self, v: Val) -> Val {
        if let Some(&(_, end)) = self.parts.ends.iter().find(|e| e.0 == v) {
            return end;
        }
        let by = self.number(self.lanes - 1);
        let end = self.scalar(Inst::Binary(Bin::Add, v, by), self.f.repr[v.index()]);
        self.parts.ends.push((v, end));
        end
    }

    /// Test that something stays below a limit that doesn't change.
    fn below(&mut self, op: Bin, end: Val, limit: Val) {
        self.test(op, end, limit);
        self.limit(op, end, limit);
    }

    /// Count how many more steps keep an index below a limit.
    fn limit(&mut self, op: Bin, end: Val, limit: Val) {
        let mut room = self.scalar(Inst::Binary(Bin::Sub, limit, end), Repr::WORD);
        if op == Bin::Le {
            let one = self.number(1);
            room = self.scalar(Inst::Binary(Bin::Add, room, one), Repr::WORD);
        }
        if let Some(old) = self.parts.room {
            room = self.scalar(Inst::Binary(Bin::Min, old, room), Repr::WORD);
        }
        self.parts.room = Some(room);
        self.parts.bounded.push(end);
    }

    fn test(&mut self, op: Bin, a: Val, b: Val) {
        let test = self.scalar(Inst::Binary(op, a, b), Repr::BOOL);
        self.parts.tests.push((self.parts.code.len(), test));
    }

    /// Test that a comparison holds in every lane.
    fn agree(&mut self, op: Bin, a: Val, b: Val) -> Option<()> {
        if self.f.repr[a.index()] == Repr::DOUBLE {
            return None;
        }
        let (op, a, b) = match (op, self.lane(a), self.lane(b)) {
            (_, Same(a), Same(b))
            | (_, Step(a), Step(b))
            | (Bin::Ge | Bin::Gt, Step(a), Same(b))
            | (Bin::Lt | Bin::Le, Same(a), Step(b)) => {
                self.test(op, a, b);
                return Some(());
            }
            (Bin::Ne, Step(a), Same(b)) if self.constant(b) == Some(0) => {
                self.test(Bin::Gt, a, b);
                return Some(());
            }
            (Bin::Lt | Bin::Le, Step(a), Same(b)) => (op, a, b),
            (Bin::Ge, Same(a), Step(b)) => (Bin::Le, b, a),
            // Usually the index hasn't got there yet.
            (Bin::Ne, Step(a), Same(b)) | (Bin::Gt | Bin::Ne, Same(b), Step(a)) => (Bin::Lt, a, b),
            _ => return None,
        };
        let end = self.ahead(a);
        self.below(op, end, b);
        Some(())
    }

    /// Add the lanes to a sum in order, which gives the result a new number.
    fn add(&mut self, sum: usize) -> Option<Lane> {
        let Sum {
            param,
            result,
            item,
        } = self.parts.sums[sum];
        let (item, _) = self.vector(item)?;
        let total = self.push(Inst::Binary(Bin::Add, param, item), Repr::DOUBLE);
        self.parts.joined.push((result, total));
        self.parts.lanes.push((total, Gone));
        Some(Gone)
    }

    fn instruction(&mut self, v: Val, inst: Inst) -> Option<Lane> {
        let repr = self.f.repr.get(v.index()).copied().unwrap_or_default();
        Some(match inst {
            Inst::Num(_) | Inst::Global(_) if repr == Repr::DOUBLE => Same(self.push(inst, repr)),
            Inst::Num(_) | Inst::Global(_) => Same(self.scalar(inst, repr)),
            Inst::Length(list) => match self.lane(list) {
                Same(list) => Same(self.scalar(Inst::Length(list), repr)),
                _ => return None,
            },
            Inst::Read(list, at, _) | Inst::MoveItem(list, at) => {
                let list = self.list(list)?;
                let (at, repr) = match self.lane(at) {
                    Same(at) if repr == Repr::DOUBLE => (at, repr),
                    Step(at) => (at, self.wide),
                    _ => return None,
                };
                self.parts.reads.push((list, at));
                let v = self.push(Inst::Read(list, at, 0), repr);
                if repr == self.wide {
                    Wide(v, 255)
                } else {
                    Same(v)
                }
            }
            Inst::Store(list, at, x, _) => {
                let list = self.list(list)?;
                let Step(at) = self.lane(at) else {
                    return None;
                };
                let (x, _) = self.vector(x)?;
                self.parts.stores.push((list, at));
                self.push(Inst::Store(list, at, x, 0), repr);
                Gone
            }
            Inst::Binary(op, ..) if op.compares() => return None,
            Inst::Binary(op, a, b) => self.binary(op, a, b, repr)?,
            _ => return None,
        })
    }

    /// A list of doubles or bytes, the same in every lane.
    fn list(&self, list: Val) -> Option<Val> {
        let Same(list) = self.lane(list) else {
            return None;
        };
        let ty = self.f.repr[list.index()].ty();
        let ty = payload(ty).unwrap_or(ty);
        let same = match self.wide {
            Repr::SHORTS => matches!(ty, BYTES | TEXT),
            _ => item(ty) == Some(F64),
        };
        same.then_some(list)
    }

    fn binary(&mut self, op: Bin, a: Val, b: Val, repr: Repr) -> Option<Lane> {
        let from = [a, b];
        let lanes = (self.lane(a), self.lane(b));
        if repr == Repr::DOUBLE {
            if let (Same(a), Same(b)) = lanes {
                return Some(Same(self.push(Inst::Binary(op, a, b), repr)));
            }
            matches!(op, Bin::Add | Bin::Sub | Bin::Mul | Bin::Div).then_some(())?;
            let (a, b) = (self.vector(a)?.0, self.vector(b)?.0);
            return Some(Wide(self.push(Inst::Binary(op, a, b), Repr::DOUBLES), 0));
        }
        if matches!(lanes, (Wide(..), _) | (_, Wide(..))) {
            // Nothing turns doubles into numbers yet.
            (self.wide == Repr::SHORTS).then_some(())?;
            return self.numbers(op, a, b, repr);
        }
        let (a, b) = match (op, lanes) {
            (_, (Same(_), Same(_))) if self.f.repr[a.index()] == Repr::DOUBLE => return None,
            (_, (Same(a), Same(b))) => {
                return Some(Same(self.scalar(Inst::Binary(op, a, b), repr)));
            }
            (Bin::Add, (Step(a), Same(b)) | (Same(a), Step(b))) => (a, b),
            (Bin::Min | Bin::Max, (Step(a), Same(b)) | (Same(b), Step(a))) => {
                return Some(self.within(op, a, b));
            }
            (Bin::To, (Step(a), _)) => (a, a),
            (Bin::Sub, (Step(a), Same(b))) if repr == Repr::NAT => {
                // A smaller number would give zero more than once.
                self.test(Bin::Ge, a, b);
                (a, b)
            }
            _ => return None,
        };
        let v = self.scalar(Inst::Binary(op, a, b), repr);
        // A parameter counts from a small number, so it can't get near the end.
        let small = |v| self.constant(v).is_some_and(|n| u32::try_from(n).is_ok());
        let near = op == Bin::Add && self.resolve(from[0]) == a && small(self.resolve(from[1]));
        if repr == Repr::WORD && !near {
            self.grows(v);
        } else if repr.wraps() && repr != Repr::WORD {
            return None;
        }
        Some(Step(v))
    }

    /// Test that a sum of words doesn't wrap between the lanes.
    fn grows(&mut self, v: Val) {
        let end = self.ahead(v);
        self.test(Bin::Le, v, end);
        self.parts.wraps.push(end);
    }

    /// An index that `min` or `max` doesn't change, which a test checks.
    fn within(&mut self, op: Bin, a: Val, b: Val) -> Lane {
        if op == Bin::Min {
            let end = self.ahead(a);
            self.below(Bin::Le, end, b);
        } else {
            self.test(Bin::Ge, a, b);
        }
        Step(a)
    }

    /// Arithmetic with numbers that fit 16 bits, whatever type they have.
    fn numbers(&mut self, op: Bin, a: Val, b: Val, repr: Repr) -> Option<Lane> {
        if op == Bin::Mul && self.small(a).is_some() && self.small(b).is_none() {
            return self.numbers(op, b, a, repr);
        }
        let (a, large) = self.vector(a)?;
        let (v, most) = if op == Bin::To {
            (a, large)
        } else if let Some((op, by)) = self.shift(op, b) {
            let n = self.scalar(Inst::Num(by.into()), Repr::NUMERAL);
            let v = self.push(Inst::Binary(op, a, n), self.wide);
            (v, limit(op, large, by)?)
        } else {
            let (b, other) = self.vector(b)?;
            match op {
                Bin::Shl | Bin::Shr => return None,
                // Only naturals stop at zero.
                Bin::Sub if repr != Repr::NAT => return None,
                _ => {}
            }
            let v = self.push(Inst::Binary(op, a, b), self.wide);
            (v, limit(op, large, other)?)
        };
        if repr != Repr::U8 || most <= 255 {
            return Some(Wide(v, most));
        }
        let mask = self.push(Inst::Num(255), Repr::NUMERAL);
        let mask = self.repeat(mask);
        let v = self.push(Inst::Binary(Bin::And, v, mask), self.wide);
        Some(Wide(v, 255))
    }

    /// A constant that fits 16 bits.
    fn small(&self, v: Val) -> Option<u16> {
        match self.lane(v) {
            Same(v) => u16::try_from(self.constant(v)?).ok(),
            _ => None,
        }
    }

    /// The shift by a constant that does the same.
    fn shift(&self, op: Bin, by: Val) -> Option<(Bin, u16)> {
        let by = self.small(by)?;
        let power = || u16::try_from(by.is_power_of_two().then(|| by.trailing_zeros())?).ok();
        match op {
            Bin::Shl | Bin::Shr => (by < 16).then_some((op, by)),
            Bin::Div => Some((Bin::Shr, power()?)),
            Bin::Mul => Some((Bin::Shl, power()?)),
            _ => None,
        }
    }

    /// How many more steps are safe. A word without another limit still can't wrap.
    fn room(&mut self) -> Option<Val> {
        for end in std::mem::take(&mut self.parts.wraps) {
            if !self.parts.bounded.contains(&end) {
                let most = self.scalar(Inst::Num(-1), Repr::WORD);
                self.limit(Bin::Lt, end, most);
            }
        }
        self.parts.room
    }

    /// Repeat the new step for as long as the tests would hold. `args` are the
    /// parameters after one step.
    fn steps(&mut self, header: &Block, index: Val, args: &[Val]) -> Option<Steps> {
        let Step(index) = self.lane(index) else {
            return None;
        };
        let first = narrow(self.f.repr.len());
        let (mut moved, mut enter, mut next) = (vec![], vec![], vec![]);
        for (p, &arg) in header.params().zip(args) {
            if arg != p {
                moved.push((p, self.fresh(self.f.repr[p.index()])));
                enter.push(p);
                next.push(arg);
            }
        }
        let params = first..narrow(self.f.repr.len());
        let mut inner = Inner {
            code: vec![],
            moved,
        };
        let counter = inner.to(index);
        let exit = header.params().map(|p| inner.to(p)).collect();
        self.fill(&mut inner);
        for v in &mut next {
            *v = self.reach(&mut inner, *v);
        }
        self.parts.body = inner.code;
        let room = self.room()?;
        let end = self.scalar(Inst::Binary(Bin::Add, index, room), Repr::WORD);
        let test = self.scalar(Inst::Binary(Bin::Lt, counter, end), Repr::BOOL);
        Some(Steps {
            params,
            test,
            enter,
            next,
            exit,
        })
    }

    /// Move the new step to the inner loop.
    fn fill(&mut self, inner: &mut Inner) {
        let body = std::mem::take(&mut self.parts.body);
        for &(v, inst) in &body {
            // A vector with one item from outside stays the same in every step.
            if let Inst::Binary(Bin::To, x, _) = inst
                && body.iter().all(|c| c.0 != x)
                && self.reach(inner, x) == x
            {
                self.parts.code.push((v, inst));
            } else {
                self.place(inner, v, inst);
            }
        }
    }

    /// Append an instruction to the inner loop after those that it needs.
    fn place(&mut self, inner: &mut Inner, v: Val, mut inst: Inst) {
        inst.rename(|x| self.reach(inner, x));
        inner.code.push((v, inst));
    }

    /// The value in the inner loop. Compute an index just before its first use.
    fn reach(&mut self, inner: &mut Inner, v: Val) -> Val {
        let known = inner.to(v);
        let found = self.parts.code.iter().find(|c| c.0 == v);
        let Some(&(_, mut inst)) = found.filter(|_| known == v) else {
            return known;
        };
        let mut changes = false;
        inst.rename(|x| {
            let new = self.reach(inner, x);
            changes |= new != x;
            new
        });
        if !changes {
            return v;
        }
        // The first step has tested that a difference isn't negative.
        let repr = match inst {
            Inst::Binary(Bin::Sub, ..) => Repr::WORD,
            _ => self.f.repr[v.index()],
        };
        let new = self.fresh(repr);
        inner.code.push((new, inst));
        inner.moved.push((v, new));
        new
    }

    /// Put the tests and the new step between the header and the old step. Each
    /// failed test needs a block of its own, because the arm of a branch can't be
    /// a join. Both steps go to a new block after the loop, which jumps back.
    fn splice(&mut self, header: &Block, steps: Steps) {
        let (f, at, last) = (&mut *self.f, self.header + 1, self.last);
        let Parts {
            tests,
            mut code,
            mut body,
            ..
        } = std::mem::take(&mut self.parts);
        let inner = at + tests.len() + 1;
        let single = inner + 3 + tests.len();
        let back = BlockId::new(last + 1 + single - at);
        renumber(f, at, last, single - at);
        let ready = narrow(code.len());
        code.append(&mut body);
        let start = f.blocks[at].code.start;
        let (before, added) = (start + ready, start + narrow(code.len()));
        let mut blocks: Vec<Block> = Vec::with_capacity(single - at);
        let mut block = |params, to, end| {
            let code = blocks.last().map_or(start, |b| b.code.end)..to;
            blocks.push(Block { params, code, end });
        };
        for (i, &(end, test)) in tests.iter().enumerate() {
            let [next, other] = [at + i + 1, inner + 3 + i].map(BlockId::new);
            block(0..0, start + narrow(end), End::Branch(test, next, other));
        }
        let [repeat, step, done] = [0, 1, 2].map(|n| BlockId::new(inner + n));
        let enter = End::Jump(repeat, f.arguments(steps.enter));
        block(0..0, before - 1, enter);
        block(steps.params, before, End::Branch(steps.test, step, done));
        block(0..0, added, End::Jump(repeat, f.arguments(steps.next)));
        block(0..0, added, End::Jump(back, f.arguments(steps.exit)));
        let other = End::Jump(BlockId::new(single), f.arguments([]));
        for _ in &tests {
            block(0..0, added, other);
        }
        insert(f, at, code);
        let back = again(f, header, self.header, last);
        self.values.resize(f.repr.len(), (Val::NONE, 0));
        f.blocks.insert(last + 1, back);
        f.blocks.splice(at..at, blocks);
        f.vectors = true;
    }
}

/// Put code before that of a block.
fn insert(f: &mut Ssa, block: usize, code: Vec<(Val, Inst)>) {
    let start = f.blocks[block].range().start;
    let added = narrow(code.len());
    for b in &mut f.blocks[block..] {
        b.code = b.code.start + added..b.code.end + added;
    }
    f.code.splice(start..start, code);
}

/// A block after the last one that goes back to the header with its parameters.
fn again(f: &mut Ssa, block: &Block, header: usize, last: usize) -> Block {
    let code = f.blocks[last].code.end;
    let first = narrow(f.repr.len());
    for p in block.params() {
        f.repr.push(f.repr[p.index()]);
    }
    let params = first..narrow(f.repr.len());
    let args = f.arguments(params.clone().map(|n| Val::new(wide(n))));
    Block {
        params,
        code: code..code,
        end: End::Jump(BlockId::new(header), args),
    }
}

/// Make room for this many blocks before a loop's first step and for one after its
/// last block, which that then jumps to.
fn renumber(f: &mut Ssa, first: usize, last: usize, count: usize) {
    f.move_targets(last, 1);
    f.move_targets(first, count);
    if let End::Jump(to, _) = &mut f.blocks[last].end {
        *to = BlockId::new(last + 1 + count);
    }
}

/// The largest result for operands up to `x` and `y`, if it fits 16 bits.
fn limit(op: Bin, x: u16, y: u16) -> Option<u16> {
    Some(match op {
        Bin::Add => x.checked_add(y)?,
        Bin::Mul => x.checked_mul(y)?,
        Bin::Shl => x.checked_mul(1 << y)?,
        Bin::Shr => x >> y,
        Bin::Sub => x,
        Bin::Min | Bin::And => x.min(y),
        Bin::Max => x.max(y),
        Bin::Or | Bin::Xor => u16::MAX.checked_shr((x | y).leading_zeros()).unwrap_or(0),
        _ => return None,
    })
}

/// The opposite of a comparison of integers.
const fn opposite(op: Bin) -> Option<Bin> {
    Some(match op {
        Bin::Lt => Bin::Ge,
        Bin::Ge => Bin::Lt,
        Bin::Le => Bin::Gt,
        Bin::Gt => Bin::Le,
        Bin::Eq => Bin::Ne,
        Bin::Ne => Bin::Eq,
        _ => return None,
    })
}
