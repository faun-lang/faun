//! A uniform builder repeats the same child at depth n - 1. An additive
//! reader needs only its previous result and the current depth.

use super::{Data, Front};
use crate::check::{BOOL, DATA, INT};
use crate::{Bin, End, Inst, Ssa, lower::unpack, wide};
use Bin::{Add, Eq, Mul, Sub};
use Inst::{Alloc, Argc, Binary, Call, Field, Num};

#[derive(Clone, Copy)]
pub(super) enum Fact {
    Repeat,
    Uniform,
    Offset,
    Fold(u32, i64, i64), // child traversals, label coefficient, constant
    Select(usize, usize),
    Chain,
    Progression(i64),
    Head,
    Accumulate,
}
use Fact::{Accumulate, Chain, Fold, Head, Offset, Progression, Repeat, Select, Uniform};

impl Ssa {
    pub(super) fn inst(&self, v: usize) -> Option<Inst> {
        if v < self.arity {
            return None;
        }
        self.code
            .iter()
            .rev()
            .find(|&&(id, _)| id == v)
            .map(|&(_, inst)| inst)
    }

    pub(super) fn call_args(&self, v: usize) -> Option<(usize, &[usize])> {
        let Call(id, args) = self.inst(v)? else {
            return None;
        };
        Some((id, args.get(&self.operands)))
    }

    fn node(&self, v: usize) -> Option<&[usize]> {
        let Alloc(args, _) = self.inst(v)? else {
            return None;
        };
        Some(args.get(&self.operands))
    }

    fn num(&self, v: usize) -> Option<i64> {
        let Num(n) = self.inst(v)? else { return None };
        Some(n)
    }

    fn arms(&self, body: usize) -> Option<(usize, usize, usize)> {
        let End::Branch(test, 1, no) = self.blocks[0].end else {
            return None;
        };
        let join = self.blocks.len() - 1;
        let End::Jump(a, yes) = self.blocks[no - 1].end else {
            return None;
        };
        let End::Jump(b, no) = self.blocks[join - 1].end else {
            return None;
        };
        (a == join
            && b == join
            && self.blocks[join].param == Some(body)
            && self.blocks[join].range().is_empty())
        .then_some((test, yes, no))
    }

    pub(super) fn case(&self, body: usize) -> Option<(usize, usize)> {
        let (0, node, empty) = self.arms(body)? else {
            return None;
        };
        (self.blocks[0].range().is_empty() && matches!(self.inst(self.arity), Some(Field(0, 0))))
            .then_some((empty, node))
    }

    // An unused local can still fail or diverge. Summaries must account
    // for every instruction except the fields unpacked by a pattern.
    fn complete(&self) -> bool {
        if self.types.len() > 64 {
            return false;
        }
        let mut used = 0u64;
        for block in &self.blocks {
            match block.end {
                End::Return(v) | End::Jump(_, v) | End::Branch(v, ..) => used |= 1 << v,
                _ => return false,
            }
        }
        for &(v, inst) in self.code.iter().rev() {
            if !matches!(inst, Field(..) | Inst::Recycle(_) | Inst::Retain(_)) && used >> v & 1 == 0
            {
                return false;
            }
            inst.inputs(&self.operands, |x| used |= 1 << x);
        }
        true
    }

    fn decrement(&self, v: usize) -> bool {
        matches!(self.inst(v), Some(Binary(Sub | Bin::NatSub, 0, one)) if self.num(wide(one)) == Some(1))
    }

    // The source recursion tests for zero. Linux argc fits a signed int.
    fn positive(&self, v: usize) -> bool {
        match self.inst(v) {
            Some(Argc | Num(1..)) => true,
            Some(Binary(Mul, x, y)) => {
                matches!(self.inst(wide(x)), Some(Argc))
                    && matches!(self.num(wide(y)), Some(1..=2_147_483_647))
            }
            _ => false,
        }
    }

    fn levels(&mut self, n: usize, width: u32, a: i64, b: i64) -> usize {
        let zero = self.int(0);
        let (header, i) = self.loop_start(n, zero, (zero, INT), None);
        let acc = i + 1;
        let k = self.int(i64::from(width));
        let sub = self.binary(Mul, acc, k, INT);
        let weight = self.int(a);
        let term = self.binary(Mul, i, weight, INT);
        let c = self.int(a.wrapping_add(b));
        let here = self.binary(Add, term, c, INT);
        let total = self.binary(Add, sub, here, INT);
        self.loop_end(header, i, total, None);
        acc
    }
}

impl Front<'_, '_> {
    fn known(&self, id: usize) -> Option<Fact> {
        *self.facts.get(id)?
    }

    pub(super) fn fact(&mut self, id: usize, arity: usize, body: usize) -> Option<Fact> {
        let data = self.data?;
        let s = &self.ssa;
        if !s.complete() {
            return None;
        }
        if s.blocks.len() == 1 && arity == 1 {
            if s.node(body)
                .is_some_and(|fields| fields.iter().all(|&v| v == 0))
            {
                return Some(Repeat);
            }
            return self.compose(body, &mut 64);
        }
        if let Some((empty, node)) = s.case(body) {
            if arity == 1 && !matches!(self.types.root(self.instances[id].result), INT | super::NAT)
            {
                return None;
            }
            return case(s, data, id, arity, empty, node);
        }
        let (test, base, step) = s.arms(body)?;
        let Binary(Eq, 0, z) = s.inst(test)? else {
            return None;
        };
        if s.blocks.len() != 4 || s.num(wide(z)) != Some(0) {
            return None;
        }
        if arity == 1 && s.num(base) == Some(0) {
            let child = |v| matches!(s.call_args(v), Some((f, &[n])) if f == id && s.decrement(n));
            if let Some((f, &[v])) = s.call_args(step) {
                return (matches!(self.known(f), Some(Repeat)) && child(v)).then_some(Uniform);
            }
            return s
                .node(step)?
                .iter()
                .enumerate()
                .all(|(i, &v)| {
                    if data.mask & (1 << i) == 0 {
                        v == 0
                    } else {
                        child(v)
                    }
                })
                .then_some(Uniform);
        }
        let (f, args) = s.call_args(step)?;
        if f != id || !data.mask.is_power_of_two() || !s.decrement(*args.first()?) {
            return None;
        }
        let (node, fact) = match *args {
            [_, v] if base == 1 => (v, Chain),
            [_, next, v] if base == 2 => {
                let Binary(Add, 1, by) = s.inst(next)? else {
                    return None;
                };
                (v, Progression(s.num(wide(by))?))
            }
            _ => return None,
        };
        s.node(node)?
            .iter()
            .enumerate()
            .all(|(i, &v)| v == base - usize::from(data.mask & (1 << i) == 0))
            .then_some(fact)
    }

    fn compose(&self, v: usize, budget: &mut u8) -> Option<Fact> {
        *budget = budget.checked_sub(1)?;
        let s = &self.ssa;
        if let Binary(Add, l, r) = s.inst(v)? {
            let Fold(width, a, b) = self.compose(wide(l), budget)? else {
                return None;
            };
            let Fold(other, weight, bias) = self.compose(wide(r), budget)? else {
                return None;
            };
            return (width == other).then_some(Fold(
                width,
                a.wrapping_add(weight),
                b.wrapping_add(bias),
            ));
        }
        let (target, &[arg]) = s.call_args(v)? else {
            return None;
        };
        let Fold(width, a, b) = self.known(target)? else {
            return None;
        };
        if arg == 0 {
            return Some(Fold(width, a, b));
        }
        let (map, &[0, by]) = s.call_args(arg)? else {
            return None;
        };
        matches!(self.known(map), Some(Offset)).then_some(Fold(
            width,
            a,
            b.wrapping_add(s.num(by)?.wrapping_mul(a)),
        ))
    }

    // A partly rebuilt tree can still have equal children.
    pub(super) fn share(&mut self, id: usize, body: usize) -> Option<usize> {
        let Fold(2, weight, bias) = self.known(id)? else {
            return None;
        };
        let data = self.data?;
        let s = &mut self.ssa;
        s.case(body)?;
        let (left, right, label) = match data.mask {
            0b011 => (1, 2, 3),
            0b101 => (1, 3, 2),
            0b110 => (2, 3, 1),
            _ => return None,
        };
        s.begin();
        s.arity = 1;
        s.value(DATA);
        Some(s.branch(0, INT, |s, present| {
            if !present {
                return s.int(0);
            }
            unpack(s, data);
            let same = s.binary(Eq, left, right, BOOL);
            let a = s.call(id, &[left], INT);
            let b = s.branch(
                same,
                INT,
                |s, equal| if equal { a } else { s.call(id, &[right], INT) },
            );
            let mut sum = s.binary(Add, a, b, INT);
            if weight != 0 {
                let w = s.int(weight);
                let term = s.binary(Mul, label, w, INT);
                sum = s.binary(Add, sum, term, INT);
            }
            let c = s.int(bias);
            s.binary(Add, sum, c, INT)
        }))
    }

    pub(super) fn fuse(&mut self, body: usize) -> Option<usize> {
        let s = &self.ssa;
        if s.blocks.len() != 1 || s.code.last()?.0 != body {
            return None;
        }
        let (target, args) = s.call_args(body)?;
        let &input = args.first()?;
        let (builder, inputs) = s.call_args(input)?;
        let n = *inputs.first()?;
        let pair = (self.known(target)?, self.known(builder)?);
        if let (Fold(width, a, b), Select(left, right)) = pair {
            let fields = s.node(n)?;
            let (x, y) = (fields[left], fields[right]);
            let depth = |v| {
                let (f, &[count]) = s.call_args(v)? else {
                    return None;
                };
                matches!(self.known(f), Some(Uniform)).then_some(count)
            };
            let (yes, no, test) = (depth(x)?, depth(y)?, inputs[1]);
            let moved = [x, y, n, input, body];
            if x == y
                || s.code.iter().any(|&(v, op)| {
                    !moved.contains(&v)
                        && !matches!(
                            op,
                            Argc | Num(_)
                                | Binary(
                                    Add | Sub | Mul | Eq | Bin::Lt | Bin::Gt | Bin::Le | Bin::Ge,
                                    ..
                                )
                        )
                })
            {
                return None;
            }
            // Both children are evaluated. Keep the original calls when
            // either depth could fail to reach zero.
            let s = &mut self.ssa;
            let mut slow = Vec::with_capacity(moved.len());
            s.code.retain(|&item| {
                if !moved.contains(&item.0) {
                    return true;
                }
                slow.push(item);
                false
            });
            let zero = s.int(0);
            let p = s.binary(Bin::Ge, yes, zero, BOOL);
            let q = s.binary(Bin::Ge, no, zero, BOOL);
            let ok = s.binary(Bin::And, p, q, BOOL);
            return Some(s.branch(ok, INT, |s, fast| {
                if !fast {
                    s.code.extend_from_slice(&slow);
                    return body;
                }
                let depth = s.branch(test, INT, |_, first| if first { yes } else { no });
                s.levels(depth, width, a, b)
            }));
        }
        if !s.positive(n) {
            return None;
        }
        let at = s.code.len().checked_sub(args.len() + 1)?;
        // Only erase the call arguments and the final call. A local binding
        // inside an argument can introduce another instruction.
        if s.code[at..].iter().zip(args).any(|((v, _), arg)| v != arg) {
            return None;
        }
        let (width, a, b) = match pair {
            (Fold(width, a, b), Uniform) => (width, a, b),
            (Accumulate, Chain) if s.num(inputs[1]) == Some(0) && s.num(args[1]) == Some(0) => {
                (1, 1, 0)
            }
            (Head, Progression(step)) if s.num(inputs[2]) == Some(0) => {
                let first = inputs[1];
                let s = &mut self.ssa;
                s.code.truncate(at);
                s.types.truncate(input);
                let one = s.int(1);
                let last = s.binary(Sub, n, one, INT);
                let stride = s.int(step);
                let delta = s.binary(Mul, last, stride, INT);
                return Some(s.binary(Add, first, delta, INT));
            }
            _ => return None,
        };
        let s = &mut self.ssa;
        s.code.truncate(at);
        s.types.truncate(input);
        Some(s.levels(n, width, a, b))
    }
}

fn reader(s: &Ssa, v: usize, id: usize, seen: &mut u8, budget: &mut u8) -> Option<(i64, i64)> {
    *budget = budget.checked_sub(1)?;
    match s.inst(v)? {
        Binary(Add, left, right) => {
            let (a, b) = reader(s, wide(left), id, seen, budget)?;
            let (weight, bias) = reader(s, wide(right), id, seen, budget)?;
            Some((a.wrapping_add(weight), b.wrapping_add(bias)))
        }
        Field(0, _) => Some((1, 0)),
        Num(k) => Some((0, k)),
        Call(f, args) if f == id => {
            let Field(0, i) = s.inst(args.get(&s.operands)[0])? else {
                return None;
            };
            if *seen & (1 << i) != 0 {
                return None;
            }
            *seen |= 1 << i;
            Some((0, 0))
        }
        _ => None,
    }
}

fn case(
    s: &Ssa,
    data: Data<'_>,
    id: usize,
    arity: usize,
    empty: usize,
    node: usize,
) -> Option<Fact> {
    if s.blocks.len() == 7
        && data.fields == 2
        && data.mask == 3
        && arity == 2
        && s.num(empty) == Some(0)
    {
        let End::Branch(1, 2, 3) = s.blocks[1].end else {
            return None;
        };
        let End::Jump(4, left) = s.blocks[2].end else {
            return None;
        };
        let End::Jump(4, right) = s.blocks[3].end else {
            return None;
        };
        if s.blocks[4].param == Some(node) && matches!((left, right), (2, 3) | (3, 2)) {
            return Some(Select(left - 2, right - 2));
        }
    }
    if s.blocks.len() != 4 {
        return None;
    }
    match (arity, s.num(empty)) {
        (1, Some(0)) if matches!(s.inst(node), Some(Field(0, _))) => Some(Head),
        (1, Some(0)) => {
            let mut seen = 0;
            let (a, b) = reader(s, node, id, &mut seen, &mut 64)?;
            Some(Fold(seen.count_ones(), a, b))
        }
        (2, Some(0))
            if s.node(node)?.iter().enumerate().all(|(i, &v)| {
                if data.mask & (1 << i) == 0 {
                    matches!(s.inst(v),Some(Binary(Add,f,1)) if wide(f) == arity+i)
                } else {
                    matches!(s.call_args(v),Some((f,&[field,1])) if f==id && field==arity+i)
                }
            }) =>
        {
            Some(Offset)
        }
        (2, _) if empty == 1 => {
            let (f, &[child, acc]) = s.call_args(node)? else {
                return None;
            };
            let Field(0, i) = s.inst(child)? else {
                return None;
            };
            let Binary(Add, 1, x) = s.inst(acc)? else {
                return None;
            };
            (f == id && data.mask == 1 << i && matches!(s.inst(wide(x)), Some(Field(0, _))))
                .then_some(Accumulate)
        }
        _ => None,
    }
}
