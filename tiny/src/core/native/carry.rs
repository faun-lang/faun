//! In a pure recurrence, earlier terms are available in registers. A step
//! can combine them with wrapping arithmetic in any order.
use super::x86::{RAX, Rm};
use super::{Code, Loc, REGS, host, patch};
use crate::Bin;
use crate::ssa::{End, Inst, Ssa, id as word, ix};

type Operation = (Bin, u32, u32);

impl Code {
    pub(super) fn carry(&mut self, id: usize, body: &Ssa) -> Option<()> {
        let [guard, seed, next, join] = body.blocks.as_slice() else {
            return None;
        };
        let (
            End::Branch(condition, 1, 2),
            End::Jump(3, init),
            End::Jump(3, result),
            End::Return(_),
        ) = (guard.end, seed.end, next.end, join.end)
        else {
            return None;
        };
        if !body.passes_on(3) {
            return None;
        }
        if body.arity == 3 && init < 3 && body.code(1).is_empty() {
            return self.fill(id, body, condition, init, result);
        }
        let [
            (limit, Inst::Num(k)),
            (test, Inst::Binary(Bin::Ult, 0, bound)),
        ] = *body.code(0)
        else {
            return None;
        };
        if body.arity != 1 || limit != bound || test != condition {
            return None;
        }
        let constant = match *body.code(1) {
            [] if init == 0 => None,
            [(value, Inst::Num(n))] if value == init => Some(n.get()),
            _ => return None,
        };
        let width = u8::try_from(k.get())
            .ok()
            .filter(|&n| n != 0 && usize::from(n) < REGS.len())?;
        let (ops, answer) = step(id, body, width.into(), result)?;
        self.emit_loop(width, constant, &ops, answer);
        Some(())
    }

    // A tail call carrying the same list, an advancing index and an
    // unchanged stride can use one check for the guard and the store.
    fn fill(&mut self, id: usize, body: &Ssa, test: u32, list: u32, result: u32) -> Option<()> {
        let [
            (len, Inst::Length(xs)),
            (guard, Inst::Binary(Bin::Ge, index, bound)),
        ] = *body.code(0)
        else {
            return None;
        };
        let [
            (flag, Inst::Num(value)),
            (updated, Inst::Call(set, items)),
            (next, Inst::Binary(Bin::Add, at, stride)),
            (answer, Inst::Call(target, args)),
        ] = *body.code(2)
        else {
            return None;
        };
        let args = body.operands(args);
        if (guard, len, xs, at) != (test, bound, list, index)
            || (ix(target), ix(set), answer) != (id, host::SET, result)
            || body.operands(items) != [list, index, flag]
            || args.get(ix(list)) != Some(&updated)
            || args.get(ix(index)) != Some(&next)
            || args.get(ix(stride)) != Some(&stride)
        {
            return None;
        }
        for (&to, from) in REGS.iter().zip([list, index, stride]) {
            self.moves.push((Loc::Reg(to), Loc::Reg(REGS[ix(from)])));
        }
        self.shuffle();
        self.out.extend([0xb1, u8::try_from(value.get()).ok()?]); // mov cl,flag
        self.external(0xe9, host::FILL);
        Some(())
    }

    fn emit_loop(&mut self, width: u8, constant: Option<i64>, ops: &[Operation], answer: u32) {
        // Slot zero counts steps left. Slot d holds the value d steps ago.
        let reg = |slot: u32| REGS[ix(slot)];
        self.lives.locs.clear();
        self.lives.locs.extend(REGS.map(Loc::Reg));
        let count = reg(0);
        self.copy(RAX, count);
        if let Some(n) = constant {
            self.number(RAX, n);
        }
        self.group(5, Rm::Reg(count), width.into());
        self.out.extend([0x73, 1, 0xc3]); // return on borrow
        for d in 1..=width {
            let n = constant.unwrap_or_else(|| i64::from(width - d));
            self.number(reg(d.into()), n);
        }
        let start = self.out.len();
        for (i, &(op, a, b)) in ops.iter().enumerate() {
            self.binary(op, a, b, u32::from(width) + 1 + word(i));
        }
        self.copy(RAX, reg(answer));
        for d in (2..=u32::from(width)).rev() {
            self.copy(reg(d), reg(d - 1));
        }
        self.copy(reg(1), RAX);
        self.group(5, Rm::Reg(count), 1);
        self.out.extend([0x0f, 0x83, 0, 0, 0, 0, 0xc3]); // loop on no borrow
        let at = self.out.len() - 5;
        patch(&mut self.out, at, start);
    }
}

// Every recursive call must refer to a seeded or earlier value. The only
// other work allowed in a step is arithmetic on those values.
fn step(id: usize, body: &Ssa, width: u32, result: u32) -> Option<(Vec<Operation>, u32)> {
    let mut numbers = vec![None; ix(body.values)];
    let mut offsets = vec![None; ix(body.values)];
    let mut slots = vec![None; ix(body.values)];
    let mut ops = vec![];
    let mut calls = 0;
    for &(value, inst) in body.code(2) {
        match inst {
            Inst::Num(n) => numbers[ix(value)] = u32::try_from(n.get()).ok(),
            Inst::Binary(Bin::Sub, 0, x) => offsets[ix(value)] = numbers[ix(x)],
            Inst::Call(target, args) if ix(target) == id => {
                let [index] = *body.operands(args) else {
                    return None;
                };
                let distance = offsets[ix(index)]?;
                if !(1..=width).contains(&distance) {
                    return None;
                }
                calls += 1;
                slots[ix(value)] = Some(distance);
            }
            Inst::Binary(op @ (Bin::Add | Bin::Sub | Bin::Mul), a, b) => {
                ops.push((op, slots[ix(a)]?, slots[ix(b)]?));
                slots[ix(value)] = Some(width + word(ops.len()));
            }
            _ => return None,
        }
    }
    let answer = slots[ix(result)]?;
    if calls < 2 || answer <= width || ix(width) + ops.len() >= REGS.len() {
        return None;
    }

    Some((ops, answer))
}
