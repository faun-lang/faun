//! In a pure recurrence, earlier terms are available in registers. A step
//! can combine them with wrapping arithmetic in any order.
use super::x86::{RAX, Rm};
use super::{Bin, Code, End, FILL, Inst, Loc, REGS, SET, Ssa, patch, wide};

type Operation = (Bin, usize, usize);

impl Code {
    pub(super) fn carry(&mut self, id: usize, body: &Ssa) -> Option<()> {
        let [guard, seed, next, join] = body.blocks.as_slice() else {
            return None;
        };
        let (
            End::Branch(condition, 1, 2),
            End::Jump(3, init),
            End::Jump(3, result),
            End::Return(output),
        ) = (&guard.end, &seed.end, &next.end, &join.end)
        else {
            return None;
        };
        if !join.code.is_empty() || join.param != Some(*output) {
            return None;
        }
        if body.arity == 3 && *init < 3 && seed.code.is_empty() {
            return self.fill(id, body, *condition, *init, *result);
        }
        let [
            (limit, Inst::Num(k)),
            (test, Inst::Binary(Bin::Ult, 0, bound)),
        ] = body.code[guard.range()]
        else {
            return None;
        };
        if body.arity != 1 || limit != wide(bound) || test != *condition {
            return None;
        }
        let constant = match body.code[seed.range()] {
            [] if *init == 0 => None,
            [(value, Inst::Num(n))] if value == *init => Some(n),
            _ => return None,
        };
        let width = usize::try_from(k)
            .ok()
            .filter(|n| (1..REGS.len()).contains(n))?;
        let (ops, answer) = step(id, body, width, *result)?;
        self.emit_loop(u8::try_from(k).unwrap(), constant, &ops, answer);
        Some(())
    }

    // A tail call carrying the same list, an advancing index and an
    // unchanged stride can use one check for the guard and the store.
    fn fill(
        &mut self,
        id: usize,
        body: &Ssa,
        condition: usize,
        list: usize,
        result: usize,
    ) -> Option<()> {
        let [
            (len, Inst::Length(xs)),
            (test, Inst::Binary(Bin::Ge, index, bound)),
        ] = body.code[body.blocks[0].range()]
        else {
            return None;
        };
        let [
            (flag, Inst::Num(value)),
            (updated, Inst::Call(SET, set)),
            (next, Inst::Binary(Bin::Add, at, stride)),
            (answer, Inst::Call(target, args)),
        ] = &body.code[body.blocks[2].range()]
        else {
            return None;
        };
        let stride = wide(*stride);
        let set = set.get(&body.operands);
        let args = args.get(&body.operands);
        if test != condition
            || len != wide(bound)
            || xs != list
            || *at != index
            || *target != id
            || *answer != result
            || set != &[list, wide(index), *flag]
            || args.get(list) != Some(updated)
            || args.get(wide(index)) != Some(next)
            || args.get(stride) != Some(&stride)
        {
            return None;
        }
        self.homes.fixed();
        self.frame = false;
        self.out.extend([0xb1, u8::try_from(*value).ok()?]); // mov cl,flag
        self.call(FILL, &[list, wide(index), stride], true, None, 0, None);
        Some(())
    }

    fn emit_loop(&mut self, width: u8, constant: Option<i64>, ops: &[Operation], answer: usize) {
        // Slot zero counts steps left. Slot d holds the value d steps ago.
        self.homes.fixed();
        let slot = |d: usize| Loc::Reg(REGS[d]);
        match constant {
            Some(n) => self.number(RAX, n),
            None => self.copy(Loc::Reg(RAX), slot(0)),
        }
        self.group(5, Rm::Reg(REGS[0]), i32::from(width));
        self.out.extend([0x73, 1, 0xc3]); // return on borrow
        for d in 1..=width {
            self.number(
                REGS[usize::from(d)],
                constant.unwrap_or_else(|| i64::from(width - d)),
            );
        }
        let start = self.out.len();
        let width = usize::from(width);
        for (i, (op, a, b)) in ops.iter().copied().enumerate() {
            self.binary(op, a, b, width + 1 + i);
        }
        self.copy(Loc::Reg(RAX), slot(answer));
        for d in (2..=width).rev() {
            self.copy(slot(d), slot(d - 1));
        }
        self.copy(slot(1), Loc::Reg(RAX));
        self.group(5, Rm::Reg(REGS[0]), 1);
        self.out.extend([0x0f, 0x83]); // loop on no borrow
        let at = self.out.len();
        self.out.extend([0, 0, 0, 0, 0xc3]);
        patch(&mut self.out, at, start);
    }
}

// Every recursive call must refer to a seeded or earlier value. The only
// other work allowed in a step is arithmetic on those values.
fn step(id: usize, body: &Ssa, width: usize, result: usize) -> Option<(Vec<Operation>, usize)> {
    let mut numbers = vec![None; body.types.len()];
    let mut offsets = vec![None; body.types.len()];
    let mut slots = vec![None; body.types.len()];
    let mut ops = vec![];
    let mut calls = 0;
    for (value, inst) in &body.code[body.blocks[2].range()] {
        match inst {
            Inst::Num(n) => numbers[*value] = usize::try_from(*n).ok(),
            Inst::Binary(Bin::Sub, 0, x) => offsets[*value] = numbers[wide(*x)],
            Inst::Call(target, args) if *target == id => {
                let [index] = args.get(&body.operands)[..] else {
                    return None;
                };
                let distance = offsets[index]?;
                if !(1..=width).contains(&distance) {
                    return None;
                }
                calls += 1;
                slots[*value] = Some(distance);
            }
            Inst::Binary(op @ (Bin::Add | Bin::Sub | Bin::Mul), a, b) => {
                ops.push((*op, slots[wide(*a)]?, slots[wide(*b)]?));
                slots[*value] = Some(width + ops.len());
            }
            _ => return None,
        }
    }
    let answer = slots[result]?;
    if calls < 2 || answer <= width || width + ops.len() >= REGS.len() {
        return None;
    }

    Some((ops, answer))
}
