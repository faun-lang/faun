//! In a pure recurrence, earlier terms are available in registers. A step
//! can combine them with wrapping arithmetic in any order.
use super::{Bin, Code, End, FILL, Inst, REGS, SET, Ssa, patch, wide};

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
        self.arity = 3;
        self.rax = None;
        self.frame = false;
        self.out.extend([0xb1, u8::try_from(*value).ok()?]); // mov cl,flag
        self.call(FILL, &[list, wide(index), stride], true, None, &[], None);
        Some(())
    }

    fn emit_loop(&mut self, width: u8, constant: Option<i64>, ops: &[Operation], answer: usize) {
        // Slot zero counts steps left. Slot d holds the value d steps ago.
        self.arity = 1;
        self.rax = None;
        self.out.extend([0x48, 0x8b, 0xc7]); // mov rax,rdi
        if let Some(n) = constant {
            self.number(n);
        }
        self.out.extend([0x48, 0x83, 0xef, width, 0x73, 1, 0xc3]); // sub rdi,k and return on borrow
        for d in 1..=width {
            self.number(constant.unwrap_or_else(|| i64::from(width - d)));
            self.slot(0x89, usize::from(d));
        }
        let start = self.out.len();
        for (i, (op, a, b)) in ops.iter().copied().enumerate() {
            self.binary(op, a, b, None);
            self.slot(0x89, usize::from(width) + 1 + i);
        }
        for d in (2..=usize::from(width)).rev() {
            self.slot(0x8b, d - 1);
            self.slot(0x89, d);
        }
        self.slot(0x8b, answer);
        self.slot(0x89, 1);
        self.out.extend([0x48, 0x83, 0xef, 1, 0x0f, 0x83]); // sub rdi,1 and loop on no borrow
        let at = self.out.len();
        self.out.extend([0, 0, 0, 0, 0xc3]);
        patch(&mut self.out, at, start);
    }
}

// Every recursive call must refer to a seeded or earlier value. The only
// other work allowed in a step is arithmetic on those values.
fn step(id: usize, body: &Ssa, width: usize, result: usize) -> Option<(Vec<Operation>, usize)> {
    let mut numbers = vec![None; body.values];
    let mut offsets = vec![None; body.values];
    let mut slots = vec![None; body.values];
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
