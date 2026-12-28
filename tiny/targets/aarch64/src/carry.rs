//! In a pure recurrence, earlier terms are available in registers. A step
//! can combine them with wrapping arithmetic in any order.
use crate::emit::{Code, REGS};
use crate::encode::{NO_BORROW, SUBS, X0};
use crate::homes::Loc;
use faun_tiny::ssa::{Bin, End, Inst, Repr, Ssa, Val};

type Operation = (Bin, usize, usize);

impl Code {
    pub(super) fn carry(&mut self, id: usize, body: &Ssa) -> Option<()> {
        let [guard, seed, next, join] = body.blocks.as_slice() else {
            return None;
        };
        let (End::Branch(condition, ..), End::Jump(_, init), End::Jump(_, result), End::Return(_)) =
            (guard.end, seed.end, next.end, join.end)
        else {
            return None;
        };
        let (&[init], &[result]) = (body.args(init), body.args(result)) else {
            return None;
        };
        if !body.forwards(join) {
            return None;
        }
        let n = Val::new(0);
        let [
            (limit, Inst::Num(k)),
            (test, Inst::Binary(Bin::Lt, index, bound)),
        ] = body.code[guard.range()]
        else {
            return None;
        };
        if index != n || limit != bound || test != condition || body.repr[0] != Repr::WORD {
            return None;
        }
        let constant = match body.code[seed.range()] {
            [] if init == n => None,
            [(value, Inst::Num(n))] if value == init => Some(n),
            _ => return None,
        };
        let width = usize::try_from(k)
            .ok()
            .filter(|n| (1..REGS.len()).contains(n))?;
        let (ops, answer) = step(id, body, width, result)?;
        self.emit_loop(u8::try_from(k).unwrap(), constant, &ops, answer);
        Some(())
    }

    fn emit_loop(&mut self, width: u8, constant: Option<i64>, ops: &[Operation], answer: usize) {
        // Slot zero counts steps left. Slot d holds the value d steps ago.
        self.homes.fixed();
        let slot = |d: usize| Loc::Reg(REGS[d]);
        let steps = usize::from(width);
        self.ret();
        let repeat = self.back(Some(NO_BORROW));
        self.apply(SUBS, REGS[0], REGS[0], Loc::Num(1));
        self.copy(slot(1), Loc::Reg(X0));
        for d in 2..=steps {
            self.copy(slot(d), slot(d - 1));
        }
        self.copy(Loc::Reg(X0), slot(answer));
        for (i, (op, a, b)) in ops.iter().copied().enumerate().rev() {
            self.binary(op, Val::new(a), Val::new(b), Val::new(steps + 1 + i));
        }
        self.patch(repeat, self.position());
        for d in 1..=width {
            self.number(
                REGS[usize::from(d)],
                constant.unwrap_or_else(|| i64::from(width - d)),
            );
        }
        let enough = self.position();
        self.ret();
        self.jump(Some(NO_BORROW), enough);
        self.apply(SUBS, REGS[0], REGS[0], Loc::Num(width.into()));
        match constant {
            Some(n) => self.number(X0, n),
            None => self.copy(Loc::Reg(X0), slot(0)),
        }
    }
}

// Every recursive call must refer to a seeded or earlier value. The only
// other work allowed in a step is arithmetic on those values.
fn step(id: usize, body: &Ssa, width: usize, result: Val) -> Option<(Vec<Operation>, usize)> {
    let mut numbers = vec![None; body.repr.len()];
    let mut offsets = vec![None; body.repr.len()];
    let mut slots = vec![None; body.repr.len()];
    let mut ops = vec![];
    let mut calls = 0;
    for &(value, inst) in &body.code[body.blocks[2].range()] {
        let value = value.index();
        match inst {
            Inst::Num(n) => numbers[value] = usize::try_from(n).ok(),
            Inst::Binary(Bin::Sub, a, x) if a == Val::new(0) => offsets[value] = numbers[x.index()],
            Inst::Call(target, args) if target.index() == id => {
                let &[index] = body.args(args) else {
                    return None;
                };
                let distance = offsets[index.index()]?;
                if !(1..=width).contains(&distance) {
                    return None;
                }
                calls += 1;
                slots[value] = Some(distance);
            }
            Inst::Binary(op @ (Bin::Add | Bin::Sub | Bin::Mul), a, b)
                if body.repr[value] == Repr::WORD =>
            {
                ops.push((op, slots[a.index()]?, slots[b.index()]?));
                slots[value] = Some(width + ops.len());
            }
            _ => return None,
        }
    }
    let answer = slots[result.index()]?;
    if calls < 2 || answer <= width || width + ops.len() >= REGS.len() {
        return None;
    }

    Some((ops, answer))
}
