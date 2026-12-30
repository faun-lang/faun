//! Encode the helpers when Cargo builds the compiler. They use the ordinary
//! instruction encoder, and their calls stay open until a program needs them.
use super::{
    Code, EQUAL, HEAP, LESS, Loc, Mask, PRIMITIVE, REGS, RESULT, RESULTS, RETURN_ADDRESS, argument,
};
use crate::runtime::{Callee, HEAP_SLOT, Op, Routine, Step};
use faun_tiny::ssa::{Bin, Repr};
use std::fmt::Write;

/// The place of a helper's slot.
fn home(n: u8, constants: &[i64]) -> Loc {
    let slot = usize::from(n);
    if n > HEAP_SLOT {
        let id = n - HEAP_SLOT - 1;
        let small = i32::try_from(constants[usize::from(id)]);
        small.map_or_else(|_| Loc::Wide(id.into()), Loc::Num)
    } else if n == HEAP_SLOT {
        Loc::Reg(HEAP)
    } else if n == 0 {
        Loc::None
    } else if slot <= REGS.len() {
        Loc::Reg(REGS[slot - 1])
    } else {
        Loc::Slot(8 * i32::try_from(REGS.len()).unwrap() - 8 * i32::from(n))
    }
}

/// The table of `Helper`s in Rust. The first two make system calls.
pub(crate) fn table(routines: &[Routine], new: impl Fn() -> Code) -> String {
    let mut table = String::from("&[");
    for id in 0..2 + routines.len() {
        let mut code = new();
        let routine = id.checked_sub(2).map(|i| &routines[i]);
        match (routine, id) {
            (Some(f), _) => code.routine(f),
            (None, 0) => code.syscall(),
            (None, _) => code.syscall_with_words(),
        }
        assert!(code.data.is_empty(), "a helper has no constants in memory");
        let heap = routine.is_some_and(|f| f.heap);
        let calls = std::mem::take(&mut code.calls);
        let code = code.written();
        writeln!(
            table,
            "Helper {{ heap: {heap}, code: &{code:?}, calls: &{calls:?} }},"
        )
        .unwrap();
    }
    table.push(']');
    table
}

impl Code {
    fn layout(&mut self, f: &Routine) -> (i32, Mask) {
        self.homes.wide.clear();
        self.homes.wide.extend(f.constants);
        let locals = usize::from(f.slots).min(REGS.len());
        let spills = 8 * (i32::from(f.slots) - i32::try_from(locals).unwrap());
        self.homes.frame = spills + f.stack;
        self.frame = self.homes.frame != 0;
        let mut saved: Mask = REGS[..locals].iter().fold(0, |mask, r| mask | 1 << r) & !PRIMITIVE;
        if !self.frame && f.calls {
            saved |= RETURN_ADDRESS;
        }
        (spills, saved)
    }

    fn routine(&mut self, f: &Routine) {
        let (spills, saved) = self.layout(f);
        self.labels.resize(f.code.len(), 0);
        let mut exit = 0;
        for (i, &Step(op, d, x, y, n)) in f.code.iter().enumerate().rev() {
            let [to, a, b] = [d, x, y].map(|v| home(v, f.constants));
            if op == Op::Fail {
                self.exit();
                self.number(RESULT, 1);
            } else if op == Op::Return {
                exit = self.finish_routine(saved, exit);
                self.copy(Loc::Reg(RESULT), a);
                if b != Loc::None {
                    self.copy(RESULTS[1], b);
                }
            } else if d == 0 && (op == Op::Jump || test(op).is_some()) {
                let cc = test(op).map(|cc| cc ^ 1);
                self.local_jump(cc, i, usize::try_from(n).unwrap());
                if cc.is_some() {
                    self.compare_words(a, if op == Op::Zero { Loc::Num(0) } else { b });
                }
            } else {
                self.operation(op, to, a, b, n, spills);
            }
            self.labels[i] = self.position();
        }
        while self.labels.len() > f.code.len() {
            let dest = self.labels.pop().unwrap();
            let at = self.labels.pop().unwrap();
            self.patch(at, self.labels[dest]);
        }
        if self.frame {
            self.prologue();
        }
        self.save(saved);
    }

    /// Restore the registers and return, or jump to the code that does.
    fn finish_routine(&mut self, saved: Mask, exit: usize) -> usize {
        if exit != 0 && (self.frame || saved != 0) {
            self.jump(None, exit);
            return exit;
        }
        self.ret();
        self.restore(saved);
        self.drop_frame();
        self.position()
    }

    fn local_jump(&mut self, cc: Option<u8>, i: usize, dest: usize) {
        if dest <= i {
            let at = self.back(cc);
            self.labels.extend([at, dest]);
        } else if self.position() != self.labels[dest] {
            self.jump(cc, self.labels[dest]);
        }
    }

    fn operation(&mut self, op: Op, to: Loc, a: Loc, b: Loc, n: i32, spills: i32) {
        let arg = || argument(usize::try_from(n).unwrap(), false);
        match op {
            Op::Input => self.copy(to, arg()),
            Op::Arg => {
                self.queue(arg(), a);
                if n == 0 {
                    self.shuffle();
                }
            }
            Op::Move => self.copy(to, a),
            Op::Call => {
                self.copy(to, Loc::Reg(RESULT));
                self.call(Callee::helper(usize::try_from(n).unwrap()));
            }
            Op::Second => self.copy(to, RESULTS[1]),
            Op::Binary(bin @ (Bin::Add | Bin::Sub | Bin::Mul | Bin::Or | Bin::And | Bin::Xor)) => {
                self.binary_word(bin, a, b, to, Repr::WORD);
            }
            Op::Load(size) => {
                self.load(to, Self::memory_at(Self::source(a, RESULT), n), size);
                self.bring(a, RESULT);
            }
            Op::Store(size) => {
                self.write_item(b, Self::memory_at(Self::source(a, RESULT), n), size);
                self.bring(a, RESULT);
            }
            _ => {
                let out = Self::source(to, RESULT);
                self.copy(to, Loc::Reg(out));
                if let Some(cc) = test(op) {
                    self.set(cc, out);
                    self.compare_words(a, b);
                } else if op == Op::Stack {
                    self.stack_address(out, spills + n);
                } else {
                    self.compute(op, out, a, b);
                }
            }
        }
    }
}

const fn test(op: Op) -> Option<u8> {
    match op {
        Op::Binary(bin) => Code::word_condition(bin, true),
        Op::Zero => Some(EQUAL ^ 1),
        Op::Signed => Some(LESS),
        _ => None,
    }
}
