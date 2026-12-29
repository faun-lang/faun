//! Emit just the helpers reached by the program. A helper uses the ordinary
//! instruction encoder and adds its own calls to the same list of fixups.
use super::{
    Code, EQUAL, Exact, HEAP, LESS, Loc, Mask, PRIMITIVE, REGS, RESULT, RESULTS, RETURN_ADDRESS,
    argument,
};
use crate::runtime::{Callee, HEAP_SLOT, Op, Routine, Step};
use faun_tiny::ssa::{Bin, Host, Repr, wide};

fn home(n: u8, constants: &[i64]) -> Loc {
    match n {
        0 => Loc::None,
        HEAP_SLOT => Loc::Reg(HEAP),
        _ if n > HEAP_SLOT => {
            let id = n - HEAP_SLOT - 1;
            i32::try_from(constants[usize::from(id)])
                .map_or_else(|_| Loc::Wide(id.into()), Loc::Num)
        }
        _ => {
            let i = usize::from(n - 1);
            REGS.get(i).map_or_else(
                || Loc::Slot(-8 * i32::try_from(i + 1 - REGS.len()).unwrap()),
                |&r| Loc::Reg(r),
            )
        }
    }
}

impl Code {
    pub(super) fn complete(&mut self, routines: &[Routine]) {
        let mut entries = [0; 256];
        if !self.constants.is_empty() {
            self.primitive(Host::Freeze.into(), routines, &mut entries);
        }
        let mut i = 0;
        loop {
            while i < self.calls.len() {
                let at = wide(self.calls[i]);
                self.primitive(self.pending(at), routines, &mut entries);
                i += 1;
            }
            let start = Callee::from(Exact::Start);
            if !self.needs_heap || entries[start.routine().unwrap()] != 0 {
                break;
            }
            self.primitive(start, routines, &mut entries);
        }
        self.start_program();
        if self.needs_heap {
            self.enter_heap();
        } else if self.reads_argc {
            self.point_to_argc();
        }
        for at in std::mem::take(&mut self.calls) {
            let at = wide(at);
            let target = self.pending(at);
            let start = target
                .routine()
                .map_or_else(|| wide(self.functions[target.0].0), |id| entries[id]);
            assert_ne!(start, 0);
            self.patch(at, start);
        }
    }

    fn primitive(&mut self, callee: Callee, routines: &[Routine], entries: &mut [usize]) {
        let Some(id) = callee.routine() else {
            return;
        };
        if entries[id] != 0 {
            return;
        }
        match id {
            0 => self.syscall(),
            _ => self.routine(&routines[id - 1]),
        }
        entries[id] = self.position();
    }

    fn layout(&mut self, f: &Routine) -> (i32, Mask) {
        self.needs_heap |= f.heap;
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
        for (i, &Step(op, d, x, y, n)) in f.code.iter().enumerate().rev() {
            let [to, a, b] = [d, x, y].map(|v| home(v, f.constants));
            if op == Op::Fail {
                self.exit();
                self.number(RESULT, 1);
            } else if op == Op::Return {
                self.ret();
                self.restore(saved);
                self.drop_frame();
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
