//! Encode the helpers when Cargo builds the compiler. They use the ordinary
//! instruction encoder, and their calls stay open until a program needs them.
use super::{
    ARGS, Code, EQUAL, HEAP, LESS, LESS_EQUAL, Loc, Mask, PRIMITIVE, REGS, RESULT, RESULTS,
    RETURN_ADDRESS, SCRATCH, Unit, argument,
};
use crate::runtime::{Callee, HEAP_SLOT, Op, Routine, Step};
use faun_tiny::ssa::{Bin, Repr};
use std::fmt::Write;

/// The code of a helper, and where it calls other helpers.
#[derive(Clone, Copy, Debug)]
pub struct Helper {
    /// Whether the helper needs the heap.
    pub heap: bool,
    /// The registers that a caller has to save.
    pub changes: Mask,
    /// What an image needs, in the order of the emitter.
    pub code: &'static [Unit],
    /// The positions of the calls, which hold the numbers of helpers.
    pub calls: &'static [u32],
}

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
    let changes = changes(routines);
    for id in 0..2 + routines.len() {
        let mut code = new();
        let routine = id.checked_sub(2).map(|i| &routines[i]);
        match (routine, id) {
            (Some(f), _) => code.routine(f, &changes),
            (None, 0) => code.syscall(),
            (None, _) => code.syscall_with_words(),
        }
        assert!(code.data.is_empty(), "a helper has no constants in memory");
        let heap = routine.is_some_and(|f| f.heap);
        let calls = std::mem::take(&mut code.calls);
        let code = code.written();
        writeln!(
            table,
            "Helper {{ heap: {heap}, changes: {}, code: &{code:?}, calls: &{calls:?} }},",
            changes[id]
        )
        .unwrap();
    }
    table.push(']');
    table
}

/// The registers that each helper changes, by itself or in its calls, apart from
/// moving its arguments into place.
fn changes(routines: &[Routine]) -> Vec<Mask> {
    let mut all = vec![RETURN_ADDRESS; routines.len() + 2];
    all[..2].fill(PRIMITIVE | RETURN_ADDRESS);
    loop {
        let before = all.clone();
        for (i, f) in routines.iter().enumerate() {
            all[i + 2] |= writes(f, &before).0;
        }
        if all == before {
            return all;
        }
    }
}

/// Registers that the caller must save and those that the helper saves.
/// A cold helper leaves only argument registers to its caller, which already
/// has to account for moving arguments into place.
fn writes(f: &Routine, changes: &[Mask]) -> (Mask, Mask) {
    let mut mask = 0;
    let mut inputs = 0;
    for &Step(op, d, _, b, n) in f.code {
        let n = usize::try_from(n).unwrap_or(0);
        mask |= match op {
            Op::Input => {
                inputs |= 1 << REGS[n];
                0
            }
            Op::Arg => 1 << REGS[n],
            Op::Call => changes[n],
            _ => Code::fixed(op, b > HEAP_SLOT),
        };
        if let Loc::Reg(r) = home(d, &[])
            && (op, r) != (Op::Input, REGS[n.min(ARGS)])
        {
            mask |= 1 << r;
        }
    }
    let caller = if f.cold {
        inputs & PRIMITIVE
    } else {
        PRIMITIVE
    };
    (mask & caller, mask & !caller & !RETURN_ADDRESS)
}

impl Code {
    fn layout(&mut self, f: &Routine, changes: &[Mask]) -> (i32, Mask) {
        self.homes.wide.clear();
        self.homes.wide.extend(f.constants);
        let locals = usize::from(f.slots).min(REGS.len());
        let spills = 8 * (i32::from(f.slots) - i32::try_from(locals).unwrap());
        self.homes.frame = spills + f.stack;
        self.frame = self.homes.frame != 0;
        let (_, mut saved) = writes(f, changes);
        if !self.frame && f.calls {
            saved |= RETURN_ADDRESS;
        }
        (spills, saved)
    }

    fn routine(&mut self, f: &Routine, changes: &[Mask]) {
        let (spills, saved) = self.layout(f, changes);
        self.labels.resize(f.code.len(), 0);
        let mut exit = 0;
        let mut steps = f.code.iter().enumerate().rev();
        while let Some((i, &Step(op, d, x, y, n))) = steps.next() {
            let [to, a, b] = [d, x, y].map(|v| home(v, f.constants));
            if op == Op::Exit {
                self.exit();
                self.copy(Loc::Reg(RESULT), a);
            } else if op == Op::Return && saved & PRIMITIVE == 0 && ends_in_call(f, i) {
                // Leave first and let the other helper return.
                self.labels[i] = self.position();
                let (i, call) = steps.next().unwrap();
                self.go(Callee::helper(usize::try_from(call.4).unwrap()), false);
                self.restore(saved);
                self.drop_frame();
                self.labels[i] = self.position();
                continue;
            } else if op == Op::Return {
                exit = self.finish_routine(saved, exit);
                let a = if returned_at_once(f, i) { Loc::None } else { a };
                self.results(a, b);
            } else if d == 0 && (op == Op::Jump || test(op).is_some()) {
                let cc = test(op).map(|cc| cc ^ 1);
                self.local_jump(cc, i, usize::try_from(n).unwrap());
                self.question(f, i, a, b);
            } else {
                let returned = returned_at_once(f, i + 1);
                let to = if returned { Loc::Reg(RESULT) } else { to };
                self.operation(op, to, a, b, n, spills);
            }
            self.labels[i] = self.position();
        }
        self.jumps_ahead(f.code.len());
        if self.frame {
            self.prologue();
        }
        self.save(saved);
    }

    /// Set the flags for a step that can jump.
    fn question(&mut self, f: &Routine, i: usize, a: Loc, b: Loc) {
        match f.code[i].0 {
            Op::Jump => {}
            Op::Ones(_) => self.test_ones(a),
            _ if super::SETS_FLAGS && flags_set(f, i) => {}
            Op::Bits(_) => self.test_common(a, b),
            Op::Zero => self.compare_words(a, Loc::Num(0)),
            _ => self.compare_words(a, b),
        }
    }

    fn results(&mut self, a: Loc, b: Loc) {
        for (to, from) in [(Loc::Reg(RESULT), a), (RESULTS[1], b)] {
            if from != Loc::None {
                self.copy(to, from);
            }
        }
    }

    /// Patch the jumps whose places and targets follow the first `steps` labels.
    fn jumps_ahead(&mut self, steps: usize) {
        while self.labels.len() > steps {
            let dest = self.labels.pop().unwrap();
            let at = self.labels.pop().unwrap();
            self.patch(at, self.labels[dest]);
        }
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
            Op::Copy => self.copy_between(a, b, n),
            _ => {
                let out = Self::source(to, RESULT);
                self.copy(to, Loc::Reg(out));
                if let Some(cc) = test(op) {
                    self.set(cc, out);
                    self.compare_words(a, b);
                } else {
                    let n = if op == Op::Stack { spills + n } else { n };
                    self.word_at(op, out, a, b, n);
                }
            }
        }
    }

    fn copy_between(&mut self, to: Loc, from: Loc, offset: i32) {
        let [a, b] = [(to, RESULT), (from, SCRATCH)].map(|(x, r)| Self::source(x, r));
        self.copy_double_word(a, b, offset);
        self.bring(from, SCRATCH);
        self.bring(to, RESULT);
    }

    fn word_at(&mut self, op: Op, out: u8, a: Loc, b: Loc, n: i32) {
        match op {
            Op::Item => self.load_word(out, a, b, n),
            Op::Stack => self.stack_address(out, n),
            _ => self.compute(op, out, a, b),
        }
    }
}

/// Whether a helper returns the result of the step before, a call that no
/// jump skips. The other helper then finds its arguments in place.
fn ends_in_call(f: &Routine, i: usize) -> bool {
    let (Step(_, _, result, second, _), Some(call)) = (f.code[i], f.code[..i].last()) else {
        return false;
    };
    if f.stack != 0 {
        return false; // An argument can point to it.
    }
    call.0 == Op::Call && call.4 != 0 && (call.1, second) == (result, 0) && !arrives(f, i)
}

/// Whether a step returns what the step before computed, which can then go
/// straight to the result register.
fn returned_at_once(f: &Routine, i: usize) -> bool {
    matches!(
        (i.checked_sub(1).map(|i| f.code[i]), f.code.get(i)),
        (Some(Step(_, to, ..)), Some(&Step(Op::Return, _, a, 0, _))) if to == a
    ) && !arrives(f, i)
}

/// Whether the step before has just compared its result with zero.
fn flags_set(f: &Routine, i: usize) -> bool {
    let Step(op, _, value, other, _) = f.code[i];
    let zero = match op {
        Op::Zero => true,
        Op::Bits(_) => value == other,
        Op::Binary(Bin::Eq | Bin::Ne) => home(other, f.constants) == Loc::Num(0),
        _ => false,
    };
    let Some(Step(before, to, left, ..)) = i.checked_sub(1).map(|i| f.code[i]) else {
        return false;
    };
    // An addition to another register sets no flags.
    let sets = match before {
        Op::Binary(Bin::And | Bin::Or | Bin::Xor) => true,
        Op::Binary(Bin::Add) => to == left,
        _ => false,
    };
    let register = matches!(home(to, f.constants), Loc::Reg(_));
    zero && sets && to == value && register && !arrives(f, i)
}

/// Whether a jump goes to a step.
fn arrives(f: &Routine, i: usize) -> bool {
    let jumps = |s: &Step| s.1 == 0 && (s.0 == Op::Jump || test(s.0).is_some());
    let to = |s: &Step| jumps(s) && usize::try_from(s.4) == Ok(i);
    f.code.iter().any(to)
}

const fn test(op: Op) -> Option<u8> {
    match op {
        Op::Binary(bin) => Code::word_condition(bin, true),
        Op::Zero | Op::Bits(true) | Op::Ones(false) => Some(EQUAL ^ 1),
        Op::Bits(false) | Op::Ones(true) => Some(EQUAL),
        Op::Signed => Some(LESS),
        Op::Above => Some(LESS_EQUAL ^ 1),
        _ => None,
    }
}

#[test]
fn cold_helper_calls_another_helper() {
    let routine = Routine {
        cold: true,
        calls: true,
        heap: false,
        slots: 1,
        stack: 0,
        constants: &[],
        code: &[Step(Op::Input, 1, 0, 0, 0), Step(Op::Call, 0, 0, 0, 0)],
    };
    let [input, other] = [REGS[0], REGS[1]].map(|r| 1 << r);
    assert_eq!(writes(&routine, &[input | other]), (input, other));
    assert_eq!(writes(&routine, &[other]), (0, other));
}
