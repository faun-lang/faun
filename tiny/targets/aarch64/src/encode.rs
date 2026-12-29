//! Encode A64 instructions. Code is written from its end to its start, so each
//! function here puts an instruction before those already written. A position
//! is a number of instructions from the end.
use crate::emit::Code;
use crate::homes::Loc;
use crate::runtime::Callee;
use faun_tiny::ssa::{narrow, wide};

/// Scratch, and the first result of a call.
pub(super) const X0: u8 = 0;
/// Scratch within one function of this file, for an address or a constant.
pub(super) const X16: u8 = 16;
/// Scratch, and the second result of a call.
pub(super) const X17: u8 = 17;
pub(super) const HEAP: u8 = 28;
pub(super) const FRAME: u8 = 29;
pub(super) const LINK: u8 = 30;
/// These have the same number. The instruction says which one it is.
pub(super) const ZERO: u8 = 31;
pub(super) const SP: u8 = 31;

/// Conditions. The lowest bit inverts one.
pub(super) const EQUAL: u8 = 0;
pub(super) const NOT_EQUAL: u8 = 1;
pub(super) const NO_BORROW: u8 = 2;
pub(super) const OVERFLOW: u8 = 6;
pub(super) const HIGHER: u8 = 8;
pub(super) const LESS: u8 = 11;
pub(super) const LESS_OR_EQUAL: u8 = 13;

/// Operations on two registers. They all have a form with a constant too. An S
/// at the end sets the flags.
pub(super) const ADD: u32 = 0x8b00_0000;
pub(super) const ADDS: u32 = 0xab00_0000;
pub(super) const SUB: u32 = 0xcb00_0000;
pub(super) const SUBS: u32 = 0xeb00_0000;
pub(super) const AND: u32 = 0x8a00_0000;
pub(super) const ANDS: u32 = 0xea00_0000;
pub(super) const OR: u32 = 0xaa00_0000;
pub(super) const XOR: u32 = 0xca00_0000;
/// These have none.
pub(super) const MUL: u32 = 0x9b00_7c00;
pub(super) const MUL_HIGH: u32 = 0x9b40_7c00;
pub(super) const MUL_HIGH_UNSIGNED: u32 = 0x9bc0_7c00;
pub(super) const DIV: u32 = 0x9ac0_0c00;
pub(super) const DIV_UNSIGNED: u32 = 0x9ac0_0800;
pub(super) const SHL: u32 = 0x9ac0_2000;
pub(super) const SHR: u32 = 0x9ac0_2400;
pub(super) const ROTATE: u32 = 0x9ac0_2c00;
/// Without this bit, an operation works on 32 bits and clears the rest.
pub(super) const WIDE: u32 = 1 << 31;

/// Shift the second operand by a constant.
pub(super) const fn shifted_left(op: u32, n: u32) -> u32 {
    op | n << 10
}
pub(super) const fn shifted_right(op: u32, n: u32) -> u32 {
    op | 1 << 22 | n << 10
}
pub(super) const fn shifted_right_signed(op: u32, n: u32) -> u32 {
    op | 2 << 22 | n << 10
}

/// Memory operations, with the size of the operand as a power of two in the
/// two highest bits.
pub(super) const LOAD: u32 = 0xf940_0000;
pub(super) const STORE: u32 = 0xf900_0000;
pub(super) const LOAD_HALF: u32 = 0xb940_0000;
pub(super) const LOAD_SHORT: u32 = 0x7940_0000;
pub(super) const LOAD_BYTE: u32 = 0x3940_0000;
pub(super) const STORE_HALF: u32 = 0xb900_0000;
pub(super) const STORE_SHORT: u32 = 0x7900_0000;
pub(super) const STORE_BYTE: u32 = 0x3900_0000;
pub(super) const LOAD_DOUBLE: u32 = 0xfd40_0000;
pub(super) const STORE_DOUBLE: u32 = 0xfd00_0000;

/// Two words at once. The first two also move the stack pointer.
pub(super) const PUSH_PAIR: u32 = 0xa980_0000;
pub(super) const POP_PAIR: u32 = 0xa8c0_0000;
const STORE_PAIR: u32 = 0xa900_0000;
pub(super) const LOAD_PAIR: u32 = 0xa940_0000;

/// Operations on doubles.
pub(super) const ADD_DOUBLE: u32 = 0x1e60_2800;
pub(super) const SUB_DOUBLE: u32 = 0x1e60_3800;
pub(super) const MUL_DOUBLE: u32 = 0x1e60_0800;
pub(super) const DIV_DOUBLE: u32 = 0x1e60_1800;
pub(super) const COMPARE_DOUBLE: u32 = 0x1e60_2000;
/// With one operand.
pub(super) const SQRT: u32 = 0x1e61_c000;
pub(super) const FLOOR: u32 = 0x1e65_4000;
pub(super) const TO_DOUBLE: u32 = 0x9e62_0000;
const DOUBLE_TO_WORD: u32 = 0x9e66_0000;
const WORD_TO_DOUBLE: u32 = 0x9e67_0000;
const MOVE_DOUBLE: u32 = 0x1e60_4000;

fn bits(r: u8) -> u32 {
    r.into()
}

/// The fields of a constant from 0 to 4095, or a multiple of 4096.
const fn arithmetic_constant(n: u32) -> Option<u32> {
    match n {
        0..4096 => Some(n << 10),
        4096..0x100_0000 if n.is_multiple_of(4096) => Some(1 << 22 | n >> 12 << 10),
        _ => None,
    }
}

/// The fields of a constant for a logical operation: ones in a row, rotated
/// within an element that repeats.
fn logical_constant(n: u64) -> Option<u32> {
    if n == 0 || n == !0 {
        return None;
    }
    let mut size = 64;
    while size > 2 && n.rotate_right(size / 2) == n {
        size /= 2;
    }
    let element = n & !0 >> (64 - size);
    let ones = element.count_ones();
    let rotation = if element & 1 == 0 {
        size - element.trailing_zeros()
    } else {
        // The ones that wrapped around are at the top of the element.
        (element << (64 - size)).leading_ones() % size
    };
    let run = !0 >> (64 - ones);
    let rotated = run >> rotation | run << ((size - rotation) % 64) & !0 >> (64 - size);
    (rotated == element).then(|| {
        let length = (!(size - 1) << 1 | (ones - 1)) & 63;
        u32::from(size == 64) << 22 | rotation << 16 | length << 10
    })
}

/// One or two registers of a kind to save together: a mask that turns their
/// instructions into those for doubles, their numbers, and their offset.
type Group = (u32, u8, Option<u8>, i32);

/// The groups that a mask makes, and the room that they need.
fn groups(mut registers: u64) -> (impl DoubleEndedIterator<Item = Group>, i32) {
    let mut groups = [None; 32];
    let mut offset = 0;
    for group in &mut groups {
        if registers == 0 {
            break;
        }
        let first = registers.trailing_zeros();
        registers &= registers - 1;
        let words = first < 32;
        let same = if words { registers << 32 } else { registers };
        let second = (same != 0).then_some(registers.trailing_zeros());
        if second.is_some() {
            registers &= registers - 1;
        }
        let number = |r: u32| u8::try_from(r % 32).unwrap();
        let doubles = if words { 0 } else { 0xc400_0000 };
        *group = Some((doubles, number(first), second.map(number), offset));
        offset += if second.is_some() { 16 } else { 8 };
    }
    (groups.into_iter().flatten(), (offset + 15) & !15)
}

/// The instruction for one register instead of two.
const fn single(doubles: u32, op: u32) -> u32 {
    op | doubles & 1 << 26
}

impl Code {
    #[inline]
    pub(super) fn put(&mut self, instruction: u32) {
        self.out.push(instruction);
    }

    pub(super) const fn position(&self) -> usize {
        self.out.len()
    }

    /// `to = a op b`.
    #[inline]
    pub(super) fn op(&mut self, op: u32, to: u8, a: u8, b: u8) {
        self.put(op | bits(b) << 16 | bits(a) << 5 | bits(to));
    }

    /// An operation on doubles with one operand.
    pub(super) fn unary(&mut self, op: u32, to: u8, from: u8) {
        self.op(op, to, from, 0);
    }

    /// `to = a op b`, for an operation with a constant form. Other values go
    /// through x17.
    pub(super) fn apply(&mut self, op: u32, to: u8, a: u8, b: Loc) {
        if let Loc::Num(n) = b
            && self.apply_constant(op, to, a, n)
        {
            return;
        }
        self.op(op, to, a, Self::source(b, X17));
        self.bring(b, X17);
    }

    /// Whether the constant fits an instruction, which this then writes.
    fn apply_constant(&mut self, op: u32, to: u8, a: u8, n: i32) -> bool {
        let is_arithmetic = op & 1 << 24 != 0;
        let (op, constant) = if is_arithmetic {
            // Adding a negative number subtracts, and the other way around.
            let op = if n < 0 { op ^ 1 << 30 } else { op };
            (op ^ 0x1a00_0000, arithmetic_constant(n.unsigned_abs()))
        } else {
            let n = i64::from(n).cast_unsigned();
            (op ^ 0x1800_0000, logical_constant(n))
        };
        if let Some(constant) = constant {
            self.put(op | constant | bits(a) << 5 | bits(to));
        }
        constant.is_some()
    }

    /// Set the flags for these bits of a register, which are all in a row.
    pub(super) fn test_bits(&mut self, r: u8, mask: u64) {
        let constant = logical_constant(mask).unwrap();
        self.put((ANDS ^ 0x1800_0000) | constant | bits(r) << 5 | bits(ZERO));
    }

    /// Set the highest bits of a register.
    pub(super) fn set_bits(&mut self, r: u8, mask: u64) {
        let constant = logical_constant(mask).unwrap();
        self.put((OR ^ 0x1800_0000) | constant | bits(r) << 5 | bits(r));
    }

    /// The remainder `to = a - q * b`.
    pub(super) fn multiply_subtract(&mut self, to: u8, q: u8, b: u8, a: u8) {
        self.op(0x9b00_8000 | bits(a) << 10, to, q, b);
    }

    /// Bits `n` to `n + 63` of the 128 bits in two registers.
    pub(super) fn extract(&mut self, to: u8, high: u8, low: u8, n: u32) {
        self.op(0x93c0_0000 | n << 10, to, high, low);
    }

    pub(super) fn shift_left(&mut self, to: u8, from: u8, n: u32) {
        let fields = ((64 - n) % 64) << 16 | (63 - n) << 10;
        self.put(0xd340_0000 | fields | bits(from) << 5 | bits(to));
    }

    pub(super) fn shift_right(&mut self, to: u8, from: u8, n: u32) {
        self.put(0xd340_fc00 | n << 16 | bits(from) << 5 | bits(to));
    }

    pub(super) fn shift_right_signed(&mut self, to: u8, from: u8, n: u32) {
        self.put(0x9340_fc00 | n << 16 | bits(from) << 5 | bits(to));
    }

    /// `to = a` if the condition holds and `b` otherwise.
    pub(super) fn select(&mut self, condition: u8, to: u8, a: u8, b: u8) {
        self.op(0x9a80_0000 | bits(condition) << 12, to, a, b);
    }

    /// `to = -from` if the condition holds and `from` otherwise.
    pub(super) fn negate_if(&mut self, condition: u8, to: u8, from: u8) {
        self.op(0xda80_0400 | bits(condition ^ 1) << 12, to, from, from);
    }

    /// 1 if the condition holds and 0 otherwise.
    pub(super) fn set(&mut self, condition: u8, to: u8) {
        self.op(0x9a80_0400 | bits(condition ^ 1) << 12, to, ZERO, ZERO);
    }

    /// Load or store at an offset from a register.
    pub(super) fn memory(&mut self, op: u32, r: u8, base: u8, offset: i32) {
        let size = op >> 30;
        let fields = bits(base) << 5 | bits(r);
        let scaled = offset.cast_unsigned() >> size;
        if offset >= 0 && scaled < 4096 && scaled << size == offset.cast_unsigned() {
            self.put(op | scaled << 10 | fields);
        } else if (-256..256).contains(&offset) {
            let offset = offset.cast_unsigned() & 0x1ff;
            self.put(op & !(1 << 24) | offset << 12 | fields);
        } else {
            self.put(op | bits(X16) << 5 | bits(r));
            self.op(ADD, X16, base, X16);
            self.number(X16, offset.into());
        }
    }

    /// Point a register at a constant in the image, which `data` contains from
    /// this offset.
    pub(super) fn address(&mut self, r: u8, offset: usize) {
        self.put((ADD ^ 0x1a00_0000) | bits(r) << 5 | bits(r));
        self.data_address(r, offset);
    }

    // The page of a constant. The next instruction has the offset in it.
    fn data_address(&mut self, r: u8, offset: usize) {
        self.put(0x9000_0000 | bits(r));
        self.pages.push((narrow(self.position()), narrow(offset)));
    }

    /// Jump to code that is already written, if the condition holds.
    pub(super) fn jump(&mut self, condition: Option<u8>, target: usize) {
        let at = self.back(condition);
        self.patch(at, target);
    }

    /// Jump back to code that isn't written yet. Return what to patch.
    pub(super) fn back(&mut self, condition: Option<u8>) -> usize {
        self.put(condition.map_or(0x1400_0000, |cc| 0x5400_0000 | bits(cc)));
        self.position()
    }

    /// Jump if a register is zero, or if it isn't.
    pub(super) fn back_zero(&mut self, r: u8, zero: bool) -> usize {
        self.put(if zero { 0xb400_0000 } else { 0xb500_0000 } | bits(r));
        self.position()
    }

    /// Point the jump at a position to a target.
    pub(super) fn patch(&mut self, position: usize, target: usize) {
        let [from, to] = [position, target].map(|n| i64::try_from(n).unwrap());
        self.reach(position, from - to);
    }

    /// Point the call at a position to the runtime, which follows the code.
    pub(super) fn patch_routine(&mut self, position: usize, start: usize) {
        self.reach(position, i64::try_from(position + start).unwrap());
    }

    fn reach(&mut self, position: usize, distance: i64) {
        let instruction = &mut self.out[position - 1];
        let near = *instruction & 0x7c00_0000 != 0x1400_0000;
        let (reach, shift) = if near { (1 << 18, 5) } else { (1 << 25, 0) };
        assert!(
            (-reach..reach).contains(&distance),
            "a function is too large"
        );
        let [a, b, c, d, ..] = distance.to_le_bytes();
        let mask = (2 * u32::try_from(reach).unwrap() - 1) << shift;
        *instruction = *instruction & !mask | u32::from_le_bytes([a, b, c, d]) << shift & mask;
    }

    /// Call a function, or jump to it to replace this one.
    pub(super) fn go(&mut self, callee: Callee, call: bool) {
        self.put(if call { 0x9400_0000 } else { 0x1400_0000 });
        let at = self.position();
        match self.starts.get(callee.0) {
            Some(&start) if start != 0 => self.patch(at, wide(start)),
            _ => {
                // Keep the number in the instruction until then.
                *self.out.last_mut().unwrap() |= narrow(callee.0);
                self.calls.push(narrow(at));
            }
        }
    }

    pub(super) fn call(&mut self, callee: impl Into<Callee>) {
        self.go(callee.into(), true);
    }

    pub(super) fn ret(&mut self) {
        self.put(0xd65f_03c0);
    }

    /// Stop the program.
    pub(super) fn trap(&mut self) {
        self.put(0xd420_0000);
    }

    /// Save the registers in a mask below the stack pointer.
    pub(super) fn save(&mut self, registers: u64) {
        let (groups, size) = groups(registers);
        // Doubles have the same instructions with other bits set.
        for (op, a, b, offset) in groups.rev() {
            let first = offset == 0;
            match (b, first) {
                (Some(b), true) => self.pair(PUSH_PAIR ^ op, a, b, -size),
                (Some(b), false) => self.pair(STORE_PAIR ^ op, a, b, offset),
                (None, true) => {
                    let offset = (-size).cast_unsigned() & 0x1ff;
                    self.put(single(op, 0xf800_0c00) | offset << 12 | bits(SP) << 5 | bits(a));
                }
                (None, false) => self.memory(single(op, STORE), a, SP, offset),
            }
        }
    }

    pub(super) fn restore(&mut self, registers: u64) {
        let (groups, size) = groups(registers);
        for (op, a, b, offset) in groups {
            let first = offset == 0;
            match (b, first) {
                (Some(b), true) => self.pair(POP_PAIR ^ op, a, b, size),
                (Some(b), false) => self.pair(LOAD_PAIR ^ op, a, b, offset),
                (None, true) => {
                    let offset = size.cast_unsigned() & 0x1ff;
                    self.put(single(op, 0xf840_0400) | offset << 12 | bits(SP) << 5 | bits(a));
                }
                (None, false) => self.memory(single(op, LOAD), a, SP, offset),
            }
        }
    }

    /// Push or pop two registers, or read or write them on the stack.
    pub(super) fn pair(&mut self, op: u32, a: u8, b: u8, offset: i32) {
        self.pair_at(op, a, b, SP, offset);
    }

    pub(super) fn pair_at(&mut self, op: u32, a: u8, b: u8, base: u8, offset: i32) {
        let offset = (offset / 8).cast_unsigned() & 0x7f;
        self.put(op | offset << 15 | bits(b) << 10 | bits(base) << 5 | bits(a));
    }

    /// Move the stack pointer, by a multiple of 16.
    pub(super) fn move_stack(&mut self, by: i32) {
        if by != 0 && !self.apply_constant(ADD, SP, SP, by) {
            // Only this form of an addition can use the stack pointer.
            self.op(0x8b20_6000, SP, SP, X16);
            self.number(X16, by.into());
        }
    }

    /// Copy to or from the stack pointer.
    pub(super) fn copy_stack(&mut self, to: u8, from: u8) {
        self.put((ADD ^ 0x1a00_0000) | bits(from) << 5 | bits(to));
    }

    /// This leaves the flags alone.
    pub(super) fn number(&mut self, r: u8, n: i64) {
        let n = n.cast_unsigned();
        let parts = [0, 1, 2, 3].map(|i| (i, u32::try_from(n >> (16 * i) & 0xffff).unwrap()));
        let count = |skip| parts.iter().filter(|p| p.1 != skip).count();
        let inverted = count(0xffff) < count(0);
        let skip = if inverted { 0xffff } else { 0 };
        if count(skip) > 1
            && let Some(constant) = logical_constant(n)
        {
            let or = OR ^ 0x1800_0000;
            return self.put(or | constant | bits(ZERO) << 5 | bits(r));
        }
        let first = parts.iter().position(|p| p.1 != skip).unwrap_or(0);
        for &(i, part) in parts[first + 1..].iter().rev() {
            if part != skip {
                self.put(0xf280_0000 | i << 21 | part << 5 | bits(r));
            }
        }
        let (i, part) = parts[first];
        let (op, part) = if inverted {
            (0x9280_0000, part ^ 0xffff)
        } else {
            (0xd280_0000, part)
        };
        self.put(op | i << 21 | part << 5 | bits(r));
    }

    /// The bits of a double. A simple one fits an instruction.
    fn double(&mut self, x: u8, n: i64) {
        if n == 0 {
            return self.put(0x2f00_e400 | bits(x));
        }
        let n = n.cast_unsigned();
        // A sign, an exponent from -3 to 4 and four bits of the significand.
        let exponent = n >> 52 & 0x7ff;
        if n << 16 == 0 && (1020..1028).contains(&exponent) {
            let below_two = u64::from(exponent < 1024) << 6;
            let short = n >> 56 & 0x80 | below_two | (exponent & 3) << 4 | n >> 48 & 15;
            return self.put(0x1e60_1000 | u32::try_from(short).unwrap() << 13 | bits(x));
        }
        if n.trailing_zeros() >= 48 {
            self.unary(WORD_TO_DOUBLE, x, X16);
            return self.number(X16, n.cast_signed());
        }
        self.put(LOAD_DOUBLE | bits(X16) << 5 | bits(x));
        self.data_address(X16, self.data.len());
        self.data.extend(n.to_le_bytes());
    }

    #[inline]
    pub(super) fn copy(&mut self, to: Loc, from: Loc) {
        match (to, from) {
            _ if to == from => {}
            (Loc::Reg(r), Loc::Reg(s)) => self.op(OR, r, ZERO, s),
            _ => self.transfer(to, from),
        }
    }

    /// A copy that reads or writes something other than a general register.
    #[inline(never)]
    fn transfer(&mut self, to: Loc, from: Loc) {
        match (to, from) {
            (Loc::None, _) => {}
            (Loc::Reg(r), Loc::Num(n)) => self.number(r, n.into()),
            (Loc::Reg(r), Loc::Wide(i)) => self.number(r, self.homes.wide[wide(i)]),
            (Loc::Reg(r), Loc::Slot(n)) => self.memory(LOAD, r, FRAME, n),
            (Loc::Reg(r), Loc::Double(x)) => self.unary(DOUBLE_TO_WORD, r, x),
            (Loc::Double(x), Loc::Reg(r)) => self.unary(WORD_TO_DOUBLE, x, r),
            (Loc::Double(x), Loc::Double(y)) => self.unary(MOVE_DOUBLE, x, y),
            (Loc::Double(x), Loc::Num(n)) => self.double(x, n.into()),
            (Loc::Double(x), Loc::Wide(i)) => self.double(x, self.homes.wide[wide(i)]),
            (Loc::Double(x), Loc::Slot(n)) => self.memory(LOAD_DOUBLE, x, FRAME, n),
            (Loc::Slot(n), Loc::Reg(r)) => self.memory(STORE, r, FRAME, n),
            (Loc::Slot(n), Loc::Double(x)) => self.memory(STORE_DOUBLE, x, FRAME, n),
            (Loc::Slot(n), Loc::Num(0)) => self.memory(STORE, ZERO, FRAME, n),
            (Loc::Slot(_), _) => {
                self.copy(to, Loc::Reg(X0));
                self.copy(Loc::Reg(X0), from);
            }
            _ => unreachable!("{from:?} can't be copied to {to:?}"),
        }
    }

    /// Add a copy to those that `shuffle` carries out together.
    #[inline]
    pub(super) fn queue(&mut self, to: Loc, from: Loc) {
        if to != from && to != Loc::None {
            self.moves.push((to, from));
        }
    }

    /// Carry out the queued copies as if they all happened at once.
    #[inline]
    pub(super) fn shuffle(&mut self) {
        while !self.moves.is_empty() {
            // We emit backwards, so first write the move that must run
            // last. Its source cannot be overwritten by any earlier move.
            let ready = self
                .moves
                .iter()
                .position(|&(_, src)| self.moves.iter().all(|&(dst, _)| dst != src));
            if let Some(i) = ready {
                let (to, from) = self.moves.swap_remove(i);
                self.copy(to, from);
            } else {
                // Every source is the target of another move. Following them
                // back leaves any side branch and ends up on a cycle.
                let source = |i: usize| {
                    let from = self.moves[i].1;
                    self.moves.iter().position(|m| m.0 == from).unwrap()
                };
                let i = (0..self.moves.len()).fold(0, |i, _| source(i));
                // Break the cycle by sending one result through x17.
                let to = std::mem::replace(&mut self.moves[i].0, Loc::Reg(X17));
                self.copy(to, Loc::Reg(X17));
            }
        }
    }
}
