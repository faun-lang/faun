//! Which registers hold a value that is known when the code is written.
//!
//! After `mov ecx, 5000`, setting `rdx` to 5000 can copy `ecx`, and setting
//! `rcx` to 5000 again needs no instruction.

use faun_machine::ir::DataId;
use faun_regalloc::RegSet;

use super::{Inst, Reg, RegisterWidth};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Known {
    Integer(u64),
    /// The address of some of the program's data.
    Data(DataId),
}

/// The registers with a known value, at one point in the code.
#[derive(Clone, Debug)]
pub(super) struct Contents {
    known: RegSet,
    /// This has an entry for each register, but only those of `known` count.
    /// Every instruction forgets the registers it writes, and with a set that
    /// is a single operation.
    values: [Known; 32],
}

impl Default for Contents {
    fn default() -> Self {
        Self {
            known: RegSet::EMPTY,
            values: [Known::Integer(0); 32],
        }
    }
}

impl Contents {
    pub(super) fn of(&self, reg: Reg) -> Option<Known> {
        self.known.contains(reg).then(|| self.values[reg.index()])
    }

    pub(super) fn set(&mut self, reg: Reg, value: Option<Known>) {
        match value {
            Some(value) => {
                self.known.insert(reg);
                self.values[reg.index()] = value;
            }
            None => self.known.remove(reg),
        }
    }

    pub(super) const fn forget(&mut self, registers: RegSet) {
        self.known = self.known.without(registers);
    }

    pub(super) fn register_with(&self, value: Known) -> Option<Reg> {
        (0..self.values.len())
            .filter_map(Reg::from_index)
            .find(|&reg| self.of(reg) == Some(value))
    }

    /// Applies the effects of `inst`.
    pub(super) fn update(&mut self, inst: &Inst) {
        if let Inst::Exchange { left, right } = *inst {
            let (new_right, new_left) = (self.of(left), self.of(right));
            self.set(left, new_left);
            self.set(right, new_right);
            return;
        }
        let result = self.result(inst);
        self.forget(inst.effects().writes);
        if let Some((dst, value)) = result {
            self.set(dst, Some(value));
        }
    }

    /// Returns the known value that `inst` writes, and where.
    fn result(&self, inst: &Inst) -> Option<(Reg, Known)> {
        match *inst {
            Inst::XorSelf { dst } => Some((dst, Known::Integer(0))),
            Inst::MoveImmediate32 { dst, value } => Some((dst, Known::Integer(value.into()))),
            Inst::MoveSignExtendedImmediate32 { dst, value } => {
                Some((dst, Known::Integer(i64::from(value).cast_unsigned())))
            }
            Inst::MoveImmediate64 { dst, value } => Some((dst, Known::Integer(value))),
            Inst::LoadDataAddress { dst, data } => Some((dst, Known::Data(data))),
            Inst::Move { dst, src, width } => match (width, self.of(src)?) {
                (RegisterWidth::Low32, Known::Data(_)) => None,
                (RegisterWidth::Low32, Known::Integer(value)) => {
                    Some((dst, Known::Integer(value & 0xFFFF_FFFF)))
                }
                (RegisterWidth::Word, value) => Some((dst, value)),
            },
            _ => None,
        }
    }

    /// Keeps only what is also true in `other`, for code that is reached
    /// from two places.
    pub(super) fn keep_common(&mut self, other: &Self) {
        let differs = |&reg: &Reg| self.of(reg) != other.of(reg);
        let differing = (0..self.values.len())
            .filter_map(Reg::from_index)
            .filter(differs)
            .collect();
        self.forget(differing);
    }
}

#[cfg(test)]
mod tests {
    use crate::machine::{Alu, Assembler, Condition, Inst, Reg, RegisterWidth};

    const VALUE: u64 = 5000;

    /// Sets `rcx` to 5000, writes `between`, and sets `rcx` to 5000 again.
    /// Returns whether the second time needed no instruction.
    fn still_known(between: impl FnOnce(&mut Assembler)) -> bool {
        let mut b = Assembler::default();
        b.materialize(Reg::Rcx, VALUE);
        between(&mut b);
        let before = b.clone().finish().unwrap().instructions().len();
        b.materialize(Reg::Rcx, VALUE);
        b.finish().unwrap().instructions().len() == before
    }

    #[test]
    fn a_register_keeps_its_value_until_an_instruction_writes_it() {
        assert!(still_known(|_| {}));
        assert!(still_known(|b| b.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64)));
        assert!(still_known(|b| b.alu(Alu::Compare, Reg::Rcx, Reg::Rax, 64)));
        assert!(!still_known(|b| b.alu(Alu::Add, Reg::Rcx, Reg::Rax, 64)));
        assert!(!still_known(|b| b.pop(Reg::Rcx)));
        // `syscall` writes its return address to `rcx`.
        assert!(!still_known(Assembler::syscall));
        assert!(!still_known(|b| b.call_register(Reg::Rax)));
    }

    #[test]
    fn a_label_forgets_every_value() {
        assert!(!still_known(|b| {
            let label = b.label();
            b.bind(label);
            b.jump_if(Condition::Equal, label);
        }));
    }

    #[test]
    fn code_that_may_be_skipped_changes_only_what_it_writes() {
        let is_zero = Condition::Equal;
        assert!(still_known(|b| b.unless(is_zero, |b| b.xor_self(Reg::Rax))));
        assert!(!still_known(|b| b.unless(is_zero, |b| b.xor_self(Reg::Rcx))));
        let set = |b: &mut Assembler| b.xor_self(Reg::Rcx);
        let other = |b: &mut Assembler| b.xor_self(Reg::Rax);
        assert!(still_known(|b| b.choose(is_zero, other, other)));
        assert!(!still_known(|b| b.choose(is_zero, set, other)));
        assert!(!still_known(|b| b.choose(is_zero, other, set)));
    }

    /// Whether setting `rcx` to 7 after `write` needs no instruction.
    fn holds_seven(write: impl FnOnce(&mut Assembler)) -> bool {
        let mut b = Assembler::default();
        write(&mut b);
        let before = b.clone().finish().unwrap().instructions().len();
        b.materialize(Reg::Rcx, 7);
        b.finish().unwrap().instructions().len() == before
    }

    #[test]
    fn a_value_written_by_code_that_may_be_skipped_is_not_known() {
        let set = |b: &mut Assembler| b.materialize(Reg::Rcx, 7);
        assert!(holds_seven(set));
        assert!(!holds_seven(|b| b.unless(Condition::Equal, set)));
        // The second part runs instead of the first, so it needs the value too.
        assert!(holds_seven(|b| b.choose(Condition::Equal, set, set)));
        let mut b = Assembler::default();
        b.choose(Condition::Equal, set, set);
        let sets = |inst: &&Inst| matches!(inst, Inst::Pop { dst: Reg::Rcx });
        let program = b.finish().unwrap();
        assert_eq!(program.instructions().iter().filter(sets).count(), 2);
    }

    #[test]
    fn the_low_half_of_an_address_is_not_known() {
        let mut b = Assembler::default();
        let data = faun_machine::ir::DataId(0);
        b.load_data_address(Reg::Rcx, data);
        b.mov_reg(Reg::Rax, Reg::Rcx, RegisterWidth::Low32);
        b.load_data_address(Reg::Rax, data);
        let copy = Inst::Move {
            dst: Reg::Rax,
            src: Reg::Rcx,
            width: RegisterWidth::Word,
        };
        assert_eq!(b.finish().unwrap().instructions()[2..], [copy]);
    }

    #[test]
    fn a_folded_constant_is_no_longer_in_its_register() {
        assert!(!still_known(|b| {
            assert!(b.fold_alu_immediate(Alu::Add, Reg::Rax, Reg::Rcx, 64));
        }));
    }

    #[test]
    fn a_value_follows_a_copy_and_an_exchange() {
        assert!(still_known(|b| {
            b.mov_reg(Reg::Rax, Reg::Rcx, RegisterWidth::Word);
            b.xor_self(Reg::Rcx);
            b.exchange(Reg::Rax, Reg::Rcx);
        }));
        assert!(!still_known(|b| b.exchange(Reg::Rax, Reg::Rcx)));
    }

    #[test]
    fn a_copy_of_32_bits_clears_the_rest() {
        let mut b = Assembler::default();
        b.materialize(Reg::Rcx, 0x7_0000_0009);
        b.mov_reg(Reg::Rax, Reg::Rcx, RegisterWidth::Low32);
        let before = b.clone().finish().unwrap().instructions().len();
        b.materialize(Reg::Rax, 9);
        assert_eq!(b.finish().unwrap().instructions().len(), before);
    }

    #[test]
    fn a_value_in_another_register_is_copied_unless_it_is_zero() {
        let second = |value| {
            let mut b = Assembler::default();
            b.materialize(Reg::Rcx, value);
            b.materialize(Reg::Rdx, value);
            b.finish().unwrap().instructions()[1]
        };
        let copy = |width| Inst::Move {
            dst: Reg::Rdx,
            src: Reg::Rcx,
            width,
        };
        assert_eq!(second(VALUE), copy(RegisterWidth::Low32));
        assert_eq!(second(1 << 40), copy(RegisterWidth::Word));
        assert_eq!(second(0), Inst::XorSelf { dst: Reg::Rdx });
    }
}
