//! Code whose registers are allocated, and the constants it reads.

use faun_machine::ir::{DataId, FunctionId, Line, Program};
use faun_machine::targets::code::Code;

use super::{Inst, Label, Memory, SlotOffset as _};

#[derive(Debug)]
pub(crate) struct Allocated {
    /// Every label is bound, which the builder checks when it finishes.
    pub(super) code: Code<Inst>,
    /// The functions are in layout order.
    pub(super) functions: Vec<(FunctionId, Label)>,
    /// Where each number a [`Inst::LoadConstant`] reads is in the program's
    /// data, once [`Self::place_constants`] has put them there.
    pub(super) constants: Constants,
}

/// The numbers the code loads, each once in the program's data for each
/// width it is read at.
#[derive(Debug, Default)]
pub(crate) struct Constants {
    placed: rustc_hash::FxHashMap<Constant, DataId>,
}

/// A number and how many bytes of it an instruction reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Constant {
    pub(crate) value: u64,
    pub(crate) bytes: usize,
}

impl Inst {
    /// The constant it reads from the program's data, if any.
    pub(crate) fn constant(&self) -> Option<Constant> {
        match *self {
            Self::LoadConstant { value, .. } => Some(Constant {
                value,
                bytes: if value <= 0xFFFF_FFFF { 4 } else { 8 },
            }),
            Self::FloatWithConstant { float, value, .. } => Some(Constant {
                value,
                bytes: usize::from(float.format.bits() / 8),
            }),
            Self::FloatCompareConstant { value, bits, .. } => Some(Constant {
                value,
                bytes: usize::from(bits / 8),
            }),
            _ => None,
        }
    }
}

impl Constants {
    /// Where the data must start: on a word where it holds constants.
    pub(crate) fn alignment(&self) -> usize {
        if self.placed.is_empty() { 1 } else { 8 }
    }

    /// # Panics
    /// If the number was not placed, which encoding before
    /// [`Allocated::place_constants`] would be.
    pub(crate) fn data(&self, constant: Constant) -> DataId {
        *self
            .placed
            .get(&constant)
            .unwrap_or_else(|| panic!("{constant:?} is placed before encoding"))
    }
}

impl Allocated {
    /// Returns each function and its first instruction, in layout order.
    pub(crate) fn functions(&self) -> impl Iterator<Item = (FunctionId, usize)> + '_ {
        self.functions
            .iter()
            .map(|&(function, label)| (function, self.label_position(label)))
    }

    pub(crate) fn instructions(&self) -> &[Inst] {
        self.code.insts()
    }

    /// Where source wrote each instruction.
    pub(crate) fn lines(&self) -> &[Line] {
        self.code.lines()
    }

    /// Adds the numbers the code loads to the program's data, once each:
    /// the 8-byte ones, then the 4-byte ones, the first on a word, so that
    /// none crosses a cache line. A program that loads none keeps its data
    /// as it was.
    pub(crate) fn place_constants(&mut self, program: &mut Program) {
        let mut constants: Vec<Constant> = Vec::new();
        for constant in self.code.insts().iter().filter_map(Inst::constant) {
            if !constants.contains(&constant) {
                constants.push(constant);
            }
        }
        if constants.is_empty() {
            return;
        }
        constants.sort_by_key(|constant| core::cmp::Reverse(constant.bytes));
        let padding = program.data().len().next_multiple_of(8) - program.data().len();
        if padding > 0 {
            program.intern(&[0; 8][..padding]);
        }
        for constant in constants {
            let bytes = constant.value.to_le_bytes();
            let data = program.intern(&bytes[..constant.bytes]);
            self.constants.placed.insert(constant, data);
        }
    }

    pub(crate) const fn constants(&self) -> &Constants {
        &self.constants
    }

    /// # Panics
    /// Never: finishing checked that every label is bound.
    pub(crate) fn label_position(&self, label: Label) -> usize {
        self.code
            .position(label)
            .expect("finishing checked every label is bound")
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one local validity check per allocated instruction family"
    )]
    pub(super) fn verify(&self) -> Result<(), String> {
        for (at, inst) in self.instructions().iter().enumerate() {
            if !inst.has_valid_banks() {
                return Err(format!("x86 instruction {at} has invalid register banks"));
            }
            match *inst {
                Inst::Call { target } | Inst::Jump { target, .. }
                    if target.index() >= self.code.labels().len() =>
                {
                    return Err(format!("x86 instruction {at} refers to an unknown label"));
                }
                Inst::Narrow { bits, .. }
                | Inst::Alu { bits, .. }
                | Inst::AluImmediate { bits, .. }
                    if bits > 64 =>
                {
                    return Err(format!("x86 instruction {at} has unsupported width {bits}"));
                }
                Inst::Shift { bits, .. } if bits == 0 || bits > 64 => {
                    return Err(format!("x86 instruction {at} has unsupported width {bits}"));
                }
                Inst::RotateLeft { bits, .. } if !matches!(bits, 8 | 16 | 32 | 64) => {
                    return Err(format!("x86 rotate has unsupported width {bits}"));
                }
                Inst::RotateLeft { dst, src, bits, by }
                    if dst != src && (by.is_none() || bits < 32) =>
                {
                    return Err(format!(
                        "x86 rotate at {at} needs its input in the destination"
                    ));
                }
                Inst::OpenFrame { slots } | Inst::CloseFrame { slots } if slots == 0 => {
                    return Err(format!(
                        "x86 instruction {at} has an empty frame adjustment"
                    ));
                }
                Inst::OpenFrame { slots } | Inst::CloseFrame { slots }
                    if slots.checked_mul(8).is_none() =>
                {
                    return Err(format!("x86 instruction {at} has a frame over 4 GiB"));
                }
                Inst::LoadFrame { slot, .. }
                | Inst::StoreFrame { slot, .. }
                | Inst::CompareMemory {
                    memory: Memory::Frame(slot),
                    ..
                } if slot.checked_offset().is_none() => {
                    return Err(format!(
                        "x86 instruction {at} refers past the 4 GiB frame limit"
                    ));
                }
                _ => {}
            }
        }
        Ok(())
    }
}
