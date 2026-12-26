//! A finished program: its instructions, and the float constants they load.

use faun_machine::ir::{DataId, FunctionId, Line, Program};
use faun_machine::targets::code::Code;

use super::{Inst, Label, Memory, frame_bytes};

#[derive(Debug)]
pub(crate) struct Allocated {
    /// Every label is bound. [`super::Assembler::finish`] checks this.
    pub(super) code: Code<Inst>,
    /// The first label of each function, in the order of the code.
    pub(super) functions: Vec<(FunctionId, Label)>,
    /// Empty until [`Self::place_constants`] runs.
    pub(super) constants: Constants,
}

/// Where each float constant is in the program's data.
#[derive(Debug, Default)]
pub(crate) struct Constants {
    placed: rustc_hash::FxHashMap<Constant, DataId>,
}

/// A number, and how many bytes of it an instruction reads.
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
    /// The alignment that the program's data needs for them.
    pub(crate) fn alignment(&self) -> usize {
        if self.placed.is_empty() { 1 } else { 8 }
    }

    /// # Panics
    /// If [`Allocated::place_constants`] has not run.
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

    /// The source line of each instruction.
    pub(crate) fn lines(&self) -> &[Line] {
        self.code.lines()
    }

    /// Adds each float constant that the code loads to the program's data. The
    /// 8-byte ones come first and are aligned, so that none crosses a cache
    /// line.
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
                    if frame_bytes(slots).is_none() =>
                {
                    return Err(format!("x86 instruction {at} has a frame over 2 GiB"));
                }
                Inst::Load {
                    from: Memory::Frame(slot),
                    ..
                }
                | Inst::Store {
                    to: Memory::Frame(slot),
                    ..
                }
                | Inst::CompareMemory {
                    memory: Memory::Frame(slot),
                    ..
                } if frame_bytes(slot.number()).is_none() => {
                    return Err(format!(
                        "x86 instruction {at} refers past the 2 GiB frame limit"
                    ));
                }
                _ => {}
            }
        }
        Ok(())
    }
}
