//! Writes code while tracking which registers hold a known constant.

use faun_machine::ir::DataId;

use crate::machine::{Assembler, Reg, RegisterWidth};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Known {
    Integer(u64),
    Data(DataId),
}

/// An assembler that loads a constant only where no register holds it.
///
/// Code written straight to [`Self::asm`] changes registers unseen, so it must
/// [`forget`](Self::forget) them.
#[derive(Debug, Default)]
pub(crate) struct Emitter {
    pub(crate) asm: Assembler,
    pub(crate) known: [Option<Known>; 32],
    pub(crate) runs: Runs,
}

/// How often the code being written runs. A small number is written in two
/// short instructions, through the stack, only where that is once.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Runs {
    #[default]
    Once,
    Repeatedly,
}

impl Emitter {
    pub(crate) fn materialize(&mut self, dst: Reg, value: u64) {
        let known = Known::Integer(value);
        if self.known[dst.index()] == Some(known) {
            return;
        }
        let source = self.known.iter().enumerate().find_map(|(at, &contents)| {
            (contents == Some(known))
                .then(|| Reg::from_index(at))
                .flatten()
        });
        if value != 0
            && let Some(source) = source
        {
            self.mov_reg(
                dst,
                source,
                if u32::try_from(value).is_ok() {
                    RegisterWidth::Low32
                } else {
                    RegisterWidth::Word
                },
            );
        } else {
            materialize(&mut self.asm, dst, value, self.runs);
            self.known[dst.index()] = Some(known);
        }
    }

    pub(crate) fn load_data_address(&mut self, dst: Reg, data: DataId) {
        let known = Known::Data(data);
        if self.known[dst.index()] == Some(known) {
            return;
        }
        if let Some(source) = self.known.iter().enumerate().find_map(|(at, &contents)| {
            (contents == Some(known))
                .then(|| Reg::from_index(at))
                .flatten()
        }) {
            self.mov_reg(dst, source, RegisterWidth::Word);
        } else {
            self.asm.load_data_address(dst, data);
            self.known[dst.index()] = Some(known);
        }
    }

    /// The address `offset` into the thread's own copy of the globals, whose
    /// address its block starts with.
    pub(crate) fn load_thread_data_address(&mut self, dst: Reg, data: DataId, offset: i32) {
        if self.known[dst.index()] == Some(Known::Data(data)) {
            return;
        }
        self.asm.load_thread(dst, 0);
        if offset != 0 {
            self.asm.add3(dst, dst, None, offset);
        }
        self.known[dst.index()] = Some(Known::Data(data));
    }

    pub(crate) fn mov_reg(&mut self, dst: Reg, src: Reg, width: RegisterWidth) {
        self.asm.mov_reg(dst, src, width);
        self.known[dst.index()] = match (width, self.known[src.index()]) {
            (RegisterWidth::Word, known) => known,
            (RegisterWidth::Low32, Some(Known::Integer(value))) if u32::try_from(value).is_ok() => {
                Some(Known::Integer(value))
            }
            _ => None,
        };
    }

    pub(crate) fn forget(&mut self, reg: Reg) {
        self.known[reg.index()] = None;
    }

    pub(crate) fn forget_all(&mut self) {
        self.known.fill(None);
    }
}

pub(crate) fn materialize(asm: &mut Assembler, dst: Reg, value: u64, runs: Runs) {
    if value == 0 {
        asm.xor_self(dst);
    } else if runs == Runs::Once
        && let Ok(small) = i8::try_from(value.cast_signed())
    {
        asm.push_imm8(small);
        asm.pop(dst);
    } else if let Ok(unsigned) = u32::try_from(value) {
        asm.mov_imm32(dst, unsigned);
    } else if let Ok(signed) = i32::try_from(value.cast_signed()) {
        asm.mov_sext_imm32(dst, signed);
    } else {
        asm.mov_imm64(dst, value);
    }
}
