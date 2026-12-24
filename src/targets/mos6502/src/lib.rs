//! The MOS 6502, under cc65's sim65 and in a Nintendo Entertainment System.
//!
//! One code generator writes for both. The `machine` module holds where they
//! differ, and `nes` holds what a cartridge has in place of sim65's hooks.
//!
//! A word is sixteen bits and the registers are eight, so every word
//! operation is two byte operations with a carry. A function that never
//! calls itself again keeps its frame at a fixed address in the zero page
//! where it fits; other frames live on a software stack. The hardware stack
//! holds only return addresses, so recursion is bounded at 128 deep. A program without recursion is rejected if its
//! calls or frames would not fit, and a recursive one checks its stack.

#[cfg(test)]
mod abi_tests;
mod asm;
mod calls;
mod image;
mod lower;
mod machine;
mod nes;
mod place;
mod split;
mod system;
#[cfg(test)]
mod tests;

use faun_machine::ir::natural::Heap;
use faun_machine::ir::{Budget, Op, Program};
use faun_machine::targets::{CallAbi, CodeSpace, ImageFile, Target, Tuning, find_routine};

pub use machine::Mos6502;
pub use machine::Mos6502::{Nes as Mos6502Nes, Sim65 as Mos6502Sim65};

/// sim65 loads the image here.
const LOAD: u16 = 0x0200;

/// sim65's hooks take their arguments on this C stack, and nothing else
/// uses it.
const CSP: u8 = 0x02;
const CSTACK_TOP: u16 = 0xFE00;
/// Opening a file takes three words there, and no other hook takes more.
const HOOK_BYTES: u16 = 6;

const FP: u8 = 0x04;

const T0: u8 = 0x06;
const T1: u8 = 0x08;
const PTR: u8 = 0x0A;
/// Returning a list's two words in pairs saves a heap cell on every call.
const R0: u8 = 0x0C;
const RESULT_COUNT: u8 = 4;
/// Past the frame's page pointers. Sixteen pairs: a cell on the heap for
/// what was past four cost 6% of the suite's cycles and 3% of its images.
const ARGS: u8 = FQ + 2 * 15;
const ARG_COUNT: u8 = 16;
/// What is left of the zero page holds the frames of functions that never
/// call themselves, each at an offset of its own.
const FIXED_FRAMES: u8 = ARGS + 2 * ARG_COUNT;

/// Each home costs a save and a restore around calls, so the count is
/// modest.
const HOMES: u8 = 0x16;
const HOME_COUNT: u8 = 16;

/// How many arguments there are, and where their addresses are.
const ARGC: u8 = HOMES + 2 * HOME_COUNT;
const ARGV: u8 = ARGC + 2;

/// A function whose frame passes 256 bytes sets this to `FP` plus 256 on
/// entry and after each call, since a callee sets its own.
const FQ: u8 = ARGV + 2;

/// The simulator handles a `jmp` or `jsr` to one of these addresses.
const HOOK_OPEN: u16 = 0xFFF4;
const HOOK_CLOSE: u16 = 0xFFF5;
const HOOK_READ: u16 = 0xFFF6;
const HOOK_WRITE: u16 = 0xFFF7;
const HOOK_ARGS: u16 = 0xFFF8;
const HOOK_EXIT: u16 = 0xFFF9;

pub(crate) fn globals_offset(program: &Program) -> usize {
    let data = program.data().len();
    // A natural's object, or a cell, must be on an even address.
    if program.globals().is_empty() || !program.has_runtime_objects() {
        data
    } else {
        data.next_multiple_of(2)
    }
}

/// The machine holds no value wider than this, and every class except a
/// fixed one is this wide.
pub(crate) const WORD_BITS: u16 = 16;

impl Target for Mos6502 {
    fn call_abi(&self) -> CallAbi {
        CallAbi::ZeroPage
    }

    fn name(&self) -> &'static str {
        match self {
            Self::Sim65 => "mos6502-sim65",
            Self::Nes => "mos6502-nes",
        }
    }

    fn title(&self) -> &'static str {
        match self {
            Self::Sim65 => "sim65",
            Self::Nes => "NES",
        }
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    fn provides(&self, routine: &str) -> bool {
        find_routine(self.table(), routine).is_some()
    }

    fn heap(&self) -> Heap {
        Heap::Owned
    }

    fn code_space(&self) -> CodeSpace {
        CodeSpace::Scarce
    }

    fn budget(&self) -> Budget {
        Budget::new(
            usize::from(ARG_COUNT),
            usize::from(RESULT_COUNT),
            TRANSFER_COUNT,
        )
    }

    /// The 6502 has no instruction that multiplies or divides, joins two bytes
    /// only by moving them, and reads a word at any byte.
    fn tuning(&self) -> Tuning {
        Tuning {
            software_division: true,
            joined_reads: 16,
            // The product of two 32-bit numbers takes four. A 64-bit one
            // takes ten, over a thousand bytes each time it is written.
            written_products: Some(4),
            ..Tuning::default()
        }
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        let target = self.name();
        for function in program.functions() {
            let name = program.name(function.name);
            if function.params.len() > usize::from(ARG_COUNT) {
                return Err(format!(
                    "{target} function `{name}` has {} parameters; at most {ARG_COUNT} are supported",
                    function.params.len()
                ));
            }
            if function.returns.classes().len() > usize::from(RESULT_COUNT) {
                return Err(format!(
                    "{target} function `{name}` has {} results; at most {RESULT_COUNT} are supported",
                    function.returns.classes().len()
                ));
            }
            let reserves = function.body().is_some_and(|body| {
                program
                    .walk_within(body)
                    .any(|(op, _)| matches!(op, Op::Frame { .. }))
            });
            if reserves {
                return Err(format!(
                    "{target} function `{name}` reserves a frame slot (`Op::Frame`), and this target has no stack for one"
                ));
            }
        }
        // Only laying the code out tells how large it is.
        lower::lower(program, *self).map(|_| ())
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        let code = lower::lower(program, *self)
            .expect("an accepted program fits the machine")
            .code();
        match self {
            Self::Sim65 => image::image(&code, program),
            Self::Nes => nes::image(&code, program),
        }
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Data(match self {
            Self::Sim65 => ".bin",
            Self::Nes => ".nes",
        })
    }
}

/// This is far more than a loop or a branch carries, yet too few for one
/// edge to fill a frame; values past it go in a cell, which costs an
/// allocation on every iteration.
const TRANSFER_COUNT: usize = 32;

struct Code {
    bytes: Vec<u8>,
    /// Where the code is loaded, just past the data.
    origin: u16,
    /// Where the code is entered, which its layout may move past the origin.
    entry: u16,
}
