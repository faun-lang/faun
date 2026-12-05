//! `lower` decides what `_start` does and how linear memory is laid out.
//! `module` wraps that in the sections that make up a wasm file.

mod lower;
mod module;
#[cfg(test)]
mod tests;

use std::io;
use std::path::{Path, PathBuf};

use faun_core::ir::Program;
use faun_core::targets::{Target, startup_parameters, write_image};

const I32: u8 = 0x7F;
const I64: u8 = 0x7E;
const FUNC_TYPE: u8 = 0x60;
const I32_CONST: u8 = 0x41;
const CALL: u8 = 0x10;
const DROP: u8 = 0x1A;
const END: u8 = 0x0B;

/// The word is the widest value this machine stores. Every class except a
/// fixed-width one has the word's width here.
pub(crate) const WORD_BITS: u16 = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wasm32Wasi;

impl Target for Wasm32Wasi {
    fn name(&self) -> &'static str {
        "wasm32-wasi"
    }

    fn shifts_by_register(&self) -> bool {
        true
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    /// Provides the stream routines, and the system's cryptographically
    /// secure random generator and clocks.
    fn provides(&self) -> &'static [&'static str] {
        faun_core::targets::HOSTED
    }

    /// Each count is one instruction: `i32.popcnt`, `i32.ctz` or `i32.clz`.
    /// A 64-bit word is counted one half at a time, as it is stored.
    fn counts(&self) -> barb::Counts {
        barb::Counts::ALL
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        startup_parameters(program, self.name())
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        module::encode(&lower::lower(program))
    }

    /// Writes a module named `output.wasm` for a WASI runtime to run.
    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, ".wasm", image, false)
    }
}

struct Code {
    bodies: Vec<Body>,
    entry: usize,
    data: Vec<Segment>,
    /// The WASI functions the module calls, in index order. A module that
    /// calls none of them imports nothing. It then declares no memory for
    /// them to read.
    imports: Vec<&'static str>,
    has_memory: bool,
}

struct Segment {
    offset: u32,
    bytes: Vec<u8>,
}

/// The instructions exclude the local declarations and the trailing `end`.
struct Body {
    params: u32,
    locals: u32,
    returns: u32,
    code: Vec<u8>,
}
