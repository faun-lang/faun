//! `lower` decides what `_start` does and where things sit in linear
//! memory; `module` wraps that in the sections a wasm file is made of.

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

/// How wide this machine's own word is, which is the widest value it holds
/// and what any class but a fixed one means here.
pub(crate) const WORD_BITS: u16 = 32;

/// This target, for whoever is choosing between them.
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

    /// The streams', and the system's cryptographically secure generator and clocks.
    fn provides(&self) -> &'static [&'static str] {
        faun_core::targets::HOSTED
    }

    /// `i32.popcnt`, `i32.ctz` and `i32.clz`, each one instruction; a word
    /// of 64 bits is counted a half at a time, as it is held.
    fn counts(&self) -> barb::Counts {
        barb::Counts::ALL
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        startup_parameters(program, self.name())
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        module::encode(&lower::lower(program))
    }

    /// A module named `output.wasm`, for a WASI runtime to run.
    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, ".wasm", image, false)
    }
}

struct Code {
    bodies: Vec<Body>,
    entry: usize,
    data: Vec<Segment>,
    /// The WASI functions this module calls, in index order. A module that
    /// calls none imports none, and declares no memory for them to read.
    imports: Vec<&'static str>,
    has_memory: bool,
}

struct Segment {
    offset: u32,
    bytes: Vec<u8>,
}

/// Instructions without the local declarations or the trailing `end`.
struct Body {
    params: u32,
    locals: u32,
    returns: u32,
    code: Vec<u8>,
}
