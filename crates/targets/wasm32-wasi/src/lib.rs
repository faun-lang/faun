//! `lower` decides what `_start` does and how linear memory is laid out.
//! `module` wraps that in the sections that make up a wasm file.

mod lower;
mod module;
#[cfg(test)]
mod tests;

use std::io;
use std::path::{Path, PathBuf};

use faun_machine::ir::Program;
use faun_machine::targets::{Target, write_image};

const I32: u8 = 0x7F;
const I64: u8 = 0x7E;
const F64: u8 = 0x7C;
const FUNC_TYPE: u8 = 0x60;
const I32_CONST: u8 = 0x41;
const CALL: u8 = 0x10;
const DROP: u8 = 0x1A;
const END: u8 = 0x0B;

pub(crate) const WORD_BITS: u16 = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wasm32Wasi;

impl Target for Wasm32Wasi {
    fn call_abi(&self) -> faun_machine::targets::CallAbi {
        faun_machine::targets::CallAbi::Wasm
    }

    fn name(&self) -> &'static str {
        "wasm32-wasi"
    }

    fn shifts_by_register(&self) -> bool {
        true
    }

    fn cheap_high_product_bits(&self) -> u16 {
        32
    }

    fn reciprocal_division_bits(&self) -> u16 {
        // Widening multiplies are cheap, but a reciprocal costs at least
        // as much fuel as native division at every width tested.
        0
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    /// WebAssembly has 64-bit locals and arithmetic beside 32-bit addresses.
    fn widest(&self) -> u16 {
        64
    }

    fn provides(&self, routine: &str) -> bool {
        lower::Performed::named(routine).is_some()
    }

    fn floats(&self) -> bool {
        true
    }

    /// `select` chooses between two values.
    fn chooses(&self) -> bool {
        true
    }

    /// Each count is one instruction: `i32.popcnt`, `i32.ctz` or `i32.clz`.
    fn counts(&self) -> barb::Counts {
        barb::Counts::ALL
    }

    /// `memory.copy` and `memory.fill`; WebAssembly has no comparison or
    /// search of memory.
    fn blocks(&self) -> faun_machine::ir::block::Native {
        faun_machine::ir::block::Native::Moves(faun_machine::ir::block::Placement::Inline)
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        module::encode(&lower::lower(program))
    }

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, ".wasm", image, false)
    }
}

struct Code {
    bodies: Vec<Body>,
    entry: usize,
    data: Vec<Segment>,
    /// Where the globals end, which the segments need not reach.
    memory_end: u32,
    /// Where the stack of frame slots begins, below which it grows, where
    /// a body has slots.
    stack_top: Option<u32>,
    /// The WASI functions the module calls, in index order.
    imports: Vec<&'static str>,
    has_memory: bool,
}

struct Segment {
    offset: u32,
    bytes: Vec<u8>,
}

/// The instructions exclude the local declarations and the trailing `end`.
struct Body {
    /// The type of each parameter, and of each result.
    params: Vec<u8>,
    returns: Vec<u8>,
    locals: u32,
    /// `i64` locals, numbered after the `i32` ones, and `f64` locals after
    /// those.
    wides: u32,
    doubles: u32,
    code: Vec<u8>,
}
