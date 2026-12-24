//! `lower` decides what `_start` does and how linear memory is laid out.
//! `module` wraps that in the sections that make up a wasm file.

mod lower;
mod module;
mod system;
#[cfg(test)]
mod tests;

use faun_machine::ir::Program;
use faun_machine::targets::{ImageFile, Instructions, Target, find_routine};

const I32: u8 = 0x7F;
const I64: u8 = 0x7E;
const F64: u8 = 0x7C;
const FUNC_TYPE: u8 = 0x60;
const I32_CONST: u8 = 0x41;
const CALL: u8 = 0x10;
const DROP: u8 = 0x1A;
const END: u8 = 0x0B;

pub(crate) const WORD_BITS: u16 = 32;

/// The limits every engine shares, from the WebAssembly JavaScript interface.
/// A module past one is valid, and no engine loads it.
const LOCAL_COUNT: usize = 50_000;
const BODY_BYTES: usize = 7_654_321;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wasm32Wasi;

impl Target for Wasm32Wasi {
    fn call_abi(&self) -> faun_machine::targets::CallAbi {
        faun_machine::targets::CallAbi::Wasm
    }

    fn name(&self) -> &'static str {
        "wasm32-wasi"
    }

    fn title(&self) -> &'static str {
        "WASI"
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    /// WebAssembly has 64-bit locals and arithmetic beside 32-bit addresses.
    fn widest(&self) -> u16 {
        64
    }

    fn provides(&self, routine: &str) -> bool {
        find_routine(system::ROUTINES, routine).is_some()
    }

    // Keep default division tuning. Widening multiplies are cheap, but a
    // reciprocal costs at least as much fuel as native division.
    fn instructions(&self) -> Instructions {
        Instructions {
            shifts: faun_machine::ir::RegisterShifts::Supported,
            floats: true,
            select: true,
            counts: barb::Counts::ALL,
            blocks: faun_machine::ir::block::Native::Moves(
                faun_machine::ir::block::Placement::Inline,
            ),
            ..Instructions::default()
        }
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        // No body has more locals than the program has values, but for the
        // few it is lowered with.
        if program.values_count() + 100 <= LOCAL_COUNT {
            return Ok(());
        }
        let code = lower::lower(program);
        let functions = program.functions().iter();
        for (function, body) in functions.filter(|f| f.body().is_some()).zip(&code.bodies) {
            let locals = [body.locals, body.wides, body.doubles].iter().sum::<u32>();
            let locals = usize::try_from(locals).expect("a count fits") + body.params.len();
            let name = program.name(function.name);
            if locals > LOCAL_COUNT {
                return Err(format!(
                    "`{name}` holds {locals} values, and a WebAssembly function has at most {LOCAL_COUNT}"
                ));
            }
            if body.code.len() > BODY_BYTES {
                return Err(format!(
                    "`{name}` is {} bytes of code, and a WebAssembly function has at most {BODY_BYTES}",
                    body.code.len()
                ));
            }
        }
        Ok(())
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        module::encode(&lower::lower(program))
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Data(".wasm")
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
