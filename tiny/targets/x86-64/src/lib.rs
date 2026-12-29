//! Linux on x86-64. The emitter writes a static executable directly, with the
//! assembled runtime at its end.
#[path = "../../elf.rs"]
mod elf;
mod emit;
#[path = "../../runtime.rs"]
mod runtime;

use faun_tiny::{Emitter, Target};

/// Linux on x86-64.
#[derive(Clone, Copy, Debug)]
pub struct X86_64Linux;

impl Target for X86_64Linux {
    fn name(&self) -> &'static str {
        "x86_64-linux"
    }

    fn begin(&self, source: usize) -> Box<dyn Emitter> {
        Box::new(emit::Code::new(source))
    }
}
