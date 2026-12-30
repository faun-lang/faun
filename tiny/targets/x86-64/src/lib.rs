//! Emit a complete executable directly.
#[path = "../../elf.rs"]
mod elf;
mod emit;
#[path = "../../runtime.rs"]
mod runtime;

use faun_tiny::{Emitter, Target};
pub use runtime::Helper;

/// The helpers for [`X86_64Linux`] as a Rust table, for a build script.
#[must_use]
pub fn helpers() -> String {
    emit::table(runtime::LINUX, emit::Code::default)
}

/// Linux on x86-64, with the table from [`helpers`].
#[derive(Clone, Copy, Debug)]
pub struct X86_64Linux(pub &'static [Helper]);

impl Target for X86_64Linux {
    fn name(&self) -> &'static str {
        "x86_64-linux"
    }

    fn begin(&self, source: usize) -> Box<dyn Emitter> {
        Box::new(emit::Code::new(self.0, source))
    }

    fn has_host(&self) -> bool {
        true
    }
}
