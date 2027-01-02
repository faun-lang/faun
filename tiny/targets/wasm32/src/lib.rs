//! Emit a WebAssembly module that uses WASI.
//!
//! Every value is a local of 64 bits, and an address is the lower half of one. The
//! engine allocates registers, so unlike the other targets this one writes each
//! function from its start to its end.
mod arith;
mod emit;
mod encode;
mod flow;
mod helpers;
mod memory;
mod module;
#[allow(dead_code, reason = "the other targets need the rest")]
#[path = "../../runtime.rs"]
mod runtime;

use faun_tiny::{Emitter, Target};
pub use helpers::Helper;

/// The helpers for [`Wasm32Wasi`] as a Rust table, for a build script.
#[must_use]
pub fn helpers() -> String {
    helpers::table(runtime::ROUTINES)
}

/// WASI on WebAssembly, with the table from [`helpers`].
#[derive(Clone, Copy, Debug)]
pub struct Wasm32Wasi(pub &'static [Helper]);

impl Target for Wasm32Wasi {
    fn name(&self) -> &'static str {
        "wasm32-wasi"
    }

    fn extension(&self) -> Option<&'static str> {
        Some("wasm")
    }

    fn runner(&self) -> &'static [&'static str] {
        &[
            "wasmtime",
            "run",
            "--dir=.",
            "-Sinherit-env=y",
            "-Wmax-wasm-stack=134217728",
        ]
    }

    fn begin(&self, source: usize) -> Box<dyn Emitter> {
        Box::new(emit::Code::new(self.0, source))
    }
}
