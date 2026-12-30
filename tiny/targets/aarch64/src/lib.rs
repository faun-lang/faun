//! Emit a complete executable directly.
mod arith;
mod counts;
#[path = "../../elf.rs"]
mod elf;
mod emit;
mod encode;
mod exact;
#[path = "../../homes.rs"]
mod homes;
mod macho;
#[path = "../../runtime.rs"]
mod runtime;

use emit::Code;
use faun_tiny::{Emitter, Target};
pub use runtime::Helper;

#[expect(clippy::unreadable_literal, reason = "generated numeric table")]
const MACOS: &[runtime::Routine] = {
    use faun_tiny::ssa::Bin;
    use runtime::{Op, Routine, Step};
    include!(concat!(env!("OUT_DIR"), "/macos.rs"))
};

/// The helpers for [`Aarch64Macos`] as a Rust table, for a build script.
#[must_use]
pub fn macos_helpers() -> String {
    emit::table(MACOS, || Code::new(System::Macos, &[], 0))
}

/// The helpers for [`Aarch64Linux`] as a Rust table, for a build script.
#[must_use]
pub fn linux_helpers() -> String {
    emit::table(runtime::LINUX, || Code::new(System::Linux, &[], 0))
}

/// macOS on Apple silicon, with the table from [`macos_helpers`].
#[derive(Clone, Copy, Debug)]
pub struct Aarch64Macos(pub &'static [Helper]);

impl Target for Aarch64Macos {
    fn name(&self) -> &'static str {
        "aarch64-macos"
    }

    fn begin(&self, source: usize) -> Box<dyn Emitter> {
        Box::new(Code::new(System::Macos, self.0, source))
    }
}

/// Linux on arm64. It has the same code as macOS, apart from system calls and
/// the format of the file, and is easier to test. It takes the table from
/// [`linux_helpers`].
#[derive(Clone, Copy, Debug)]
pub struct Aarch64Linux(pub &'static [Helper]);

impl Target for Aarch64Linux {
    fn name(&self) -> &'static str {
        "aarch64-linux"
    }

    fn begin(&self, source: usize) -> Box<dyn Emitter> {
        Box::new(Code::new(System::Linux, self.0, source))
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum System {
    Macos,
    #[default]
    Linux,
}

impl System {
    /// The bytes before the code, a multiple of 8.
    const fn headers(self) -> usize {
        match self {
            Self::Macos => macho::HEADERS,
            Self::Linux => elf::HEADERS,
        }
    }

    /// Complete an image that starts with room for the headers and then the
    /// code. The program starts with the first instruction.
    fn finish(self, image: &mut Vec<u8>) {
        match self {
            Self::Macos => macho::finish(image),
            Self::Linux => elf::headers(image, elf::HEADERS, 183, 65536), // EM_AARCH64
        }
    }
}
