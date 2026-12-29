//! macOS and Linux on arm64. The emitter writes an executable directly, with
//! the compiled runtime in it.
mod arith;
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

/// macOS on Apple silicon.
#[derive(Clone, Copy, Debug)]
pub struct Aarch64Macos;

impl Target for Aarch64Macos {
    fn name(&self) -> &'static str {
        "aarch64-macos"
    }

    fn begin(&self, source: usize) -> Box<dyn Emitter> {
        Box::new(Code::new(System::Macos, source))
    }
}

/// Linux on arm64. It has the same code as macOS, apart from system calls and
/// the format of the file, and is easier to test.
#[derive(Clone, Copy, Debug)]
pub struct Aarch64Linux;

impl Target for Aarch64Linux {
    fn name(&self) -> &'static str {
        "aarch64-linux"
    }

    fn begin(&self, source: usize) -> Box<dyn Emitter> {
        Box::new(Code::new(System::Linux, source))
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum System {
    Macos,
    #[default]
    Linux,
}

impl System {
    const fn runtime(self) -> &'static [u8] {
        match self {
            Self::Macos => include_bytes!(concat!(env!("OUT_DIR"), "/macos.bin")),
            Self::Linux => runtime::LINUX,
        }
    }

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
