//! Contracts and shared preparation for compiler targets.
//!
//! Each backend implements [`Target`], which describes the machine and generates
//! code for it. All of them share [`prepare`](prepare()).
//! Targets share [`bytes`], [`code`] and [`jumps`].

mod accept;
pub mod bytes;
pub mod code;
pub mod jumps;
mod prepare;

pub use accept::Accepted;
pub(crate) use prepare::Legalized;
pub use prepare::{compile, pass_names, prepare, prepare_reported, prepare_watched, with_claims};

use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

use crate::ir::Budget;
use crate::ir::RegisterShifts;
use crate::ir::natural::{Heap, WordAccess};

/// How much room a target has for a program's code. Where it is scarce the
/// shared runtime calls a routine for what it otherwise does inline, and
/// leaves out what only saves time.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CodeSpace {
    #[default]
    Ample,
    Scarce,
}

/// Where an internal call transfers values.
#[derive(Clone, Copy, Debug, Default)]
pub enum CallAbi {
    #[default]
    Direct,
    Registers {
        arguments: usize,
        results: usize,
    },
    Wasm,
    ZeroPage,
}

/// Operations available to instruction selection. The default expands
/// unsupported operations in machine IR or uses the standard definitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each instruction can be supported independently"
)]
pub struct Instructions {
    pub shifts: RegisterShifts,
    pub wide_product: bool,
    /// Carry across digits in the flags using [`crate::ir::natural::DIGIT_RUNS`].
    pub digit_runs: bool,
    pub select: bool,
    /// Whether [`crate::ir::Op::Frame`] can reserve memory in a function's frame.
    pub frame_slots: bool,
    pub floats: bool,
    /// How a recognized `fma` runs, where `floats` is set.
    pub fused: crate::platform::Fused,
    pub counts: barb::Counts,
    /// Whether it puts the bytes of a word of 16, 32 or 64 bits in the
    /// opposite order.
    pub swaps_bytes: bool,
    pub blocks: crate::ir::block::Native,
    /// Whether it converts a float below 2^63 to a word, rounded toward
    /// zero, where `floats` is set and the word has 64 bits.
    pub truncates: bool,
    /// Whether it rounds a float to an integer value under each of
    /// [`barb::float::Rounding`]'s rules, where `floats` is set.
    pub integral: bool,
}

impl Default for Instructions {
    fn default() -> Self {
        Self {
            shifts: RegisterShifts::Unavailable,
            wide_product: false,
            digit_runs: false,
            select: false,
            frame_slots: false,
            floats: false,
            fused: crate::platform::Fused::Software,
            counts: barb::Counts::NONE,
            swaps_bytes: false,
            blocks: crate::ir::block::Native::Nothing,
            truncates: false,
            integral: false,
        }
    }
}

/// Which rewrites pay for themselves on this target.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tuning {
    /// Pack independent byte operations on targets with cheap unaligned word access.
    pub packed_bytes: Option<crate::ir::byte_lanes::Batch>,
    /// Replace cheap branches with a conditional select.
    pub prefer_select: bool,
    /// Compute a remainder from a quotient by multiplying and subtracting.
    pub reuse_quotient: bool,
    /// Largest width where multiplying by a reciprocal beats constant division.
    /// Zero keeps native division at every width.
    pub constant_division_bits: u16,
    /// Division is a routine rather than an instruction, so a number below
    /// twice a constant divisor is divided by one comparison and subtraction.
    pub software_division: bool,
    /// Widest word, in bits, read at any byte that is cheaper than joining
    /// the bytes read one by one, little-endian. Zero joins none.
    pub joined_reads: u16,
    /// The most products of words written out for one product wider than a
    /// word. One that takes more calls a routine, which saves code and costs
    /// time. Without a number, every product is written out.
    pub written_products: Option<usize>,
}

/// How to name and mark an image on disk. The suffix is added to an output
/// name that lacks it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImageFile {
    Data(&'static str),
    /// Mark the file executable.
    Executable(&'static str),
}

impl ImageFile {
    /// Writes `image` to a file and returns its path. The path is `output` with
    /// this kind's suffix added if it is missing, as in `hello.exe`.
    ///
    /// If a program is already there, a new file replaces it, because it may be
    /// running. Linux doesn't let anything write to a running program, and macOS
    /// stops a program that is started from a file that has changed.
    ///
    /// # Errors
    /// Returns the error from the file system.
    pub fn write(self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        let (Self::Data(suffix) | Self::Executable(suffix)) = self;
        let is_named = output
            .extension()
            .is_some_and(|extension| extension == suffix.trim_start_matches('.'));
        let mut path = output.as_os_str().to_owned();
        if !is_named {
            path.push(suffix);
        }
        let path = PathBuf::from(path);
        // A device or a link is written to, and stays what it is.
        let is_replaced = matches!(self, Self::Executable(_))
            && std::fs::symlink_metadata(&path).map_or(true, |existing| existing.is_file());
        if !is_replaced {
            self.write_to(&path, image)?;
            return Ok(path);
        }
        let mut unfinished = path.as_os_str().to_owned();
        unfinished.push(format!(".{}.tmp", std::process::id()));
        let unfinished = PathBuf::from(unfinished);
        let result = self
            .write_to(&unfinished, image)
            .and_then(|()| std::fs::rename(&unfinished, &path));
        if result.is_err() {
            // The first error is the one to report.
            let _ = std::fs::remove_file(&unfinished);
        }
        result.map(|()| path)
    }

    fn write_to(self, path: &Path, image: &[u8]) -> io::Result<()> {
        std::fs::write(path, image)?;
        #[cfg(unix)]
        if matches!(self, Self::Executable(_)) {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755))?;
        }
        // Only Unix marks a file executable.
        #[cfg(not(unix))]
        let _ = self;
        Ok(())
    }
}

/// The machine and image format a backend supports.
///
/// Implement [`Self::name`], [`Self::word`], [`Self::provides`] and [`Self::emit`]
/// for a new backend.
///
/// Describe available operations in [`Self::instructions`]
/// and profitable rewrites in [`Self::tuning`]. Override layout, calling
/// convention and image defaults where the platform requires it.
pub trait Target: fmt::Debug {
    fn name(&self) -> &'static str;

    /// What a person calls the system, as documentation names it. No two
    /// targets share one.
    fn title(&self) -> &'static str {
        self.name()
    }

    /// Unbounded naturals are legalized separately from fixed widths.
    fn word(&self) -> u16;

    /// The widest number held as one value; a wider one is split into words.
    fn widest(&self) -> u16 {
        self.word()
    }

    /// The address width defaults to a word. See
    /// [`crate::platform::Routines::with_address`].
    fn address(&self) -> u16 {
        self.word()
    }

    /// Whether the target performs a routine, by its name in the target's Faun
    /// package or by one the compiler calls itself.
    fn provides(&self, routine: &str) -> bool;

    fn instructions(&self) -> Instructions {
        Instructions::default()
    }

    /// The name of the instruction set level the target is built for, where
    /// it has levels.
    fn level(&self) -> Option<&'static str> {
        None
    }

    /// The target at each level it can be built for, lowest first, or none.
    /// A level changes how fast a program runs, never what it computes.
    fn levels(&self) -> &'static [&'static dyn Target] {
        &[]
    }

    fn tuning(&self) -> Tuning {
        Tuning::default()
    }

    fn routines(&self) -> crate::platform::Routines {
        let instructions = self.instructions();
        let routines = crate::platform::Routines::builtin()
            .with_word(self.word())
            .with_address(self.address())
            .with_counts(instructions.counts);
        if instructions.floats {
            routines
                .with_floats()
                .with_fused(instructions.fused)
                .with_truncation(instructions.truncates && self.word() == 64)
                .with_integral(instructions.integral && self.word() == 64)
        } else {
            routines
        }
    }

    fn call_abi(&self) -> CallAbi {
        CallAbi::Direct
    }

    /// The most values that a call, an `if` or a loop can pass. If a program
    /// passes more, [`prepare`](prepare()) stores the rest in memory.
    fn budget(&self) -> Budget {
        Budget::UNLIMITED
    }

    /// A target that owns its memory provides `heap_start` and `heap_bytes`
    /// rather than `grow`.
    fn heap(&self) -> Heap {
        Heap::Requested {
            first_bytes: 64 * 1024,
        }
    }

    fn code_space(&self) -> CodeSpace {
        CodeSpace::Ample
    }

    fn word_access(&self) -> WordAccess {
        WordAccess::Anywhere
    }

    /// Generates the image of `program`. Call [`Accepted::emit`] instead, which
    /// uses the target that accepted the program.
    ///
    /// Requesting symbols also turns on frame pointers if the target supports
    /// them, so that a profiler can walk the stack.
    ///
    /// # Errors
    /// Returns an error if the program is too large for the target.
    fn emit(&self, program: Accepted<'_>, symbols: SymbolTable) -> Result<Vec<u8>, String>;

    fn image_file(&self) -> ImageFile {
        ImageFile::Data("")
    }
}

/// What performs the routine `name` in a target's table of them.
#[must_use]
pub fn find_routine<T: Copy>(table: &[(&'static str, T)], name: &str) -> Option<T> {
    table
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|&(_, performs)| performs)
}

/// Symbols enable profiling and let supporting targets chain frame pointers
/// and describe each function's site to a debugger.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SymbolTable {
    #[default]
    Omitted,
    Written,
}

impl fmt::Display for dyn Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::ImageFile;

    #[test]
    fn a_program_that_may_run_is_replaced_and_a_link_is_written_through() {
        use std::io::Read;

        let write =
            |image: &[u8], path: &std::path::Path| ImageFile::Executable("").write(image, path);
        let directory = std::env::temp_dir().join(format!("faun-image-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let program = write(b"old", &directory.join("program")).unwrap();
        let mut running = std::fs::File::open(&program).unwrap();
        write(b"new", &program).unwrap();
        let mut before = String::new();
        running.read_to_string(&mut before).unwrap();
        assert_eq!(before, "old");
        assert_eq!(std::fs::read(&program).unwrap(), b"new");

        let link = directory.join("link");
        std::os::unix::fs::symlink(&program, &link).unwrap();
        write(b"through", &link).unwrap();
        assert_eq!(std::fs::read(&program).unwrap(), b"through");

        // Nothing unfinished is left, even when the program can't be put in place.
        write(b"new", &directory.join("missing").join("program")).unwrap_err();
        assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 2);
        std::fs::remove_dir_all(&directory).unwrap();
    }
}
