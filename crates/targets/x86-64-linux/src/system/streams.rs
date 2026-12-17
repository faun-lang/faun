//! A descriptor's bytes move where they lie, and a file is opened beneath
//! the working directory.

use faun_machine::ir::Width;
use faun_x86_64::{Builder, VReg};

const SYS_FSTAT: u16 = 5;
/// `struct stat` on x86-64, and where in it the size is.
const STAT_BYTES: u32 = 144;
const STAT_SIZE: i32 = 48;
const SYS_OPENAT2: u16 = 437;
const AT_FDCWD: u64 = (-100i64).cast_unsigned();
/// The kernel rejects a path that escapes the directory by `..`, from the
/// root, or through a link.
const RESOLVE_BENEATH: u64 = 0x08;
const OPEN_HOW_BYTES: u32 = 24;

/// Opens the path with the flags and the mode. `openat2`'s `how`, in the
/// frame, holds the flags, the mode for a created file, and that the path
/// resolves beneath the working directory.
pub(super) fn open(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (path, flags, mode) = (args[0], args[2], args[3]);
    let how = builder.local(OPEN_HOW_BYTES);
    builder.store(Width::Word, how, 0, flags);
    builder.store(Width::Word, how, 8, mode);
    let beneath = builder.word(RESOLVE_BENEATH);
    builder.store(Width::Word, how, 16, beneath);
    let directory = builder.word(AT_FDCWD);
    let size = builder.word(OPEN_HOW_BYTES.into());
    builder.system_call(SYS_OPENAT2, &[directory, path, how, size])
}

/// `fstat` fills a `struct stat` in the frame, and the routine returns the
/// size it holds, or `-errno`.
pub(super) fn size(builder: &mut Builder, args: &[VReg]) -> VReg {
    let stat = builder.local(STAT_BYTES);
    let answer = builder.system_call(SYS_FSTAT, &[args[0], stat]);
    let size = builder.load(Width::Word, stat, STAT_SIZE);
    builder.select(answer, answer, size)
}
