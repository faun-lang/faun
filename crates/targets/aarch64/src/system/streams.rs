//! Opening files and asking their size.

use super::Builder;
use faun_regalloc::registers::VReg;

const SYS_OPENAT: u64 = 463;
const SYS_FSTAT64: u64 = 339;
/// Darwin's `struct stat64`, and where in it the size is.
const STAT64_BYTES: u32 = 144;
const STAT64_SIZE: i32 = 96;
/// Darwin uses this descriptor for the current working directory.
const AT_FDCWD: u64 = (-2i64).cast_unsigned();

/// Opens the path with the flags and the mode, from the working directory.
/// The path is passed as its address and length, and `openat` reads it to
/// its zero byte, so the length is not passed on.
pub(super) fn open(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (path, flags, mode) = (args[0], args[2], args[3]);
    let directory = builder.word(AT_FDCWD);
    builder.checked_call(SYS_OPENAT, &[directory, path, flags, mode])
}

/// `fstat64` fills a `struct stat64` in the frame, and the routine returns
/// the size it holds, or `-errno`.
pub(super) fn size(builder: &mut Builder, args: &[VReg]) -> VReg {
    let stat = builder.local(STAT64_BYTES);
    let answer = builder.checked_call(SYS_FSTAT64, &[args[0], stat]);
    let stat = builder.local(STAT64_BYTES);
    let size = builder.load(faun_machine::ir::Width::Word, stat, STAT64_SIZE);
    builder.select(answer, answer, size)
}
