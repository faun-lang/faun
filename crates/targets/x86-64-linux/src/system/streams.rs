//! A descriptor's bytes move where they lie, and a file or a directory is
//! opened beneath the working directory or beneath a directory.

use faun_machine::ir::Width;
use faun_x86_64::{Builder, VReg};

const SYS_FSTAT: u16 = 5;
const SYS_NEWFSTATAT: u16 = 262;
/// `struct stat` on x86-64, and where in it the size is.
const STAT_BYTES: u32 = 144;
const STAT_SIZE: i32 = 48;
const SYS_OPENAT2: u16 = 437;
const AT_FDCWD: u64 = (-100i64).cast_unsigned();
/// The kernel rejects a path that escapes the directory by `..`, from the
/// root, or through a link.
const RESOLVE_BENEATH: u64 = 0x08;
const OPEN_HOW_BYTES: u32 = 24;

/// Opens the path with the flags and the mode, beneath the working
/// directory.
pub(super) fn open(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (path, flags, mode) = (args[0], args[2], args[3]);
    let directory = builder.word(AT_FDCWD);
    open_beneath(builder, directory, path, flags, mode)
}

/// Opens the path with the flags beneath the directory it is passed, and
/// creates nothing, so the mode is zero.
pub(super) fn open_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (directory, path, flags) = (args[0], args[1], args[3]);
    let mode = builder.word(0);
    open_beneath(builder, directory, path, flags, mode)
}

/// `openat2`'s `how`, in the frame, holds the flags, the mode for a created
/// file, and that the path resolves beneath the directory.
fn open_beneath(
    builder: &mut Builder,
    directory: VReg,
    path: VReg,
    flags: VReg,
    mode: VReg,
) -> VReg {
    let how = builder.local(OPEN_HOW_BYTES);
    builder.store(Width::Word, how, 0, flags);
    builder.store(Width::Word, how, 8, mode);
    let beneath = builder.word(RESOLVE_BENEATH);
    builder.store(Width::Word, how, 16, beneath);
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

/// `newfstatat` fills the room with a `struct stat` of the path in the
/// directory, read with the flags, and the routine returns how many bytes
/// that is, the room's size, or `-errno`. The system module passes room for
/// exactly one.
pub(super) fn status(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (directory, path, flags, room, size) = (args[0], args[1], args[3], args[4], args[5]);
    let answer = builder.system_call(SYS_NEWFSTATAT, &[directory, path, room, flags]);
    builder.select(answer, answer, size)
}
