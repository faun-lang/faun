//! Opening a file beneath the working directory, which `NtCreateFile` can
//! be told by a handle.

use crate::{Builder, VReg};
use faun_machine::ir::Width;

use super::{PATH, PATH_BYTES, call};
use crate::windows::import::Import;

const FILE_TRAVERSE_AND_LIST: u64 = 0x21;
const SHARE_ALL: u64 = 7;
const OPEN_EXISTING: u64 = 3;
/// Opening a directory needs it.
const FILE_FLAG_BACKUP_SEMANTICS: u64 = 0x0200_0000;
const FILE_ATTRIBUTE_NORMAL: u64 = 0x80;
/// `FILE_SYNCHRONOUS_IO_NONALERT` and `FILE_NON_DIRECTORY_FILE`.
const OPEN_OPTIONS: u64 = 0x60;
const OBJECT_ATTRIBUTES_BYTES: u64 = 48;
/// `OBJ_CASE_INSENSITIVE`, and `OBJ_DONT_REPARSE`, which refuses a path
/// through a link, as the link may lead out of the directory.
const OPEN_ATTRIBUTES: u64 = 0x40 | 0x1000;
/// The low half of `STATUS_ACCESS_DENIED`, negated.
const DENIED: u64 = (-0x22i64).cast_unsigned();
/// The low half of `STATUS_OBJECT_NAME_INVALID`, negated: a path longer than
/// Windows counts.
const INVALID: u64 = (-0x33i64).cast_unsigned();

/// The routine's frame: the name `.`, the handle opened, the status block,
/// the path's `UNICODE_STRING` and its `OBJECT_ATTRIBUTES`.
const DOT: u32 = 0;
const HANDLE: u32 = 8;
const STATUS_BLOCK: u32 = 16;
const UNICODE_STRING: u32 = 32;
const OBJECT_ATTRIBUTES: u32 = 48;
const FRAME_BYTES: u32 = 96;

/// Opens the UTF-16 path beneath the working directory, with the flags as
/// how to create it and the mode as the access asked for. Its error is the
/// low half of an `NTSTATUS`, negated.
pub(super) fn open(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (path, length, flags, mode) = (args[0], args[1], args[2], args[3]);
    let most = builder.word(PATH_BYTES);
    let long = builder.below(most, length);
    let (long, fits) = builder.branch(long);
    builder.enter(long);
    let invalid = builder.word(INVALID);
    let long = builder.block();
    builder.enter(fits);
    // Windows reads UTF-16 only from an even address, and a list of bytes
    // may start at any.
    let copy = builder.kept(PATH);
    builder.copy(path, copy, length);
    let directory = open_directory(builder);
    let missing = builder.word(u64::MAX);
    let missing = builder.equal(directory, missing);
    let (missing, found) = builder.branch(missing);
    builder.enter(missing);
    let denied = builder.word(DENIED);
    let missing = builder.block();
    builder.enter(found);
    describe_path(builder, directory, length);
    let status = open_beneath(builder, flags, mode);
    call(builder, Import::CloseHandle, &[directory]);
    let handle = builder.local_at(FRAME_BYTES, HANDLE);
    let handle = builder.load(Width::Word, handle, 0);
    let status = builder.low_half(status);
    let failed = builder.shift_down(status, 31);
    let error = builder.and_by(status, 0xFFFF);
    let error = builder.negate(error);
    let opened = builder.select(failed, error, handle);
    let found = builder.block();
    builder.join(&[(long, invalid), (missing, denied), (found, opened)])
}

/// A handle of the working directory, or all ones where it cannot be had.
fn open_directory(builder: &mut Builder) -> VReg {
    let dot = builder.local_at(FRAME_BYTES, DOT);
    let name = builder.word(u64::from(b'.'));
    builder.store(Width::Word, dot, 0, name);
    let args = [
        dot,
        builder.word(FILE_TRAVERSE_AND_LIST),
        builder.word(SHARE_ALL),
        builder.word(0),
        builder.word(OPEN_EXISTING),
        builder.word(FILE_FLAG_BACKUP_SEMANTICS),
        builder.word(0),
    ];
    call(builder, Import::CreateFileW, &args)
}

/// Describes the copied path, beneath `directory`, in the frame.
fn describe_path(builder: &mut Builder, directory: VReg, length: VReg) {
    // Its length, and the most it may take, which is the same.
    let most = builder.shift_up(length, 16);
    let lengths = builder.or(length, most);
    let path = builder.local_at(FRAME_BYTES, UNICODE_STRING);
    builder.store(Width::Word, path, 0, lengths);
    let copy = builder.kept(PATH);
    builder.store(Width::Word, path, 8, copy);
    let attributes = builder.local_at(FRAME_BYTES, OBJECT_ATTRIBUTES);
    let bytes = builder.word(OBJECT_ATTRIBUTES_BYTES);
    builder.store(Width::Word, attributes, 0, bytes);
    builder.store(Width::Word, attributes, 8, directory);
    builder.store(Width::Word, attributes, 16, path);
    let how = builder.word(OPEN_ATTRIBUTES);
    builder.store(Width::Word, attributes, 24, how);
    for offset in [32, 40] {
        let none = builder.word(0);
        builder.store(Width::Word, attributes, offset, none);
    }
}

/// Opens the described path, and returns an `NTSTATUS`.
fn open_beneath(builder: &mut Builder, flags: VReg, mode: VReg) -> VReg {
    let handle = builder.local_at(FRAME_BYTES, HANDLE);
    let none = builder.word(0);
    builder.store(Width::Word, handle, 0, none);
    let attributes = builder.local_at(FRAME_BYTES, OBJECT_ATTRIBUTES);
    let status = builder.local_at(FRAME_BYTES, STATUS_BLOCK);
    let args = [
        handle,
        mode,
        attributes,
        status,
        builder.word(0),
        builder.word(FILE_ATTRIBUTE_NORMAL),
        builder.word(SHARE_ALL),
        flags,
        builder.word(OPEN_OPTIONS),
        builder.word(0),
        builder.word(0),
    ];
    call(builder, Import::NtCreateFile, &args)
}
