//! What a program reads and writes: files, pipes and the console, by their
//! handles, and the standard streams by 0, 1 and 2.

use crate::{Builder, VReg};
use faun_machine::ir::Width;

use super::call;
use crate::windows::import::Import;

/// `GetStdHandle` counts down from here: input, output, error.
const STD_INPUT_HANDLE: u64 = (-10i64).cast_unsigned();
/// The most a write or a read may ask for, `i32::MAX`, as both take 32
/// bits.
const MOST_BYTES: u64 = 0x7FFF_FFFF;
const ERROR_HANDLE_EOF: u64 = 38;
const ERROR_BROKEN_PIPE: u64 = 109;

/// The handle that `stream` is or stands for. A handle is never below four,
/// so 0, 1 and 2 can be the standard streams.
fn handle(builder: &mut Builder, stream: VReg) -> VReg {
    match builder.constant(stream) {
        Some(standard @ 0..3) => {
            let which = builder.word(STD_INPUT_HANDLE.wrapping_sub(standard));
            return call(builder, Import::GetStdHandle, &[which]);
        }
        Some(_) => return stream,
        None => {}
    }
    let streams = builder.word(3);
    let standard = builder.below(stream, streams);
    let (standard, opened) = builder.branch(standard);
    builder.enter(standard);
    let first = builder.word(STD_INPUT_HANDLE);
    let which = builder.subtract(first, stream);
    let found = call(builder, Import::GetStdHandle, &[which]);
    let standard = builder.block();
    builder.join(&[(standard, found), (opened, stream)])
}

/// What a function that answers whether it did what it was asked returns:
/// what `done` builds where it did, and what `failed` makes of the last
/// error where not.
fn answered(
    builder: &mut Builder,
    succeeded: VReg,
    done: impl FnOnce(&mut Builder) -> VReg,
    failed: impl FnOnce(&mut Builder, VReg) -> VReg,
) -> VReg {
    let succeeded = builder.low_half(succeeded);
    let (did, not) = builder.branch(succeeded);
    builder.enter(did);
    let answer = done(builder);
    let did = builder.block();
    builder.enter(not);
    let error = call(builder, Import::GetLastError, &[]);
    let error = builder.low_half(error);
    let answer_otherwise = failed(builder, error);
    let not = builder.block();
    builder.join(&[(did, answer), (not, answer_otherwise)])
}

/// The error, negated, as Linux returns one.
fn negated(builder: &mut Builder, error: VReg) -> VReg {
    builder.negate(error)
}

/// The count a function wrote at `count`, 32 bits of it.
fn counted(builder: &mut Builder) -> VReg {
    let count = builder.local(8);
    builder.load(Width::Bits32, count, 0)
}

/// Moves at most `MOST_BYTES` of the bytes asked for, and returns how many
/// moved, or the error, negated.
fn moved(builder: &mut Builder, import: Import, args: &[VReg]) -> VReg {
    let handle = handle(builder, args[0]);
    let bytes = builder.at_most(args[2], MOST_BYTES);
    let count = builder.local(8);
    let overlapped = builder.word(0);
    call(
        builder,
        import,
        &[handle, args[1], bytes, count, overlapped],
    )
}

pub(super) fn write(builder: &mut Builder, args: &[VReg]) -> VReg {
    let wrote = moved(builder, Import::WriteFile, args);
    answered(builder, wrote, counted, negated)
}

/// A pipe whose writers are gone has ended, as a file can, and reads none.
pub(super) fn read(builder: &mut Builder, args: &[VReg]) -> VReg {
    let read = moved(builder, Import::ReadFile, args);
    answered(builder, read, counted, |builder, error| {
        let broken = builder.word(ERROR_BROKEN_PIPE);
        let broken = builder.equal(error, broken);
        let end = builder.word(ERROR_HANDLE_EOF);
        let end = builder.equal(error, end);
        let ended = builder.or(broken, end);
        let negated = builder.negate(error);
        let none = builder.word(0);
        builder.select(ended, none, negated)
    })
}

pub(super) fn close(builder: &mut Builder, args: &[VReg]) -> VReg {
    let closed = call(builder, Import::CloseHandle, &[args[0]]);
    answered(builder, closed, |builder| builder.word(0), negated)
}

/// The size of the file it is passed, or the error, negated.
pub(super) fn size(builder: &mut Builder, args: &[VReg]) -> VReg {
    let handle = handle(builder, args[0]);
    let size = builder.local(8);
    let found = call(builder, Import::GetFileSizeEx, &[handle, size]);
    answered(
        builder,
        found,
        |builder| {
            let size = builder.local(8);
            builder.load(Width::Word, size, 0)
        },
        negated,
    )
}

/// Reads up to as many bytes of UTF-16 typed into the console as it is
/// asked, which Windows counts in units. This is an error for anything but
/// a console.
pub(super) fn read_console(builder: &mut Builder, args: &[VReg]) -> VReg {
    let handle = handle(builder, args[0]);
    let units = builder.shift_down(args[2], 1);
    let count = builder.local(8);
    let control = builder.word(0);
    let read = call(
        builder,
        Import::ReadConsoleW,
        &[handle, args[1], units, count, control],
    );
    answered(
        builder,
        read,
        |builder| {
            let units = counted(builder);
            builder.shift_up(units, 1)
        },
        negated,
    )
}
