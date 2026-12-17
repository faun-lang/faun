//! Pollers and signals.

use super::Builder;
use faun_regalloc::registers::VReg;

const SYS_KEVENT: u64 = 363;
/// A `struct kevent` is 32 bytes.
const KEVENT_SHIFT: u64 = 5;

/// Applies the changes in the bytes it is passed to the poller, and returns
/// zero or `-errno`.
///
/// Linux's call reads an operation and a descriptor, which the changes
/// carry here: kevent(kq, changes, changes / 32, NULL, 0, NULL).
pub(super) fn watch(builder: &mut Builder, args: &[VReg]) -> VReg {
    let changes = builder.shift_down(args[4], KEVENT_SHIFT);
    let none = [builder.word(0), builder.word(0), builder.word(0)];
    builder.checked_call(
        SYS_KEVENT,
        &[args[0], args[3], changes, none[0], none[1], none[2]],
    )
}

/// Waits on the poller at most the milliseconds it is passed, and returns
/// the bytes the events it writes to the buffer fill, or `-errno`.
pub(super) fn events(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (poller, timeout, buffer, bytes) = (args[0], args[1], args[2], args[3]);
    let thousand = builder.word(1000);
    let seconds = builder.divide(timeout, thousand);
    let whole = builder.multiply(seconds, thousand);
    let rest = builder.subtract(timeout, whole);
    let nanos = builder.multiply_by(rest, 1_000_000);
    let time = builder.local(16);
    builder.store(time, 0, seconds);
    builder.store(time, 8, nanos);
    // kevent(kq, NULL, 0, buffer, bytes / 32, &timeout)
    let room = builder.shift_down(bytes, KEVENT_SHIFT);
    let none = [builder.word(0), builder.word(0)];
    let time = builder.local(16);
    let answer = builder.checked_call(SYS_KEVENT, &[poller, none[0], none[1], buffer, room, time]);
    // The sign bit says it failed.
    let failed = builder.shift_down(answer, 63);
    let filled = builder.shift_up(answer, KEVENT_SHIFT);
    builder.select(failed, answer, filled)
}

/// Sets what a signal does, from the bytes it is passed.
///
/// The kernel takes where to write the old action in place of the length
/// of the new one, and zero says not to write it.
pub(super) fn signal_action(builder: &mut Builder, args: &[VReg]) -> VReg {
    let no_old = builder.word(0);
    builder.checked_call(super::SYS_SIGACTION, &[args[0], args[1], no_old])
}
