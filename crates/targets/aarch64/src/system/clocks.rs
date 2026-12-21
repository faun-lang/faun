//! Clocks, waiting and random bytes.

use super::Builder;
use crate::select::{Counter, Opcode};
use faun_machine::ir::Width;
use faun_regalloc::registers::VReg;

const SYS_SELECT: u64 = 93;
const SYS_GETTIMEOFDAY: u64 = 116;
const SYS_GETENTROPY: u64 = 500;
const NANOS_PER_SECOND: u64 = 1_000_000_000;
/// `getentropy` fills at most this many bytes in one call.
const ENTROPY_MAX_BYTES: u64 = 256;

/// Fills at most 256 bytes and returns how many, or `-errno`, as
/// `getentropy` fills all it is asked for and returns zero.
pub(super) fn random(builder: &mut Builder, args: &[VReg]) -> VReg {
    // What is asked for less what it is past the most, which `subs` and
    // `csel` find.
    let most = builder.word(ENTROPY_MAX_BYTES);
    let past = builder.binary(Opcode::Monus, args[1], most);
    let bytes = builder.subtract(args[1], past);
    let answer = builder.checked_call(SYS_GETENTROPY, &[args[0], bytes]);
    builder.select(answer, answer, bytes)
}

/// The clock its operand names, in nanoseconds: 0 is the wall clock,
/// counted from the Unix epoch, and any other value the monotonic one.
pub(super) fn clock(builder: &mut Builder, args: &[VReg]) -> VReg {
    // The host names its clock by a constant, so one is all most calls read.
    match builder.constant(args[0]) {
        Some(0) => return wall_clock(builder),
        Some(_) => return monotonic_clock(builder),
        None => {}
    }
    let (monotonic, wall) = builder.branch(args[0]);
    builder.enter(monotonic);
    let ticks = monotonic_clock(builder);
    let monotonic = builder.block();
    builder.enter(wall);
    let since_epoch = wall_clock(builder);
    let wall = builder.block();
    builder.join(&[(monotonic, ticks), (wall, since_epoch)])
}

/// The counter, which a program may read on macOS, over its frequency, in
/// nanoseconds. Whole seconds and the rest are computed apart so that
/// nothing overflows.
fn monotonic_clock(builder: &mut Builder) -> VReg {
    let ticks = builder.counter(Counter::Ticks);
    let frequency = builder.counter(Counter::Frequency);
    let seconds = builder.divide(ticks, frequency);
    let whole = builder.multiply(seconds, frequency);
    let rest = builder.subtract(ticks, whole);
    // Both products read one register holding a second's nanoseconds.
    let billion = builder.word(NANOS_PER_SECOND);
    let rest = builder.multiply(rest, billion);
    let rest = builder.divide(rest, frequency);
    let seconds = builder.multiply(seconds, billion);
    builder.add(seconds, rest)
}

/// `gettimeofday`, in nanoseconds: it gives microseconds, which is all the
/// precision Darwin's realtime clock has.
fn wall_clock(builder: &mut Builder) -> VReg {
    let time = builder.local(16);
    let no_zone = builder.word(0);
    let unused = builder.word(0);
    builder.call(SYS_GETTIMEOFDAY, &[time, no_zone, unused]);
    let time = builder.local(16);
    let seconds = builder.load(Width::Word, time, 0);
    let micros = builder.load(Width::Bits32, time, 8);
    let seconds = builder.multiply_by(seconds, NANOS_PER_SECOND);
    let micros = builder.multiply_by(micros, 1000);
    builder.add(seconds, micros)
}

/// Waits the seconds and microseconds it is passed at most, as `select` on
/// no descriptors does, and returns zero or `-errno`.
pub(super) fn wait(builder: &mut Builder, args: &[VReg]) -> VReg {
    let time = builder.local(16);
    builder.store(time, 0, args[0]);
    builder.store(time, 8, args[1]);
    let none = [
        builder.word(0),
        builder.word(0),
        builder.word(0),
        builder.word(0),
    ];
    let time = builder.local(16);
    builder.checked_call(SYS_SELECT, &[none[0], none[1], none[2], none[3], time])
}
