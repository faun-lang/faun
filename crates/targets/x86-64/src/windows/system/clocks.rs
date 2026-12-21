//! The clocks, and waiting on one.

use crate::{Builder, VReg};
use faun_machine::ir::Width;

use super::call;
use crate::windows::import::Import;

/// Between 1601, where Windows counts from, and 1970, in its units.
const UNIX_EPOCH: u64 = 116_444_736_000_000_000;
const NANOS_PER_UNIT: u64 = 100;
const NANOS_PER_SECOND: u64 = 1_000_000_000;
const NANOS_PER_MILLI: u64 = 1_000_000;

/// The clock its operand names, by Linux's numbers, in nanoseconds: zero is
/// the time of day, counted from the Unix epoch, and any other the
/// monotonic clock.
pub(super) fn clock(builder: &mut Builder, args: &[VReg]) -> VReg {
    read(builder, args[0])
}

fn read(builder: &mut Builder, clock: VReg) -> VReg {
    // The standard names its clock by a constant, so one is all most calls
    // read.
    match builder.constant(clock) {
        Some(0) => return wall_clock(builder),
        Some(_) => return monotonic_clock(builder),
        None => {}
    }
    let (monotonic, wall) = builder.branch(clock);
    builder.enter(monotonic);
    let ticks = monotonic_clock(builder);
    let monotonic = builder.block();
    builder.enter(wall);
    let since_epoch = wall_clock(builder);
    let wall = builder.block();
    builder.join(&[(monotonic, ticks), (wall, since_epoch)])
}

fn wall_clock(builder: &mut Builder) -> VReg {
    let time = builder.local(8);
    call(builder, Import::GetSystemTimePreciseAsFileTime, &[time]);
    let time = builder.local(8);
    let units = builder.load(Width::Word, time, 0);
    let epoch = builder.word(UNIX_EPOCH);
    let units = builder.subtract(units, epoch);
    builder.multiply_by(units, NANOS_PER_UNIT)
}

/// The performance counter over its frequency. Whole seconds and the rest
/// are computed apart, so that nothing overflows.
fn monotonic_clock(builder: &mut Builder) -> VReg {
    let frequency = builder.local_at(16, 0);
    call(builder, Import::QueryPerformanceFrequency, &[frequency]);
    let count = builder.local_at(16, 8);
    call(builder, Import::QueryPerformanceCounter, &[count]);
    let read = builder.local(16);
    let frequency = builder.load(Width::Word, read, 0);
    let count = builder.load(Width::Word, read, 8);
    let seconds = builder.divide(count, frequency);
    let whole = builder.multiply(seconds, frequency);
    let rest = builder.subtract(count, whole);
    let rest = builder.multiply_by(rest, NANOS_PER_SECOND);
    let rest = builder.divide(rest, frequency);
    let seconds = builder.multiply_by(seconds, NANOS_PER_SECOND);
    builder.add(seconds, rest)
}

/// Windows sleeps for whole milliseconds and may wake early, so this asks
/// again until the clock reads the deadline, and then answers zero.
pub(super) fn sleep(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (clock, deadline) = (args[0], args[1]);
    let (again, _) = builder.repeat(&[]);
    let now = read(builder, clock);
    let early = builder.below(now, deadline);
    let (early, done) = builder.branch(early);
    builder.enter(early);
    let left = builder.subtract(deadline, now);
    let milli = builder.word(NANOS_PER_MILLI);
    let millis = builder.divide(left, milli);
    // Rounding up by one never wakes it before the deadline.
    let one = builder.word(1);
    let millis = builder.add(millis, one);
    let millis = builder.at_most(millis, i32::MAX.cast_unsigned().into());
    call(builder, Import::Sleep, &[millis]);
    builder.jump(again, &[]);
    builder.enter(done);
    builder.word(0)
}
