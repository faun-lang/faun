//! What Linux reads from outside the program: its clocks and its entropy.

use faun_machine::ir::Width;
use faun_x86_64::{Builder, VReg};

use super::CLOCK;

const SYS_GETRANDOM: u16 = 318;
const SYS_CLOCK_GETTIME: u16 = 228;
const SYS_CLOCK_NANOSLEEP: u16 = 230;
const TIMER_ABSTIME: u64 = 1;
const NANOS_PER_SECOND: u64 = 1_000_000_000;

/// No flags selects the urandom source, which blocks only until the
/// kernel's generator is first ready.
pub(super) fn random(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(0);
    builder.system_call(SYS_GETRANDOM, &[args[0], args[1], flags])
}

/// The clock its operand names, in nanoseconds. The `timespec` starts as
/// zeros, so a clock the kernel cannot read gives zero. Where the start found
/// the vDSO's `clock_gettime`, it is called rather than the kernel.
pub(super) fn clock(builder: &mut Builder, args: &[VReg]) -> VReg {
    let time = builder.local(16);
    for offset in [0, 8] {
        let zero = builder.word(0);
        builder.store(Width::Word, time, offset, zero);
    }
    let kept = builder.kept(CLOCK);
    let vdso = builder.load(Width::Word, kept, 0);
    let (found, missing) = builder.branch(vdso);
    builder.enter(found);
    builder.call(vdso, &[args[0], time]);
    let found = builder.block();
    builder.enter(missing);
    builder.system_call(SYS_CLOCK_GETTIME, &[args[0], time]);
    let missing = builder.block();
    builder.rejoin(&[found, missing]);
    let time = builder.local(16);
    let seconds = builder.load(Width::Word, time, 0);
    let nanos = builder.load(Width::Word, time, 8);
    let seconds = builder.multiply_by(seconds, NANOS_PER_SECOND);
    builder.add(seconds, nanos)
}

/// With `TIMER_ABSTIME` the clock sleeps until it reads the deadline, so a
/// deadline already past wakes at once, and a sleep a signal interrupts is
/// requested again unchanged.
pub(super) fn sleep(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (clock, deadline) = (args[0], args[1]);
    let billion = builder.word(NANOS_PER_SECOND);
    let seconds = builder.divide(deadline, billion);
    let whole = builder.multiply_by(seconds, NANOS_PER_SECOND);
    let nanos = builder.subtract(deadline, whole);
    let time = builder.local(16);
    builder.store(Width::Word, time, 0, seconds);
    builder.store(Width::Word, time, 8, nanos);
    let absolute = builder.word(TIMER_ABSTIME);
    let unused = builder.word(0);
    builder.system_call(SYS_CLOCK_NANOSLEEP, &[clock, absolute, time, unused])
}
