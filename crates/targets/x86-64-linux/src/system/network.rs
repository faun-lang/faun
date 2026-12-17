//! What a server asks of Linux beyond its numbered calls.

use faun_x86_64::{Builder, VReg};

const SYS_RT_SIGPROCMASK: u16 = 14;
const SYS_EPOLL_WAIT: u16 = 232;
/// The system module's buffer holds `EPOLL_EVENTS` events.
const EPOLL_EVENTS: u64 = 64;
const EPOLL_EVENT_BYTES: u64 = 12;

/// Sets which signals are held back, from the set it is passed. The kernel
/// takes where to write the old set before the new set's size, and zero says
/// not to write it.
pub(super) fn signal_mask(builder: &mut Builder, args: &[VReg]) -> VReg {
    let no_old = builder.word(0);
    builder.system_call(SYS_RT_SIGPROCMASK, &[args[0], args[1], no_old, args[2]])
}

/// Waits on the poller at most the milliseconds it is passed. The buffer
/// always holds `EPOLL_EVENTS` packed events of twelve bytes. The result is
/// the bytes filled, so a read of them is as long as they are. A `-errno`
/// result stays.
pub(super) fn events(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (poller, timeout, buffer) = (args[0], args[1], args[2]);
    let most = builder.word(EPOLL_EVENTS);
    let count = builder.system_call(SYS_EPOLL_WAIT, &[poller, buffer, most, timeout]);
    let filled = builder.multiply_by(count, EPOLL_EVENT_BYTES);
    let failed = builder.shift_down(count, 63);
    builder.select(failed, count, filled)
}
