use faun_thumb::Site;

/// Returns once an interrupt is pending. No handler runs: the start masks
/// interrupts, and the program reads what happened from the device that
/// asked.
pub(super) fn wait_interrupt(site: &mut Site) {
    site.wait_for_interrupt();
}

/// Ends the program with its status, where the image's stop code takes it.
pub(super) fn exit(site: &mut Site) {
    site.exit();
}
