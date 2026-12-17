use crate::lower::Site;

/// Ends the program with its status, by a jump to where the machine takes
/// it: sim65's exit hook, or the cartridge's halt.
pub(super) fn exit(site: &mut Site) {
    site.exit();
}
