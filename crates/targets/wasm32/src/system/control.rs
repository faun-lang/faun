use crate::lower::Site;

/// Ends the program with its status, by `proc_exit`, or by a return from
/// `_start` where that status is zero.
pub(super) fn exit(site: &mut Site) {
    site.exit();
}
