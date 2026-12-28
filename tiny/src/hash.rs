//! The hash shared by the build script and the compiler.

/// The hash of `owner.name` in the table of library definitions.
pub(crate) fn hash(owner: &str, name: &str) -> u32 {
    let key = owner.bytes().chain(*b".").chain(name.bytes());
    key.fold(0, |h: u32, byte| {
        (h.rotate_left(5) ^ u32::from(byte)).wrapping_mul(0x9e37_79b1)
    })
}
