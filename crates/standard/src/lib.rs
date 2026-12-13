//! The standard library checked once at build time for the CLI and fuzzer.
//! Frontend clients that read their own sources need no build-time snapshot.

/// Load the built-in library for subsequent compilations. Setting `FAUN_STD`
/// still selects sources on disk.
pub fn load() {
    static LIBRARY: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/standard.snapshot"));
    faun_frontend::use_standard_snapshot(LIBRARY);
}
