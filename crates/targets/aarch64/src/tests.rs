//! The shared conformance cases, run on a Mac.

use crate::Aarch64Macos;

#[path = "../../../machine/tests/support/backend.rs"]
mod shared;

#[path = "../../../machine/tests/support/hosted.rs"]
mod hosted;

const TARGET: Aarch64Macos = Aarch64Macos;
const RUNNER: Option<&str> = option_env!("FAUN_AARCH64_RUNNER");
