//! The shared conformance cases, run on a Mac: where the tests run, or
//! through the command `FAUN_AARCH64_RUNNER` names when it is set.
use crate::Aarch64Macos;

use faun_core as backend_core;
#[path = "../../../core/tests/support/faun.rs"]
mod faun;

#[path = "../../../core/tests/support/backend.rs"]
mod shared;

const TARGET: Aarch64Macos = Aarch64Macos;
const RUNNER: Option<&str> = option_env!("FAUN_AARCH64_RUNNER");

mod runtime_lifetimes;
mod runtime_naturals;
