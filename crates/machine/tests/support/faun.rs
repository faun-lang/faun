//! Compiling Faun source from tests. The primary frontend reads
//! applications from files, so each program is written to a fresh scratch
//! directory, compiled for the target, and the directory removed.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use faun_machine::ir::Program;
use faun_machine::targets::Target;

/// Lower a Faun application to the machine IR `target` compiles: to Barb,
/// optimized, then to machine IR.
pub(crate) fn lower(text: &str, target: &dyn Target) -> Result<Program, String> {
    let (dir, path) = source_file(text);
    let barb = ::faun_frontend::lower_to_barb(&path, &faun_driver::platform(target));
    fs::remove_dir_all(dir).expect("the scratch source to go");
    faun_driver::lower_to_machine_ir(&faun_driver::optimize(barb?, target), target)
        .map_err(String::from)
}

/// [`lower`], with every count of a word's bits answered by its body, as
/// on a target with no instruction for any.
#[allow(
    dead_code,
    reason = "not every test binary including this walks counts"
)]
pub(crate) fn walking_counts(text: &str, target: &dyn Target) -> Result<Program, String> {
    let (dir, path) = source_file(text);
    let barb = ::faun_frontend::lower_to_barb(&path, &faun_driver::platform(target));
    fs::remove_dir_all(dir).expect("the scratch source to go");
    let routines = target.routines().with_counts(barb::Counts::NONE);
    faun_machine::lower_to_machine_ir(&faun_machine::optimize(barb?, &routines), &routines)
}

/// Lower a Faun package's expectations as `faun test` builds them: an
/// application printing the number of each that does not hold.
#[allow(
    dead_code,
    reason = "not every test binary including this runs expectations"
)]
pub(crate) fn expectations(text: &str, target: &dyn Target) -> Result<Program, String> {
    let (dir, path) = source_file(text);
    let program = expectations_at(&path, target);
    fs::remove_dir_all(dir).expect("the scratch source to go");
    program
}

/// The same, for the package whose entry is at `path`.
#[allow(
    dead_code,
    reason = "not every test binary including this runs expectations"
)]
pub(crate) fn expectations_at(
    path: &std::path::Path,
    target: &dyn Target,
) -> Result<Program, String> {
    let barb = ::faun_frontend::lower_tests_to_barb(path, &faun_driver::platform(target))?.barb;
    faun_driver::lower_to_machine_ir(&faun_driver::optimize(barb, target), target)
        .map_err(String::from)
}

/// The same, without optimizing Barb, for a test of shapes the optimizer
/// would have removed.
#[allow(
    dead_code,
    reason = "not every test binary including this reads unoptimized"
)]
pub(crate) fn unoptimized(text: &str, target: &dyn Target) -> Result<Program, String> {
    let (dir, path) = source_file(text);
    let barb = ::faun_frontend::lower_to_barb(&path, &faun_driver::platform(target));
    fs::remove_dir_all(dir).expect("the scratch source to go");
    let barb = barb?;
    let routines = target.routines();
    let facts = faun_machine::ir::barb_target(&barb, &routines);
    let built = barb::test_support::unoptimized(barb, &facts);
    faun_driver::lower_to_machine_ir(&built, target).map_err(String::from)
}

/// Write `text` as the entry module of a fresh scratch directory.
fn source_file(text: &str) -> (PathBuf, PathBuf) {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let at = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("faun-source-{}-{at}", std::process::id()));
    fs::create_dir_all(&dir).expect("a scratch directory");
    let path = dir.join("main.fn");
    fs::write(&path, text).expect("somewhere to write the source");
    (dir, path)
}
