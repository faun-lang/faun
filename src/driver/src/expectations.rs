//! Run a package's expectations and say what became of them.

use faun_diagnostics::{Diagnostic, commands};
use faun_frontend::platform::Platform;
use faun_frontend::{Failure, TestResults, Tests};
use faun_machine::targets::{SymbolTable, Target};

use crate::compile_barb;

/// What a program left when it ended.
#[derive(Debug)]
pub struct Ran {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// How it ended, as in `exit status: 1`, unless it succeeded.
    pub failed_with: Option<String>,
}

/// To be shown in this order.
#[derive(Debug)]
pub struct Report {
    /// Standard output carries the records, so what the `dbg`s wrote is on
    /// standard error.
    pub stderr: Vec<u8>,
    pub failures: Vec<Failure>,
    /// Why the failures have no values.
    pub unexplained: Option<Diagnostic>,
    /// How many expectations pass, or fail.
    pub summary: Result<String, Diagnostic>,
}

/// Runs the expectations, then the false ones again for the values of their
/// parts. `run` is given each program's image.
///
/// # Errors
/// Reports what the target cannot represent, what `run` does, and records
/// that cannot be read.
pub fn test(
    mut tests: Tests,
    platform: &Platform,
    target: &dyn Target,
    mut run: impl FnMut(&[u8]) -> Result<Ran, Diagnostic>,
) -> Result<Report, Diagnostic> {
    if tests.expectations.is_empty() {
        return Ok(Report {
            stderr: Vec::new(),
            failures: Vec::new(),
            unexplained: None,
            summary: Ok(commands::no_expectations().to_owned()),
        });
    }
    let barb = std::mem::take(&mut tests.barb);
    let image = compile_barb(barb, target, SymbolTable::Omitted)?;
    let ran = run(&image)?;
    let TestResults { completed, failed } = tests.parse_output(&ran.stdout)?;
    let expectations = tests.expectations.clone();
    let (failures, unexplained) = if failed.is_empty() {
        (Vec::new(), None)
    } else {
        match explain(tests, failed.clone(), platform, target, run) {
            Ok(failures) => (failures, None),
            Err(error) => {
                let failures = failed
                    .iter()
                    .map(|&index| Failure::of(expectations[index].clone()))
                    .collect();
                (failures, Some(commands::unexplained_failures(error)))
            }
        }
    };
    // Each record is printed as its expectation ends, so the one after the
    // last record is the one that stopped.
    let running = expectations
        .get(completed)
        .map(|running| running.location.clone());
    let summary = ran.failed_with.map_or_else(
        || summary(failed.len(), expectations.len()),
        |status| Err(commands::stopped_expectations(running, &status)),
    );
    Ok(Report {
        stderr: ran.stderr,
        failures,
        unexplained,
        summary,
    })
}

fn explain(
    tests: Tests,
    failed: Vec<usize>,
    platform: &Platform,
    target: &dyn Target,
    mut run: impl FnMut(&[u8]) -> Result<Ran, Diagnostic>,
) -> Result<Vec<Failure>, Diagnostic> {
    let mut explained = tests.explain(failed, platform)?;
    let barb = std::mem::take(&mut explained.barb);
    let image = compile_barb(barb, target, SymbolTable::Omitted)?;
    // An `inspect` may stop the program, so read what there is.
    let ran = run(&image)?;
    Ok(explained.read(&ran.stdout))
}

fn summary(failures: usize, count: usize) -> Result<String, Diagnostic> {
    if failures == 0 {
        Ok(commands::passed_expectations(count))
    } else {
        Err(commands::failed_expectations(failures, count))
    }
}
