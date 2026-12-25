//! Runs a package's expectations and reports the results.

use faun_diagnostics::{Diagnostic, commands};
use faun_frontend::platform::Platform;
use faun_frontend::{Failure, TestResults, Tests};
use faun_machine::targets::{SymbolTable, Target};

use crate::compile_barb;

/// The output of a program that has ended.
#[derive(Debug)]
pub struct Ran {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// How the program ended, as in `exit status: 1`. `None` if it succeeded.
    pub failed_with: Option<String>,
}

/// The results of a test run, in the order to show them.
#[derive(Debug)]
pub struct Report {
    /// The output of `dbg` calls. They write to standard error, because
    /// standard output contains the result of each expectation.
    pub stderr: Vec<u8>,
    pub failures: Vec<Failure>,
    /// The reason why the failures have no values, if they have none.
    pub unexplained: Option<Diagnostic>,
    /// A message with the number of expectations that passed. It's an error if
    /// any failed or if the program stopped early.
    pub summary: Result<String, Diagnostic>,
}

/// Runs the expectations, then runs the false ones again for the values of
/// their parts. `run` receives the image of each program.
///
/// # Errors
/// Reports what the target cannot represent, an error from `run`, and records
/// that cannot be read. An error while running the false ones again is returned
/// in [`Report::unexplained`].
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
    // Each expectation prints its record when it ends. If the program stopped
    // early, it was running the expectation after the last record.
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
    // An `inspect` can stop the program. This reads the values that were
    // printed before that.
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
