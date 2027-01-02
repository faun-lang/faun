//! Runs the expectations of a package, then the false ones again for the values of their
//! parts.
use super::{Result, Unwritten, image, print, report, report_error, warn};
use crate::{
    Diagnostic, Target,
    index::Trace,
    modules::{Package, Tests},
};
use faun_diagnostics::{Failure, colors, commands};
use faun_syntax::highlight::highlight;
use std::{io, path::Path, process::ExitCode};

/// If the false expectations don't compile together with what shows their values, this
/// many compile on their own.
const ALONE: usize = 50;

pub(super) fn run(
    mut package: Package<'_>,
    target: &dyn Target,
    source: &Path,
) -> Result<ExitCode> {
    package.trace = Trace::Values;
    package.tests = Some(Tests::All);
    warn(&package);
    if !package.has_expectations() {
        package.check(|| Unwritten)?;
        return print(format_args!("{}\n", commands::no_expectations()));
    }
    let mut emitter = package.compile(target)?;
    let (status, written) = image::stdout(target, source, emitter.finish())?;
    let failed = written.iter().enumerate().filter(|r| *r.1 == b'-');
    let failed: Vec<_> = failed.map(|r| r.0).collect();
    if !failed.is_empty() {
        show(&package, target, source, &failed)?;
    }
    if !status.success() {
        let running = package.expectation(written.len());
        return Err(commands::stopped_expectations(running, &status.to_string()));
    }
    if failed.is_empty() {
        let passed = commands::passed_expectations(written.len());
        return print(format_args!("{passed}\n"));
    }
    Err(commands::failed_expectations(failed.len(), written.len()))
}

#[cold]
fn show(package: &Package<'_>, target: &dyn Target, source: &Path, failed: &[usize]) -> Result<()> {
    let mut problem = None;
    let mut failures = explain(package, target, source, failed)?;
    if failures.1.is_some() && failed.len() > 1 {
        for (i, number) in failed.iter().enumerate().take(ALONE) {
            let (mut alone, error) = explain(package, target, source, &[*number])?;
            failures.0[i] = alone.remove(0);
            problem = error.or(problem);
        }
    } else {
        problem = failures.1;
    }
    let colored = colors(&io::stderr());
    for failure in failures.0 {
        if colored {
            report(format_args!("{}\n\n", failure.colored(highlight)));
        } else {
            report(format_args!("{failure}\n\n"));
        }
    }
    if let Some(error) = problem {
        // Its place is in the changed source.
        let error = Diagnostic::new(error.message);
        report_error(&commands::unexplained_failures(error));
        report("\n");
    }
    Ok(())
}

/// The failures with the values of their parts, or without values and why.
fn explain(
    package: &Package<'_>,
    target: &dyn Target,
    source: &Path,
    failed: &[usize],
) -> Result<(Vec<Failure>, Option<Diagnostic>)> {
    let explained = package.explain(failed)?;
    let mut failures = explained.failures;
    let written = explained
        .package
        .and_then(|mut package| image::stderr(target, source, package.compile(target)?.finish()));
    Ok(match written {
        Ok(written) => {
            let written = String::from_utf8_lossy(&written);
            explained.plan.read(&written, &mut failures);
            (failures, None)
        }
        Err(error) => (failures, Some(error)),
    })
}
