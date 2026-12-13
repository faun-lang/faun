use std::process::ExitCode;

use faun_frontend::diagnostic::Diagnostic;
use faun_machine::ir::Report;

use crate::args::{ReportCommand, Reports};
use crate::diagnostics::report_warnings;
use crate::resolve_packages;

pub(crate) fn report(command: ReportCommand, reports: Reports) -> Result<ExitCode, Diagnostic> {
    let ReportCommand {
        target,
        source,
        runtime,
    } = command;
    let checked = faun_frontend::lower_to_barb_using(
        &source,
        &faun_driver::platform(target).with_source_locations(),
        resolve_packages(&source)?,
    )?;
    let barb = report_warnings(checked, reports)?;
    let mut report = Report::default();
    if runtime {
        report.include_runtime();
    }
    faun_driver::report(barb, target, &mut report)?;
    println!("Target {}", target.name());
    print!("{report}");
    Ok(ExitCode::SUCCESS)
}
