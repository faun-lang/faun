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
    let barb = faun_driver::optimize(report_warnings(checked, reports)?, target);
    let mut report = Report::default();
    if runtime {
        report.include_runtime();
    }
    report.variants(barb.program());
    let machine =
        faun_machine::lower_to_machine_ir_reported(&barb, &target.routines(), &mut report)
            .map_err(Diagnostic::compiler_bug)?;
    target
        .prepare_reported(&machine, &mut report)
        .map_err(Diagnostic::new)?;
    println!("Target {}", target.name());
    print!("{report}");
    Ok(ExitCode::SUCCESS)
}
