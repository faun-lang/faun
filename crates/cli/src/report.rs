use std::path::Path;
use std::process::ExitCode;

use faun_core::ir::Report;
use faun_core::targets::Target;
use faun_frontend::diagnostic::Diagnostic;

use crate::args::Reports;
use crate::{report_warnings, resolve_packages};

pub(crate) fn report(
    source: &Path,
    target: &dyn Target,
    reports: Reports,
) -> Result<ExitCode, Diagnostic> {
    let checked = faun_frontend::lower_to_barb_using(
        source,
        &faun_driver::platform(target),
        &resolve_packages(source)?,
    )?;
    let barb = faun_driver::optimize(report_warnings(checked, reports)?, target);
    let mut report = Report::default();
    report.variants(barb.program());
    let machine = faun_core::lower_to_machine_ir_reported(&barb, &target.routines(), &mut report)
        .map_err(Diagnostic::compiler_bug)?;
    target
        .prepare_reported(&machine, &mut report)
        .map_err(Diagnostic::new)?;
    println!("Target {}", target.name());
    print!("{report}");
    Ok(ExitCode::SUCCESS)
}
