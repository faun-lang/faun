use std::process::ExitCode;

use faun_frontend::diagnostic::Diagnostic;
use faun_machine::ir::Report;

use crate::args::{ReportCommand, ReportView, Reports};
use crate::diagnostics::report_warnings;
use crate::resolve_packages;

pub(crate) fn report(command: ReportCommand, reports: Reports) -> Result<ExitCode, Diagnostic> {
    let ReportCommand {
        target,
        source,
        view,
        only,
    } = command;
    let checked = faun_frontend::lower_to_barb_using(
        &source,
        &faun_driver::platform(target).with_source_locations(),
        resolve_packages(&source)?,
    )?;
    let barb = report_warnings(checked, reports)?;
    let name = only.as_deref();
    if view == ReportView::Facts {
        let optimized = faun_driver::optimize(barb, target);
        let text = optimized.render_facts(name);
        if let Some(name) = name
            && text.is_empty()
        {
            return Err(missing(name, "faun report --facts"));
        }
        println!("Target {}", target.name());
        print!("{text}");
        return Ok(ExitCode::SUCCESS);
    }

    let mut report = Report::default();
    if view == ReportView::Runtime {
        report.include_runtime();
    }
    faun_driver::report(barb, target, &mut report)?;
    if let Some(name) = name {
        report = report
            .only(name)
            .ok_or_else(|| missing(name, "faun report"))?;
    }
    println!("Target {}", target.name());
    print!("{report}");
    Ok(ExitCode::SUCCESS)
}

fn missing(name: &str, command: &str) -> Diagnostic {
    Diagnostic::new(format!("no type or function named `{name}` in this report"))
        .help(format!("run {command} without --only to list all names"))
}
