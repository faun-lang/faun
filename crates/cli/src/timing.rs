//! Wall time between pass boundaries. Defer formatting until emission finishes.

use crate::{Reports, report_warnings, resolve_packages};
use faun_frontend::diagnostic::Diagnostic;
use faun_machine::targets::{SymbolTable, Target};
use std::path::Path;
use std::time::Instant;

pub(crate) fn time(source: &Path, target: &dyn Target, reports: Reports) -> Result<(), Diagnostic> {
    let mut stops = Vec::with_capacity(64);
    let mut record =
        |stage: &'static str, pass: &'static str| stops.push((stage, pass, Instant::now()));
    let start = Instant::now();
    let platform = faun_driver::platform(target);
    let packages = resolve_packages(source)?;
    record("", "packages");
    let (checked, phases) = faun_frontend::lower_to_barb_timed(source, &platform, packages)?;
    let program = report_warnings(checked, reports)?;
    record("", "frontend");
    let optimized =
        faun_driver::optimize_watched(program, target, &mut |name, _| record("barb:", name));
    record("barb:", "for-target");
    let machine = faun_driver::lower_to_machine_ir_watched(&optimized, target, &mut |name, _| {
        record("machine:", name);
    })?;
    let prepared = target
        .prepare_watched(&machine, &mut |name, _| record("target:", name))
        .map_err(Diagnostic::new)?;
    record("", "validation");
    let _image = target.emit_with(&prepared, SymbolTable::Omitted);
    record("", "emit");

    print_times(start, &stops, &phases);
    Ok(())
}

fn print_times(start: Instant, stops: &[(&str, &str, Instant)], phases: &faun_frontend::Timings) {
    let mut previous = start;
    for &(stage, name, end) in stops {
        println!(
            "{:10.3} ms  {stage}{name}",
            (end - previous).as_secs_f64() * 1000.0
        );
        if name == "frontend" {
            for (phase, elapsed) in [
                ("load", phases.load),
                ("tokenize", phases.tokenize),
                ("parse", phases.parse),
                ("resolve", phases.resolve),
                ("check", phases.check),
                ("lower", phases.lower),
            ] {
                println!("{:10.3} ms    {phase}", elapsed.as_secs_f64() * 1000.0);
            }
        }
        previous = end;
    }
    println!(
        "{:10.3} ms  total",
        (previous - start).as_secs_f64() * 1000.0
    );
}
