//! Names the passes that change what a program does: the program each pass
//! leaves is evaluated, from Barb's first to the last of machine IR.
//!
//! Enter at [`blame`].

use std::path::Path;

use faun_machine::{ir, targets};

use crate::oracle::Observation;
use crate::reference::{Limits, Schedule, catching, executed, lower, panic_message, prepare};

/// The `blame` command: writes how the program first ends, then each pass
/// after which it ends otherwise.
pub(crate) fn blame(source: &Path, schedule: Schedule, size: u64, fuel: u64) {
    prepare();
    let limits = Limits {
        fuel,
        output: Limits::OUTPUT,
    };
    match lower(source) {
        Ok(lowered) => blamed(lowered.0, schedule, size, limits),
        Err(observation) => println!("{observation}"),
    }
}

fn blamed(program: barb::Program, schedule: Schedule, size: u64, limits: Limits) {
    let target = schedule.target();
    let routines = target.routines();
    let facts = ir::barb_target(&program, &routines);
    let mut changes = Changes(None);
    let unscheduled = |program: &barb::Program| {
        caught(|| {
            let program = barb::test_support::unoptimized(program.clone(), &facts);
            let machine = faun_machine::lower_to_machine_ir(&program, &routines)?;
            let prepared = targets::prepare(target, &machine)?;
            Ok(executed(&prepared, target.word(), size, limits).observation)
        })
    };
    changes.note("source", unscheduled(&program));
    let optimized = catching(|| {
        barb::optimize_watched(program, &facts, &mut |name, program| {
            changes.note(name, unscheduled(program));
        })
    });
    let optimized = match optimized {
        Ok(optimized) => optimized,
        Err(panic) => return println!("Barb's next pass {}", panic_message(panic.as_ref())),
    };
    let ended = caught(|| {
        let mut watch = |name, machine: &ir::Program| {
            changes.note(
                name,
                caught(|| Ok(executed(machine, target.word(), size, limits).observation)),
            );
        };
        let machine = faun_machine::lower_to_machine_ir_watched(&optimized, &routines, &mut watch)?;
        let prepared = targets::prepare_watched(target, &machine, &mut watch)?;
        Ok(executed(&prepared, target.word(), size, limits).observation)
    });
    changes.note("the end of machine IR", ended);
}

/// What `work` observes, a panic or an error being a crash.
fn caught(work: impl FnOnce() -> Result<Observation, String>) -> Observation {
    match catching(work) {
        Ok(Ok(observation)) => observation,
        Ok(Err(error)) => Observation::Crashed(error),
        Err(panic) => Observation::Crashed(panic_message(panic.as_ref())),
    }
}

/// What the program did after the last pass that changed it.
struct Changes(Option<Observation>);

impl Changes {
    fn note(&mut self, pass: &str, observation: Observation) {
        if self.0.as_ref() != Some(&observation) {
            println!("after {pass}: {observation}");
            self.0 = Some(observation);
        }
    }
}
