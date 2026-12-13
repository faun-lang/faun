//! Compare adjacent results in a single compilation.

use std::path::Path;
use std::time::Duration;

use faun_frontend::diagnostic::Diagnostic;
use faun_machine::targets::Target;
use similar::TextDiff;

use crate::args::Stage;
use crate::emit::{self, STAGES};

fn resolve(pass: &str) -> Result<(Stage, &'static str, &'static str), Diagnostic> {
    let (scope, name) = pass
        .split_once(':')
        .map_or((None, pass), |(stage, name)| (Some(stage), name));
    let mut matches = Vec::new();
    for stage in STAGES {
        if scope.is_some_and(|s| s != stage.name()) {
            continue;
        }
        let mut previous = "input";
        for next in stage.passes() {
            if next == name {
                matches.push((stage, previous, next));
            }
            previous = next;
        }
    }
    match matches.as_slice() {
        [found] => Ok(*found),
        [] => {
            Err(Diagnostic::new(format!("no pass named `{pass}`"))
                .help("run faun emit --list-passes"))
        }
        _ => {
            let choices = matches
                .iter()
                .map(|(stage, _, _)| format!("{}:{name}", stage.name()))
                .collect::<Vec<_>>();
            Err(Diagnostic::new(format!("ambiguous pass `{pass}`"))
                .help(format!("choose from {}", choices.join(", "))))
        }
    }
}

pub(crate) fn diff(
    source: &Path,
    target: &dyn Target,
    pass: &str,
    only: Option<&str>,
) -> Result<(), Diagnostic> {
    let (stage, previous, selected) = resolve(pass)?;
    let mut before = None;
    let mut after = None;
    emit::visit(stage, source, target, |name, view| {
        if name == previous {
            before = Some(view.render(only));
        } else if name == selected {
            after = Some(view.render(only));
        }
    })?;
    let (Some(before), Some(after)) = (before, after) else {
        return Err(Diagnostic::compiler_bug(format!(
            "missing snapshots for `{pass}`"
        )));
    };
    // A pass can introduce a definition or inline its last use.
    let (before, after) = match (before, after) {
        (Err(error), Err(_)) => return Err(error),
        (old, new) => (old.unwrap_or_default(), new.unwrap_or_default()),
    };
    if before == after {
        println!("No changes after {pass}");
        return Ok(());
    }
    let stage = stage.name();
    let changes = TextDiff::configure()
        .timeout(Duration::from_secs(2))
        .diff_lines(&before, &after);
    print!(
        "{}",
        changes.unified_diff().header(
            &format!("{stage}:{previous}"),
            &format!("{stage}:{selected}")
        )
    );
    Ok(())
}
