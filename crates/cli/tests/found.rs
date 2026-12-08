//! Programs the fuzzer found a target getting wrong, each now run on every
//! target: `found/NAME.fn` beside `found/NAME.out`, whose first line is the
//! program's argument and whose other lines are what it must print.
mod support;

use std::fs;
use std::path::Path;

use support::{MACHINES, Ran, faun};

#[test]
fn every_target_prints_the_same() {
    let found = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/found");
    let mut programs: Vec<_> = fs::read_dir(&found)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "fn"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty(), "no program in {}", found.display());
    for program in programs {
        let expected = fs::read_to_string(program.with_extension("out")).unwrap();
        let (argument, printed) = expected.split_once('\n').unwrap();
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &program, &[argument], b"");
            let name = program.display();
            assert_eq!(status, Some(0), "{name} on {target}: {stderr}");
            assert_eq!(stdout, printed, "{name} on {target}");
        }
    }
}
