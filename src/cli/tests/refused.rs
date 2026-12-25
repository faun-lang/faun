//! Tests programs that `faun check` must reject or warn about, by its exact
//! standard error.
//!
//! Each case under `tests/refused/` is a file `<case>.fn`, or a directory
//! `<case>/` with the entry `main.fn` if it needs more than one module.
//! `<case>.err` contains its whole standard error. So a message that loses its
//! position, its caret or its help fails the test.
//!
//! The cases in `tests/refused_syntax/` aren't valid Faun syntax. They are in a
//! separate directory because faun-lang/tree-sitter-faun parses all the other
//! programs here each night. The programs in `tests/warned/` are accepted with
//! warnings.
//!
//! `just bless` rewrites every `.err` from the current output. Always review
//! the diff. Each case is a test of its own, so you can run one alone, and one
//! failure doesn't hide another.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use libtest_mimic::{Arguments, Failed, Trial};

fn main() {
    let arguments = Arguments::from_args();
    let mut trials = Vec::new();
    for case in collect_cases() {
        let name = case.name.clone();
        let trial = Trial::test(name, move || check(&case));
        trials.push(trial);
    }
    trials.push(Trial::test("every_err_file_has_its_case", check_orphans));
    trials.push(Trial::test(
        "color_always_paints_what_it_says",
        check_colors,
    ));
    libtest_mimic::run(&arguments, trials).exit();
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Refused,
    Warned,
}

struct CaseDirectory {
    path: PathBuf,
    verdict: Verdict,
}

fn case_directories() -> [CaseDirectory; 3] {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    [
        ("refused", Verdict::Refused),
        ("refused_syntax", Verdict::Refused),
        ("warned", Verdict::Warned),
    ]
    .map(|(name, verdict)| CaseDirectory {
        path: tests.join(name),
        verdict,
    })
}

struct Case {
    name: String,
    directory: PathBuf,
    /// Relative to `directory`.
    entry: PathBuf,
    golden: PathBuf,
    verdict: Verdict,
}

fn collect_cases() -> Vec<Case> {
    let mut cases: Vec<Case> = case_directories()
        .iter()
        .flat_map(collect_cases_in)
        .collect();
    cases.sort_by(|a, b| a.name.cmp(&b.name));
    cases
}

fn collect_cases_in(
    CaseDirectory {
        path: directory,
        verdict,
    }: &CaseDirectory,
) -> Vec<Case> {
    let mut cases = Vec::new();
    for entry in fs::read_dir(directory).expect("the cases are readable") {
        let path = entry.expect("the cases are readable").path();
        let name = path.file_stem().expect("a case has a name");
        let name = name.to_string_lossy().into_owned();
        let entry = if path.is_dir() {
            PathBuf::from(&name).join("main.fn")
        } else if path.extension().is_some_and(|extension| extension == "fn") {
            PathBuf::from(format!("{name}.fn"))
        } else {
            continue;
        };
        let golden = directory.join(format!("{name}.err"));
        cases.push(Case {
            name,
            directory: directory.clone(),
            entry,
            golden,
            verdict: *verdict,
        });
    }
    cases
}

fn check(case: &Case) -> Result<(), Failed> {
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["check", "--target", "x86_64-linux"])
        .arg(&case.entry)
        .current_dir(&case.directory)
        // The output isn't a terminal, so it has no colour unless the
        // environment forces it. The test must not inherit that setting.
        .env_remove("CLICOLOR_FORCE")
        .env_remove("FORCE_COLOR")
        .output()
        .map_err(|error| format!("cannot run faun: {error}"))?;
    let verdict = if output.status.success() {
        Verdict::Warned
    } else {
        Verdict::Refused
    };
    if verdict != case.verdict {
        return Err(format!("faun check says {verdict:?}, not {:?}", case.verdict).into());
    }
    let reported = String::from_utf8(output.stderr).map_err(|_| "faun wrote non-UTF-8")?;
    if is_blessing() {
        fs::write(&case.golden, &reported)
            .map_err(|error| format!("cannot write {}: {error}", case.golden.display()))?;
        return Ok(());
    }
    let Ok(expected) = fs::read_to_string(&case.golden) else {
        let message = format!(
            "{} is missing; run `just bless` and read what it wrote\n\n{reported}",
            case.golden.display()
        );
        return Err(message.into());
    };
    if reported != expected {
        let message = format!(
            "faun check said something else.\n\n\
             --- expected ({}) ---\n{expected}\n\
             --- said ---\n{reported}\n\
             If what it says now is better, run `just bless` and read the diff.",
            case.golden.display()
        );
        return Err(message.into());
    }
    Ok(())
}

fn check_colors() -> Result<(), Failed> {
    let case = "a_method_given_fewer_arguments_than_it_takes";
    let [
        CaseDirectory {
            path: directory, ..
        },
        ..,
    ] = case_directories();
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["check", "--target", "x86_64-linux"])
        .env("FORCE_COLOR", "1")
        .arg(format!("{case}.fn"))
        .current_dir(&directory)
        .output()
        .map_err(|error| format!("cannot run faun: {error}"))?;
    let reported = String::from_utf8(output.stderr).map_err(|_| "faun wrote non-UTF-8")?;
    // The colours follow rustc. `error` is bold red and the message is bold.
    // The gutter is bold blue, the place of the error is bold red, and the
    // other place and its label are bold blue. `help` is bright cyan.
    let painted = [
        "\x1b[1;31merror\x1b[0m\x1b[1m: `blocks` takes 1 argument, but 0 were given\x1b[0m\n",
        " \x1b[1;34m-->\x1b[0m a_method",
        "\x1b[1;34m2 |\x1b[0m halves",
        "\x1b[1;31m^^^^^^\x1b[0m\x1b[1;34m--\x1b[0m \x1b[1;34man argument of type `Nat` is missing\x1b[0m",
        "\x1b[1;34m =\x1b[0m \x1b[1;96mhelp\x1b[0m: provide the argument",
    ];
    if let Some(missing) = painted.iter().find(|part| !reported.contains(*part)) {
        return Err(format!("no {missing:?} in {reported:?}").into());
    }
    let plain = strip_colors(&reported);
    let golden = fs::read_to_string(directory.join(format!("{case}.err")))
        .map_err(|error| format!("cannot read the golden: {error}"))?;
    if plain != golden {
        return Err(format!("beneath its colours it said {plain:?}, not {golden:?}").into());
    }
    Ok(())
}

fn strip_colors(text: &str) -> String {
    let mut plain = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('\x1b') {
        plain.push_str(&rest[..at]);
        let after = &rest[at..];
        rest = after.find('m').map_or("", |end| &after[end + 1..]);
    }
    plain.push_str(rest);
    plain
}

/// Fails if an `.err` file has no case, which happens when the case is moved or
/// removed. Otherwise nobody would notice the file.
fn check_orphans() -> Result<(), Failed> {
    let cases = collect_cases();
    let mut orphans = Vec::new();
    for directory in case_directories() {
        for entry in fs::read_dir(directory.path).expect("the cases are readable") {
            let path = entry.expect("the cases are readable").path();
            if path.extension().is_some_and(|extension| extension == "err")
                && !cases.iter().any(|case| case.golden == path)
            {
                orphans.push(path.display().to_string());
            }
        }
    }
    if orphans.is_empty() {
        return Ok(());
    }
    Err(format!("no case for {}", orphans.join(", ")).into())
}

fn is_blessing() -> bool {
    std::env::var_os("FAUN_BLESS").is_some_and(|value| value != "0")
}
