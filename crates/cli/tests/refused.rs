//! Tests programs `faun check` must reject or warn of, against its exact
//! standard error.
//!
//! Each case under `tests/refused/` is a file `<case>.fn`, or a directory
//! `<case>/` with entry `main.fn` for a case that needs more than one module.
//! `<case>.err` contains its whole standard error, verbatim, so a diagnostic
//! that loses its place, its caret or its help fails. The cases that are not
//! Faun's syntax are in `tests/refused_syntax/`, since the tree-sitter grammar
//! must parse every other program in the repository. Those in `tests/warned/`
//! are accepted, with warnings.
//!
//! `just bless` rewrites every `.err` from the current output; review the
//! diff, since that review is why they are kept. Each case is its own test,
//! so one can run alone and one failure does not hide another.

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
    trials.push(Trial::test("messages_follow_the_guide", check_grammar));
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

/// The rules of `docs/compiler/diagnostics.md` that need no judgement.
fn check_grammar() -> Result<(), Failed> {
    // The cases are rewriting the files this reads.
    if is_blessing() {
        return Ok(());
    }
    let mut broken = Vec::new();
    for case in collect_cases() {
        let output = fs::read_to_string(&case.golden)?;
        for sentence in output.lines().filter_map(sentence) {
            if let Some(rule) = broken_rule(sentence) {
                broken.push(format!("{}: {rule}: {sentence}", case.name));
            }
        }
    }
    if broken.is_empty() {
        Ok(())
    } else {
        Err(broken.join("\n").into())
    }
}

fn sentence(line: &str) -> Option<&str> {
    ["error: ", "warning: ", "= note: ", "= help: "]
        .iter()
        .find_map(|part| line.trim_start().strip_prefix(part))
}

fn broken_rule(sentence: &str) -> Option<String> {
    let words: Vec<&str> = sentence
        .split('`')
        .step_by(2)
        .flat_map(|prose| prose.split(|character: char| !character.is_alphabetic()))
        .filter(|word| !word.is_empty())
        .collect();
    let prose = format!(" {} ", words.join(" "));
    let has = |phrase: &str| prose.contains(&format!(" {phrase} "));
    if sentence.starts_with(char::is_uppercase) {
        Some("starts with a capital".to_owned())
    } else if sentence.ends_with('.') {
        Some("ends with a full stop".to_owned())
    } else if !sentence.starts_with("did you mean `")
        && ["I", "we", "us", "our", "you", "your"].into_iter().any(has)
    {
        Some("is not in the third person".to_owned())
    } else {
        let word = UNUSED_WORDS.into_iter().find(|word| has(word))?;
        Some(format!("says \"{word}\""))
    }
}

/// The words of the guide's "Not" column that no message has a use for.
const UNUSED_WORDS: [&str; 16] = [
    "answers",
    "asks",
    "goes on",
    "hands",
    "holds",
    "illegal",
    "invalid",
    "is not allowed",
    "must not",
    "parted",
    "refused",
    "takes apart",
    "uses up",
    "wanted",
    "wants",
    "works out",
];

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
        // Output off a terminal is uncoloured unless the environment forces
        // colour, which these tests must not inherit.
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
        .args(["check", "--color=always", "--target", "x86_64-linux"])
        .arg(format!("{case}.fn"))
        .current_dir(&directory)
        .output()
        .map_err(|error| format!("cannot run faun: {error}"))?;
    let reported = String::from_utf8(output.stderr).map_err(|_| "faun wrote non-UTF-8")?;
    // The colours follow rustc: `error` bold red, the message bold, the
    // gutter bold blue, where it happened bold red, the other place and its
    // label bold blue, `help` bright cyan.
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

/// An `.err` left behind when its case moved or was removed fails, rather
/// than staying as a file nobody reads.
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
