//! Tests what `faun` prints for help, its version and misuse. Help and the
//! version go to standard output with exit code 0. Misuse goes to standard
//! error with exit code 2.

use std::path::Path;
use std::process::Command;

use crate::support::{Package, Ran};

fn faun_in(directory: &Path, args: &[&str]) -> Ran {
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(args)
        .current_dir(directory)
        .output()
        .unwrap();
    Ran {
        status: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn faun(args: &[&str]) -> Ran {
    faun_in(&std::env::temp_dir(), args)
}

#[test]
fn bare_faun_prints_help() {
    let Ran {
        status,
        stdout: out,
        stderr: help,
    } = faun(&["--help"]);
    assert_eq!(status, Some(0));
    assert!(help.is_empty(), "{help}");
    let Ran {
        status,
        stdout: nothing,
        stderr: said,
    } = faun(&[]);
    assert_eq!(status, Some(2));
    assert!(nothing.is_empty(), "{nothing}");
    assert_eq!(said, out);
    assert!(said.starts_with("The Faun compiler\n\nUsage: faun COMMAND ...\n"));
    assert!(said.contains("\n    check  "), "{said}");
    assert!(!said.contains("\n    census  "), "{said}");
}

#[test]
fn help_is_a_command_too() {
    assert_eq!(faun(&["help"]).stdout, faun(&["--help"]).stdout);
    let Ran { status, stdout, .. } = faun(&["help", "run"]);
    assert_eq!(status, Some(0));
    assert_eq!(stdout, faun(&["run", "--help"]).stdout);
}

#[test]
fn help_examples_work() {
    let package = Package::new(
        "usage-examples",
        r"
        double : Nat -> Nat
        double(n) -> n + n
        expect double(2) == 4
        main!(host) -> host.exit!(0)",
    );
    let directory = package.entry().parent().unwrap().to_owned();
    let hello = include_str!("../../../../examples/hello.fn");
    // An error message shows this same program to a reader who has none.
    assert_eq!(hello.trim_end(), faun_diagnostics::programs::FIRST_PROGRAM);
    std::fs::write(directory.join("hello.fn"), hello).unwrap();
    let Ran { stdout: help, .. } = faun(&["--help"]);
    let (_, examples) = help.split_once("\nExamples:\n").expect("help has examples");
    let invocations = examples
        .lines()
        .map(|line| {
            line.trim()
                .split_once("  ")
                .expect("an example and what it does")
                .0
        })
        .collect::<Vec<_>>();
    assert_eq!(invocations.len(), 6, "{examples}");
    for invocation in invocations {
        let args = invocation.strip_prefix("faun ").unwrap();
        let args = args.split(' ').collect::<Vec<_>>();
        let Ran {
            status,
            stdout: out,
            stderr: said,
        } = faun_in(&directory, &args);
        assert_eq!(status, Some(0), "{invocation}: {out}{said}");
    }
}

#[test]
fn source_as_command_shows_run() {
    let Ran {
        status,
        stdout: out,
        stderr: said,
    } = faun(&["hello.fn"]);
    assert_eq!(status, Some(2));
    assert!(out.is_empty(), "{out}");
    assert_eq!(
        said,
        "error: `hello.fn` is a file, not a command\n  \
         = help: did you mean `faun run hello.fn`?\n"
    );
    let manifest = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml");
    let Ran { stderr: said, .. } = faun(&[manifest]);
    assert!(
        said.contains(&format!("did you mean `faun run {manifest}`?")),
        "{said}"
    );
}

#[test]
fn explains_an_unknown_command() {
    for (args, help) in [
        (&["rnu"][..], "did you mean `faun run`?"),
        (&["compile", "main.fn"], "did you mean `faun build`?"),
        (&["version"], "did you mean `faun --version`?"),
        (&["rnu", "--help"], "did you mean `faun run`?"),
        (&["help", "rnu"], "did you mean `faun run`?"),
        (&["init"], "see every command with `faun --help`"),
    ] {
        let Ran { status, stderr, .. } = faun(args);
        assert_eq!(status, Some(2), "{args:?}");
        let written = args.iter().find(|arg| **arg != "help").unwrap();
        assert_eq!(
            stderr,
            format!("error: unknown command `{written}`\n  = help: {help}\n")
        );
    }
}

#[test]
fn names_the_argument_that_a_command_does_not_take() {
    for (args, error) in [
        (
            &["run", "--relase", "b.fn"][..],
            "error: `faun run` takes no option `--relase`\n  \
             = help: see what it takes with `faun run --help`\n",
        ),
        (
            &["check", "a.fn", "b.fn"],
            "error: `faun check` takes no argument `b.fn`\n  \
             = help: see what it takes with `faun check --help`\n",
        ),
    ] {
        let Ran { status, stderr, .. } = faun(args);
        assert_eq!((status, stderr.as_str()), (Some(2), error));
    }
}

#[test]
fn folder_without_a_root_module_names_the_module_like_it() {
    let package = Package::empty("folder-root");
    for folder in ["empty", "json"] {
        std::fs::create_dir(package.root().join(folder)).unwrap();
    }
    std::fs::write(package.root().join("json/json.fn"), "x = 1\n").unwrap();
    for (folder, error) in [
        ("empty", "error: folder `empty` has no `main.fn`\n"),
        (
            "json",
            "error: folder `json` has no `main.fn`, did you mean `json/json.fn`?\n",
        ),
    ] {
        let Ran { status, stderr, .. } = faun_in(package.root(), &["check", folder]);
        assert_eq!((status, stderr.as_str()), (Some(2), error));
    }
}

#[test]
fn missing_stage_shows_usage() {
    let Ran {
        status,
        stdout: out,
        stderr: said,
    } = faun(&["emit"]);
    assert_eq!(status, Some(2));
    assert!(out.is_empty(), "{out}");
    assert_eq!(
        said,
        "error: `faun emit` needs a stage to print: barb, machine, claims, target or storage\n\n\
         Usage: faun emit [--facts] [--after=PASS] [--target=TARGET] [--only=NAME] STAGE [PATH]\n\n\
         For more, try `faun emit --help`\n"
    );
}

#[test]
fn source_defaults_to_the_folders_main() {
    let package = Package::new(
        "default-source",
        r"main!(host) -> (
          host.println!(host.args!().size().inspect())
          host.exit!(0)
        )",
    );
    let root = package.root();
    let folder = root.to_str().unwrap();
    for (args, printed) in [
        (&["run"][..], "1\n"),
        (&["run", "."], "1\n"),
        (&["run", folder, "a"], "2\n"),
        (&["run", "--", "--a", "b"], "3\n"),
        (&["check"], "checked main.fn\n"),
    ] {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun_in(root, args);
        assert_eq!((status, stdout.as_str()), (Some(0), printed), "{stderr}");
    }

    let empty = Package::empty("no-source");
    for args in [&["run"][..], &["test"], &["emit", "barb"], &["docs"]] {
        let Ran { status, stderr, .. } = faun_in(empty.root(), args);
        assert_eq!(status, Some(2), "{args:?}");
        assert_eq!(
            stderr,
            "error: this folder has no `main.fn`, so a source file is needed\n"
        );
    }
}

#[test]
fn version_is_one_line() {
    let Ran {
        status,
        stdout: out,
        stderr: said,
    } = faun(&["--version"]);
    assert_eq!(status, Some(0));
    assert!(said.is_empty(), "{said}");
    assert_eq!(out, concat!("faun ", env!("CARGO_PKG_VERSION"), "\n"));
}

#[test]
fn output_keeps_sources() {
    let package = Package::new("output-keeps-sources", "main!(host) -> host.exit!(0)");
    let entry = package.entry();
    let source = std::fs::read_to_string(&entry).unwrap();
    let module = package.write("util.fn", "export {one}\none = 1\n");
    let error = |output: &str| format!("error: output `{output}` is a source file\n");
    for (output, help) in [
        ("main.fn", " = help: write to another path: `-o main`\n"),
        ("./main.fn", " = help: write to another path: `-o ./main`\n"),
        ("util.fn", " = help: write to another path: `-o util`\n"),
    ] {
        let Ran { status, stderr, .. } =
            faun_in(package.root(), &["build", "-o", output, "main.fn"]);
        assert_eq!(status, Some(1), "{output}");
        assert_eq!(stderr, format!("{} {help}", error(output)));
    }
    assert_eq!(std::fs::read_to_string(&entry).unwrap(), source);
    assert!(
        std::fs::read_to_string(module)
            .unwrap()
            .starts_with("export")
    );

    // The file `main` has no `.fn` suffix to remove, so there is no shorter
    // output name to suggest.
    std::fs::rename(&entry, package.root().join("main")).unwrap();
    let Ran { status, stderr, .. } = faun_in(package.root(), &["build", "-o", "main", "main"]);
    assert_eq!(status, Some(1));
    assert!(
        stderr.ends_with("= help: write to another path\n"),
        "{stderr}"
    );

    for _ in 0..2 {
        let Ran { status, .. } = faun_in(package.root(), &["build", "-o", "program", "main"]);
        assert_eq!(status, Some(0), "an earlier build is replaced");
    }
}

#[cfg(unix)]
#[test]
fn output_keeps_a_source_behind_a_link() {
    let package = Package::new("output-keeps-link", "main!(host) -> host.exit!(0)");
    std::os::unix::fs::symlink(package.entry(), package.root().join("program")).unwrap();
    let Ran { status, stderr, .. } =
        faun_in(package.root(), &["build", "-o", "program", "main.fn"]);
    assert_eq!(status, Some(1));
    assert!(
        stderr.starts_with("error: output `program` is a source file\n"),
        "{stderr}"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn closed_output_ends_quietly() {
    use std::process::Stdio;
    let command = |args: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_faun"));
        command.args(args).stderr(Stdio::piped());
        command
    };
    let example = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/hello.fn");
    for args in [&["--help"][..], &["emit", "barb", example]] {
        let mut child = command(args).stdout(closed_pipe()).spawn().unwrap();
        assert!(child.wait().unwrap().success(), "{args:?}");
        let said = std::io::read_to_string(child.stderr.unwrap()).unwrap();
        assert!(said.is_empty(), "{said}");

        let full = std::fs::File::options().write(true).open("/dev/full");
        let output = command(args).stdout(full.unwrap()).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{args:?}");
        let said = String::from_utf8_lossy(&output.stderr);
        assert!(
            said.starts_with("error: cannot write standard output: No space left"),
            "{said}"
        );
    }
    let status = command(&["check", "missing.fn"])
        .stderr(closed_pipe())
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(1), "an error with nowhere to go");
}

/// Returns the writing end of a pipe whose reading end is closed.
#[cfg(target_os = "linux")]
fn closed_pipe() -> std::process::Stdio {
    let (_, writer) = std::io::pipe().unwrap();
    writer.into()
}

#[test]
fn source_without_its_suffix_names_the_file() {
    let package = Package::new("suffix", "main!(host) -> host.exit!(0)");
    let Ran { status, stderr, .. } = faun_in(package.root(), &["check", "main"]);
    assert_eq!(status, Some(1));
    assert!(stderr.starts_with("error: cannot read `main`"), "{stderr}");
    assert!(
        stderr.ends_with("= help: did you mean `main.fn`?\n"),
        "{stderr}"
    );
    let Ran { stderr, .. } = faun_in(package.root(), &["check", "other"]);
    assert!(!stderr.contains("help"), "{stderr}");
}

#[test]
fn output_is_named_after_the_program() {
    let package = Package::empty("named-output");
    let root = package.root();
    let program = "main!(host) -> host.exit!(0)\n";
    package.write("hello.fn", program);
    package.write("game/main.fn", program);
    for (directory, args, written) in [
        (root.to_owned(), &["build", "hello.fn"][..], "hello"),
        (
            root.to_owned(),
            &["build", "--target", "wasm32-wasi", "game"],
            "game.wasm",
        ),
        (root.join("game"), &["build"], "game"),
    ] {
        let Ran { stdout, stderr, .. } = faun_in(&directory, args);
        assert!(stdout.starts_with(&format!("wrote {written}")), "{stderr}");
    }
    let Ran { status, stderr, .. } = faun_in(root, &["build", "--target", "x86_64-linux", "game"]);
    assert_eq!(status, Some(1));
    assert_eq!(
        stderr,
        "error: output `game` is a folder\n  = help: write to another path: `-o game/game`\n"
    );
}

#[test]
fn output_takes_a_targets_suffix_once() {
    let package = Package::new("target-suffix", "main!(host) -> host.exit!(0)");
    for (output, written) in [
        ("whole.wasm", "whole.wasm"),
        ("bare", "bare.wasm"),
        ("v1.2", "v1.2.wasm"),
    ] {
        let args = ["build", "--target", "wasm32-wasi", "-o", output, "main.fn"];
        let Ran { status, stderr, .. } = faun_in(package.root(), &args);
        assert_eq!(status, Some(0), "{stderr}");
        assert!(package.root().join(written).is_file(), "{written}");
    }
    assert!(!package.root().join("whole.wasm.wasm").exists());
}
