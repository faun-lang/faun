//! Runs the commands as a shell does, on Linux x86-64.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

/// Exits with the number of its arguments, which include its own name.
const COUNT: &str = "main!(h) -> h.exit!(U8.wrap(h.args!().size()))\n";

/// A folder for one test, deleted with the value.
struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("commands-{}", std::process::id()))
            .join(name);
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_tiny-core"));
        command.current_dir(&self.0).env("TMPDIR", &self.0);
        command.args(args);
        command
    }

    /// The exit status, standard output and standard error.
    fn run(&self, args: &[&str]) -> (i32, String, String) {
        let Output {
            status,
            stdout,
            stderr,
        } = self.command(args).output().unwrap();
        let text = |bytes| String::from_utf8(bytes).unwrap();
        (status.code().unwrap(), text(stdout), text(stderr))
    }

    #[track_caller]
    fn rejects(&self, args: &[&str], status: i32, error: &str) {
        let expected = (status, String::new(), format!("error: {error}\n"));
        assert_eq!(self.run(args), expected, "{args:?}");
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).ok();
    }
}

#[test]
fn run_passes_on_arguments_and_the_exit_status() {
    let folder = Folder::new("run");
    folder.write("main.fn", COUNT);
    for (args, status) in [
        (&["run"][..], 1),
        (&["run", "main.fn"], 1),
        (&["run", "."], 1),
        (&["run", "main.fn", "a", "--help"], 3),
        (&["run", "main.fn", "--", "a"], 2),
        (&["run", "main.fn", "a", "--"], 3),
        (&["run", "--", "a", "b"], 3),
        (&["run", "--target=x86_64-linux", "main.fn", "-o"], 2),
    ] {
        let expected = (status, String::new(), String::new());
        assert_eq!(folder.run(args), expected, "{args:?}");
    }
    let left = fs::read_dir(&folder.0).unwrap().count();
    assert_eq!(left, 1, "`run` leaves nothing in the temporary folder");
}

#[test]
fn build_names_and_replaces_the_executable() {
    let folder = Folder::new("build");
    folder.write("main.fn", COUNT);
    folder.write("hello.fn", COUNT);
    for (args, output) in [
        (&["build"][..], "build"),
        (&["build", "hello.fn"], "hello"),
        (&["build", "hello.fn"], "hello"),
        (&["build", "-o", "x", "hello.fn"], "x"),
        (&["build", "hello.fn", "--output=y"], "y"),
        (
            &["build", "hello.fn", "-oz", "--target", "x86_64-linux"],
            "z",
        ),
    ] {
        let expected = (0, format!("wrote {output}\n"), String::new());
        assert_eq!(folder.run(args), expected, "{args:?}");
        let program = Command::new(folder.0.join(output)).arg("a").status();
        assert_eq!(program.unwrap().code(), Some(2), "{args:?}");
    }
}

#[test]
fn build_keeps_sources_and_folders() {
    let folder = Folder::new("keep");
    folder.write("main.fn", COUNT);
    folder.write("other.fn", COUNT);
    fs::create_dir(folder.0.join("out")).unwrap();
    for file in ["main.fn", "other.fn"] {
        let error = format!("output `{file}` is a source file\n  = help: write to another path");
        folder.rejects(&["build", "-o", file], 1, &error);
        assert_eq!(fs::read_to_string(folder.0.join(file)).unwrap(), COUNT);
    }
    let error = "output `out` is a folder\n  = help: write to another path: `-o out/out`";
    folder.rejects(&["build", "-o", "out"], 1, error);
}

#[test]
fn check_writes_no_executable() {
    let folder = Folder::new("check");
    folder.write("main.fn", COUNT);
    let checked = (0, "checked main.fn\n".to_owned(), String::new());
    assert_eq!(folder.run(&["check"]), checked);
    assert_eq!(fs::read_dir(&folder.0).unwrap().count(), 1);
    folder.write("main.fn", "main!(h) -> h.exit!(True)\n");
    assert_eq!(folder.run(&["check"]).0, 1);
}

#[test]
fn errors_show_the_source() {
    let folder = Folder::new("errors");
    folder.write(
        "main.fn",
        "f(x) -> x + True\nmain!(h) -> h.exit!(U8.wrap(f(1)))\n",
    );
    folder.write("broken.fn", "main!(h) ->\n    h.exit!(1\n");
    for (file, error) in [("main.fn", MIXED), ("broken.fn", UNCLOSED)] {
        folder.rejects(&["check", file], 1, error);
    }
    let colored = folder.command(&["check"]).env("FORCE_COLOR", "1").output();
    assert!(colored.unwrap().stderr.contains(&b'\x1b'));
}

const MIXED: &str = "expected an integer
 --> main.fn:1:13
  |
1 | f(x) -> x + True
  |             ^^^^";

const UNCLOSED: &str = "this `(` needs a closing `)`
 --> broken.fn:2:12
  |
2 |     h.exit!(1
  |            ^";

#[test]
fn a_missing_source_file_is_explained() {
    let folder = Folder::new("missing");
    folder.write("hello.fn", COUNT);
    let missing = "No such file or directory (os error 2)";
    for (args, error) in [
        (
            &["check"][..],
            "this folder has no `main.fn`, so a source file is needed".to_owned(),
        ),
        (&["check", "."], "folder `.` has no `main.fn`".to_owned()),
        (
            &["check", "hello"],
            format!("cannot read `hello`: {missing}\n  = help: did you mean `hello.fn`?"),
        ),
        (&["check", "x.fn"], format!("cannot read `x.fn`: {missing}")),
    ] {
        folder.rejects(args, 1, &error);
    }
}

#[test]
fn wrong_arguments_exit_with_2() {
    let folder = Folder::new("wrong");
    folder.write("hello.fn", COUNT);
    for (args, error) in [
        (
            &["biuld"][..],
            "unknown command `biuld`\n  = help: did you mean `tiny-core build`?",
        ),
        (
            &["compile"],
            "unknown command `compile`\n  = help: did you mean `tiny-core build`?",
        ),
        (
            &["frobnicate"],
            "unknown command `frobnicate`\n  = help: see every command with `tiny-core --help`",
        ),
        (
            &["hello.fn"],
            "`hello.fn` is a file, not a command\n  = help: did you mean `tiny-core run hello.fn`?",
        ),
        (
            &["check", "-o", "x"],
            "`tiny-core check` takes no option `-o`\n  = help: see what it takes with `tiny-core check --help`",
        ),
        (
            &["build", "hello.fn", "b"],
            "`tiny-core build` takes no argument `b`\n  = help: see what it takes with `tiny-core build --help`",
        ),
        (
            &["build", "--target", "vax", "hello.fn"],
            "unknown target `vax`, expected x86_64-linux",
        ),
        (
            &["build", "hello.fn", "-o"],
            "missing argument for option '-o'",
        ),
    ] {
        folder.rejects(args, 2, error);
    }
}

#[test]
fn help_describes_each_command() {
    let folder = Folder::new("help");
    let (status, all, _) = folder.run(&["--help"]);
    assert_eq!(status, 0);
    assert_eq!(folder.run(&["help"]).1, all);
    assert_eq!(folder.run(&[]), (2, String::new(), all.clone()));
    for command in ["run", "build", "check"] {
        assert!(all.contains(&format!("\n    {command} ")), "{command}");
        let (status, help, _) = folder.run(&[command, "--help"]);
        assert_eq!(status, 0);
        let usage = format!("\nUsage: tiny-core {command} ");
        assert!(help.contains(&usage), "{help}");
        assert_eq!(folder.run(&["help", command]).1, help);
    }
    let version = format!("tiny-core {}\n", env!("CARGO_PKG_VERSION"));
    assert_eq!(folder.run(&["-V"]), (0, version, String::new()));
}
