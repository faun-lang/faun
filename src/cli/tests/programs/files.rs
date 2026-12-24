//! Files and the standard streams where the system does something less usual,
//! as programs run on this machine.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::fs;
use std::io::{Read as _, Write as _};
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use crate::support;

/// The package's program, built for x86-64 Linux beside its source.
fn build(package: &support::Package) -> PathBuf {
    let program = package.entry().with_extension("");
    let ran = support::faun(
        &["build", &format!("--output={}", program.display())],
        &package.entry(),
        &[],
        b"",
    );
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    program
}

/// Runs the package's program for `target` where its source is.
fn run_within(package: &support::Package, target: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["run", "--target", target, "main.fn"])
        .current_dir(package.root())
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "{target}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// Linux opens a file under the lowest free number, which is a standard
/// stream's where the program started without one.
#[test]
fn printing_never_goes_into_an_opened_file() {
    let package = support::Package::new(
        "closed-streams",
        r#"import std.host {OutputMode.*}

        main!(host) -> (
          host.files.open_output!("data.txt", Overwrite) is Ok(file) else return host.exit!(2)
          printed = host.stdout.write!("printed".to_utf8())
          reported = host.stderr.write!("reported".to_utf8())
          _ = file.write!("${printed} ${reported} data".to_utf8())
          _ = file.close!()
          host.exit!(0)
        )"#,
    );
    let program = build(&package);
    let status = Command::new("sh")
        .args(["-c", "exec \"$0\" <&- >&- 2>&-"])
        .arg(&program)
        .current_dir(package.root())
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(0));
    assert_eq!(
        fs::read_to_string(package.root().join("data.txt")).unwrap(),
        "Error(Other(9)) Error(Other(9)) data"
    );
}

/// Whoever shares a stream with a program can make it never wait. The program
/// waits all the same.
#[test]
fn streams_wait_where_another_program_made_them_never_wait() {
    let package = support::Package::new(
        "never-waiting-streams",
        r#"main!(host) -> (
          first = host.stdin.read_some!(3)
          rest = host.stdin.read_all!()
          bytes = List.repeat('x', 2000000)
          one = host.stdout.write!(bytes)
          many = host.stdout.write_pieces!([bytes, bytes])
          some = host.stdout.write_some!(['y'])
          host.print!(Str.from_utf8(bytes).ok_or(""))
          _ = host.stderr.write!("${first} ${rest} ${one} ${many} ${some}".to_utf8())
          host.exit!(0)
        )"#,
    );
    let program = build(&package);
    let (mut input, theirs_in) = UnixStream::pair().unwrap();
    let (mut output, theirs_out) = UnixStream::pair().unwrap();
    theirs_in.set_nonblocking(true).unwrap();
    theirs_out.set_nonblocking(true).unwrap();
    let child = Command::new(program)
        .stdin(Stdio::from(OwnedFd::from(theirs_in)))
        .stdout(Stdio::from(OwnedFd::from(theirs_out)))
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    for part in [&b"abc"[..], b"de"] {
        std::thread::sleep(Duration::from_millis(50));
        input.write_all(part).unwrap();
    }
    drop(input);
    std::thread::sleep(Duration::from_millis(50));
    let mut written = Vec::new();
    output.read_to_end(&mut written).unwrap();
    let ended = child.wait_with_output().unwrap();
    assert_eq!(ended.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(ended.stderr).unwrap(),
        "Ok(Data([97, 98, 99])) Ok([100, 101]) Ok({}) Ok({}) Ok(1)"
    );
    assert_eq!(written.len(), 8_000_001);
}

/// A size can be past a word on a 32-bit target, and past what any list there
/// contains.
#[test]
fn large_files_have_their_size() {
    let package = support::Package::new(
        "large-file",
        r#"import std.host {Files, IoError}

        main!(host) -> (
          read = read!(host.files)
          host.println!("${read}")
          host.exit!(0)
        )

        read! : Files => Result(Str, IoError)
        read!(files) -> (
          file = files.open!("large")?
          size = file.size!()
          last = file.read_at!(4999999998, 10)
          end = file.read_at!(5000000000, 10)
          file.close!()?
          Ok("${size} ${last} ${end}")
        )"#,
    );
    let large = fs::File::create(package.root().join("large")).unwrap();
    large.set_len(5_000_000_000).unwrap();
    for target in ["x86_64-linux", "wasm32-wasi"] {
        assert_eq!(
            run_within(&package, target),
            "Ok(\"Ok(5000000000) Ok(Data([0, 0])) Ok(End)\")\n",
            "{target}"
        );
    }
}

#[test]
fn a_directory_opens_but_does_not_read() {
    let package = support::Package::new(
        "read-directory",
        r#"main!(host) -> (
          host.files.open!("folder") is Ok(folder) else return host.exit!(2)
          read = folder.read_all!()
          _ = folder.close!()
          host.println!("${read}")
          host.exit!(0)
        )"#,
    );
    fs::create_dir(package.root().join("folder")).unwrap();
    for target in ["x86_64-linux", "wasm32-wasi"] {
        assert_eq!(
            run_within(&package, target),
            "Error(IsADirectory)\n",
            "{target}"
        );
    }
}

/// Renames and removes each name in turn, and prints what the system said.
const RENAMES: &str = r#"main!(host) -> (
  [
    ("old", "new"), ("new", "taken"), ("taken", "folder/moved"),
    ("missing", "new"), ("folder/moved", "none/moved"), ("folder/moved", "folder/moved/x"),
    ("folder/moved", "full"), ("folder/moved", "../out"), ("../out", "in"),
    ("folder/moved", "above/out"), ("empty", "kept"), ("link", "folder/link"),
  ].each!(|(from, to)| (
    renamed = host.files.rename!(from, to)
    host.println!("${from} ${to}: ${renamed}")
  ))
  ["folder/moved", "folder/moved", "folder/link", "full", "../out", "above/out", "none/x", "kept/x", "a\0"].each!(|name| (
    removed = host.files.remove!(name)
    host.println!("${name}: ${removed}")
  ))
  host.exit!(0)
)"#;

/// A file under each name in `RENAMES` that has one, a full directory, an
/// empty one, and links to a file and to outside.
fn plant(tree: &Path) {
    for name in ["old", "taken", "kept"] {
        fs::write(tree.join(name), name).unwrap();
    }
    for name in ["folder", "full", "empty"] {
        fs::create_dir_all(tree.join(name)).unwrap();
    }
    fs::write(tree.join("full/inside"), "").unwrap();
    for (to, link) in [("kept", "link"), ("..", "above")] {
        let _ = fs::remove_file(tree.join(link));
        std::os::unix::fs::symlink(to, tree.join(link)).unwrap();
    }
}

fn renamed_and_removed(escapes: &str) -> String {
    format!(
        "old new: Ok({{}})\n\
         new taken: Ok({{}})\n\
         taken folder/moved: Ok({{}})\n\
         missing new: Error(NotFound)\n\
         folder/moved none/moved: Error(NotFound)\n\
         folder/moved folder/moved/x: Error(NotADirectory)\n\
         folder/moved full: Error(IsADirectory)\n\
         folder/moved ../out: Error({escapes})\n\
         ../out in: Error({escapes})\n\
         folder/moved above/out: Error({escapes})\n\
         empty kept: Error(NotADirectory)\n\
         link folder/link: Ok({{}})\n\
         folder/moved: Ok({{}})\n\
         folder/moved: Error(NotFound)\n\
         folder/link: Ok({{}})\n\
         full: Error(IsADirectory)\n\
         ../out: Error({escapes})\n\
         above/out: Error({escapes})\n\
         none/x: Error(NotFound)\n\
         kept/x: Error(NotADirectory)\n\
         a\0: Error(Malformed)\n"
    )
}

#[test]
fn files_are_renamed_and_removed() {
    let package = support::Package::new("renamed-files", RENAMES);
    let tree = package.root();
    // Wasmtime says that a name reaching above is one the program may not
    // use.
    for (target, escapes) in [("x86_64-linux", "Escapes"), ("wasm32-wasi", "Denied")] {
        plant(tree);
        let expected = renamed_and_removed(escapes);
        assert_eq!(run_within(&package, target), expected, "{target}");
        assert_eq!(fs::read_to_string(tree.join("kept")).unwrap(), "kept");
        assert!(!tree.join("old").exists() && !tree.join("taken").exists());
    }
}

const SAVES: &str = r#"package {
  uses: {
    save: "LIBRARY"
  }
}

import save {save!}

main!(host) -> (
  ["file", "folder", "none/file"].each!(|name| (
    saved = save!(host.files, host.entropy, name, "new".to_utf8())
    host.println!("${saved}")
  ))
  host.exit!(0)
)
"#;

/// `save!` leaves the name with what it had, and nothing beside it, where the
/// last step fails.
#[test]
fn a_failed_save_changes_nothing() {
    let library = support::library("save").join("src/save");
    let package = support::Package::empty("save");
    let source = SAVES.replace("LIBRARY", library.to_str().unwrap());
    package.write("main.fn", &source);
    for target in ["x86_64-linux", "wasm32-wasi"] {
        fs::write(package.root().join("file"), "old").unwrap();
        fs::create_dir_all(package.root().join("folder")).unwrap();
        assert_eq!(
            run_within(&package, target),
            "Ok({})\nError(IsADirectory)\nError(NotFound)\n",
            "{target}"
        );
        assert_eq!(
            fs::read_to_string(package.root().join("file")).unwrap(),
            "new"
        );
        let mut names: Vec<_> = fs::read_dir(package.root())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, ["file", "folder", "main.fn"], "{target}");
    }
}
