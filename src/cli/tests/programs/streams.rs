//! The standard streams where the system does something less usual, as programs
//! run on this machine.

#![cfg(any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", target_os = "macos")
))]

use std::fs;
use std::io::{Read as _, Write as _};
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Duration;

use crate::support;

/// The package's program, built for this machine beside its source.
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

/// A file opens under the lowest free number, which is a standard stream's
/// where the program started without one.
#[test]
fn printing_never_goes_into_an_opened_file() {
    let package = support::Package::new(
        "closed-streams",
        r#"import faun.host {OutputMode.*}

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
