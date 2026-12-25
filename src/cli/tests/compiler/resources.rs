//! Tests of resources, which a program must consume exactly once.
//!
//! On every path through a function, an open file is closed, or returned to a
//! caller that closes it. The compiler infers what a function does with a file
//! from the function's body.

use std::path::PathBuf;
use std::process::Command;

use crate::support;
use crate::support::{Directory, ExitedAmongFiles, Package};

fn example(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/files")
        .join(name)
}

#[test]
fn copy_copies_file() {
    let text = b"hello file\n".to_vec();
    let files = [("input.txt".to_owned(), text.clone())].into();
    let ExitedAmongFiles {
        status,
        written,
        files: left,
    } = support::run_with_files(&example("copy.fn"), files);
    assert_eq!((status, written.as_str()), (0, "copied\n"));
    assert_eq!(left["output.txt"], text);
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&example("copy.fn"), Directory::new());
    assert_eq!((status, left), (2, Directory::new()));
}

#[test]
fn listed_files_close_once() {
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&example("resource-list.fn"), Directory::new());
    assert_eq!(status, 0);
    assert_eq!(left.keys().collect::<Vec<_>>(), ["a.tmp", "b.tmp"]);
}

#[test]
fn recursion_closes_files() {
    let ExitedAmongFiles {
        status,
        written,
        files: left,
    } = support::run_with_files(&example("batch.fn"), Directory::new());
    assert_eq!((status, written.as_str()), (2, "a.txt\nb.txt\n"));
    assert_eq!(left.keys().collect::<Vec<_>>(), ["a.txt", "b.txt"]);
}

#[test]
fn lent_file_outlives_call() {
    let text = "héllo wörld\n".as_bytes().to_vec();
    let files = [("input.txt".to_owned(), text.clone())].into();
    let ExitedAmongFiles {
        status,
        written,
        files: left,
    } = support::run_with_files(&example("trickle.fn"), files);
    assert_eq!((status, written.as_str()), (0, "trickled\n"));
    assert_eq!(left["output.txt"], text);
}

/// Three reads are each joined to the same list. No join may change that list
/// for the others.
#[test]
fn joins_reads_and_writes_pieces() {
    let files = [("input.txt".to_owned(), b"abcdefghijklmnop".to_vec())].into();
    let ExitedAmongFiles {
        status,
        written,
        files: left,
    } = support::run_with_files(&example("pieces.fn"), files);
    assert_eq!((status, written.as_str()), (0, "Ok({})\n"));
    assert_eq!(left["output.txt"], b"16abcdeabfghabijklmnop");
}

/// `main!` ends in the branch that never returns, so that branch has to close
/// the file.
#[test]
fn diverging_branch_closes_file() {
    let package = Package::new(
        "never-answers",
        "import faun.host {Host, OutputMode.*}

         main!(host) -> (
           opened = host.files.open_output!(\"a.txt\", Overwrite)
           opened is (
             Ok(file) then (
               args = host.args!()
               n = if args.size() > 1 then 3 else (
                 closed = file.close!()
                 host.exit!(2)
               )
               wrote = file.write!(\"never\".to_utf8())
               closed = file.close!()
               host.exit!(U8.wrap(n))
             )
             Error(_) then host.exit!(4)
           )
         )",
    );
    let ExitedAmongFiles {
        status,
        written,
        files: left,
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!((status, written.as_str()), (2, ""));
    assert_eq!(left["a.txt"], b"");
}

#[test]
fn if_closes_file_once() {
    let package = Package::new(
        "both-branches",
        "import faun.host {Host, Files, IoError, OutputMode.*}

         main!(host) -> (
           args = host.args!()
           ran = program!(host.files, args.size())
           host.exit!(if ran == Ok(1) then 0 else 1)
         )

         program! : (Files, Nat) => Result(Nat, IoError)
         program!(files, n) -> (
           file = files.open_output!(\"a.txt\", Overwrite)?
           closed = if n == 0 then file.close!() else file.close!()
           _ = closed?
           Ok(n)
         )",
    );
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!(status, 0);
    assert_eq!(left.keys().collect::<Vec<_>>(), ["a.txt"]);
}

/// An empty list contains no file, so the clause for `[]` closes nothing. In
/// `shut!`, the patterns cover every pair that contains a file, so the `else`
/// has nothing to close either.
#[test]
fn fileless_value_needs_no_close() {
    let package = Package::new(
        "nothing-held",
        "import faun.host {Host, OutputFile, IoError, OutputMode.*}

         main!(host) -> (
           opened = host.files.open_output!(\"a.txt\", Overwrite)
           other = host.files.open_output!(\"b.txt\", Overwrite)
           none = close_all!([])
           some = close_all!([other])
           args = host.args!()
           shut = shut!(opened, args.size() == 0)
           host.exit!(U8.wrap(none + some + shut))
         )

         close_all! : List(Result(OutputFile, IoError)) => Nat
         close_all!([]) -> 0
         close_all!([opened, *files]) -> (
           opened is Ok(file) else return close_all!(files)
           closed = file.close!()
           rest = close_all!(files)
           rest + 1
         )

         shut! : (Result(OutputFile, IoError), Bool) => Nat
         shut!(opened, quiet) -> (
           pair = (opened, quiet)
           pair is ((Error(_), _) | (_, True) | (_, False)) else return 9
           (result, _) = pair
           result is Ok(file) else return 7
           closed = file.close!()
           2
         )",
    );
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!(status, 3);
    assert_eq!(left.keys().collect::<Vec<_>>(), ["a.txt", "b.txt"]);
}

/// If an earlier arm or clause takes every `Ok(file)`, a later one can only get
/// an `Error`, which contains no file.
#[test]
fn value_past_the_files_needs_no_close() {
    let package = Package::new(
        "past-the-files",
        "import faun.host {Host, OutputFile, IoError, OutputMode.*}

         main!(host) -> (
           arms = host.files.open_output!(\"a.txt\", Overwrite) is (
             Ok(file) then shut!(True, Ok(file))
             _ then 9
           )
           clauses = shut!(False, host.files.open_output!(\"b.txt\", Overwrite))
           missing = host.files.open!(\"c.txt\") is (
             Ok(file) then (
               closed = file.close!()
               9
             )
             other then (if other is Ok(_) then 9 else 5)
           )
           host.exit!(U8.wrap(arms + clauses + missing + shut!(True, Error(Missing)) * 10))
         )

         shut! : (Bool, Result(OutputFile, IoError)) => Nat
         shut!(_, Ok(file)) -> (
           closed = file.close!()
           1
         )
         shut!(_, _) -> 3",
    );
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!(status, 37);
    assert_eq!(left.keys().collect::<Vec<_>>(), ["a.txt", "b.txt"]);
}

#[test]
fn consumes_record_fields() {
    let package = Package::new(
        "record-fields",
        "import faun.host {Host, OutputFile, IoError, OutputMode.*}

         main!(host) -> (
           a = host.files.open_output!(\"a.txt\", Overwrite)
           b = host.files.open_output!(\"b.txt\", Overwrite)
           pair = {a, b, count: 3}
           wrote = done!(pair.a)
           closed = done!(pair.b)
           host.exit!(U8.wrap(wrote + closed + pair.count))
         )

         done! : Result(OutputFile, IoError) => Nat
         done!(Ok(file)) -> (
           wrote = file.write!([104, 105])
           closed = file.close!()
           1
         )
         done!(Error(_)) -> 0",
    );
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!(status, 5);
    assert_eq!(left["a.txt"], b"hi");
    assert_eq!(left["b.txt"], b"hi");
}

/// `{current: next, *logs}` takes only the fields that it doesn't replace. So
/// the old `current` has to be closed first, and `errors` moves to the new
/// record.
#[test]
fn update_replaces_a_closed_file() {
    let package = Package::new(
        "replaced-file",
        "import faun.host {Files, OutputFile, OutputMode.*}

         Logs = {current: OutputFile, errors: OutputFile, count: Nat}

         rotated! : (Files, Logs) => Logs
         rotated!(files, logs) -> files.open_output!(\"b.txt\", Overwrite) is (
           Ok(next) then (
             _ = logs.current.close!()
             {current: next, count: logs.count + 1, *logs}
           )
           Error(_) then logs
         )

         main!(host) -> (
           host.files.open_output!(\"a.txt\", Overwrite) is Ok(current) else return host.exit!(1)
           host.files.open_output!(\"errors.txt\", Overwrite) is Ok(errors) else return (
             _ = current.close!()
             host.exit!(1)
           )
           logs = rotated!(host.files, {current, errors, count: 0})
           _ = logs.current.write!([104, 105])
           _ = logs.current.close!()
           _ = logs.errors.close!()
           host.exit!(U8.wrap(logs.count + 4))
         )",
    );
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!(status, 5);
    assert_eq!(left["a.txt"], b"");
    assert_eq!(left["b.txt"], b"hi");
}

/// A macOS window can be opened only on a Mac, but the program can be checked
/// on any machine.
#[test]
fn a_macos_window_is_closed_once() {
    let checked = |entry: &std::path::Path| {
        let ran = support::faun(&["check", "--target", "aarch64-macos"], entry, &[], b"");
        (ran.status, ran.stderr)
    };
    for (body, error) in [
        ("window.close!()", None),
        ("{}", Some("this `Window` is never closed")),
        (
            "(\n window.close!()\n window.close!()\n)",
            Some("this `Window` is already closed"),
        ),
    ] {
        let package = Package::new(
            "window",
            &format!(
                "main!(host) -> (
                   host.windows.open!(\"\", 1, 1) is (
                     Ok(window) then {body}
                     Error(_) then {{}}
                   )
                   host.exit!(0)
                 )"
            ),
        );
        let (status, stderr) = checked(&package.entry());
        assert_eq!(status == Some(0), error.is_none(), "{body}: {stderr}");
        assert!(error.is_none_or(|error| stderr.contains(error)), "{stderr}");
    }
}

#[test]
fn lends_fake_to_generic() {
    let package = Package::new(
        "logged",
        "import faun.host {Host, OutputFile, OutputMode.*}

         Logged : [Logged(OutputFile)].(
           write! : (Logged, List(U8)) => Result({}, [Lost])
           write!(Logged(file), bytes) -> (
             wrote = file.write!(bytes)
             wrote.set_error(Lost)
           )

           close! : Logged => Nat
           close!(Logged(file)) -> if file.close!() is Ok(_) then 0 else 1
         )

         say!(out, text) -> (
           out.write!(text.to_utf8())?
           Ok({})
         )

         main!(host) -> (
           opened = host.files.open_output!(\"log.txt\", Overwrite)
           if opened is Ok(file) then logging!(host, Logged(file)) else host.exit!(2)
         )

         logging! : (Host, Logged) => []
         logging!(host, log) -> (
           a = say!(log, \"one \")
           b = say!(host.stdout, \"two\")
           c = say!(log, \"three\")
           closed = log.close!()
           host.exit!(U8.wrap(closed))
         )",
    );
    let ExitedAmongFiles {
        status,
        written,
        files: left,
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!((status, written.as_str()), (0, "two"));
    assert_eq!(left["log.txt"], b"one three");
}

/// The target would read the name only up to the zero byte, and create a file
/// with the shorter name. So the name is rejected before the target gets it.
#[test]
fn rejects_zero_byte_name() {
    let package = Package::new(
        "nought-name",
        "import faun.host {Host, OutputFile, IoError, OutputMode.*}

         main!(host) -> (
           opened = host.files.open_output!(\"bad\\0name\", Overwrite)
           status = shut!(opened)
           host.exit!(U8.wrap(status))
         )

         shut! : Result(OutputFile, IoError) => Nat
         shut!(Ok(file)) -> (
           closed = file.close!()
           0
         )
         shut!(Error(Malformed)) -> 6
         shut!(Error(_)) -> 7",
    );
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!((status, left), (6, Directory::new()));
}

/// Writing several pieces to a pipe that nobody reads returns `BrokenPipe`, as
/// a single write does. `SIGPIPE` must not end the program.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn pieces_into_closed_pipe_return_broken_pipe() {
    let package = Package::new(
        "pieces-closed-pipe",
        "main!(host) -> (
           wrote = host.stdout.write_pieces!([\"one\".to_utf8(), \"two\".to_utf8()])
           host.exit!(if wrote == Error(BrokenPipe) then 0 else 1)
         )",
    );
    let image = package.entry().with_file_name("image");
    let built = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["build", "-o"])
        .arg(&image)
        .arg(package.entry())
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    // The reading end is closed before the program starts. Otherwise the
    // program could write to the pipe while it is still open.
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let status = Command::new(&image).stdout(writer).status().unwrap();
    assert_eq!(status.code(), Some(0));
}

/// If the function and `close!` both fail, the function's error is returned.
/// The resource is closed in every case.
#[test]
fn close_after_closes_whatever_was_returned() {
    let package = Package::new(
        "close-after",
        "import faun {close_after!}
         import faun.host {Stdout}

         Door : [Door(Stdout, Result({}, [Stuck]))].(
           close! : Door => Result({}, [Stuck])
           close!(Door(output, closing)) -> (
             _ = output.write!(\"closed \".to_utf8())
             closing
           )
         )

         main!(host) -> (
           good = close_after!(Door(host.stdout, Ok({})), |_| Ok(1))
           lost = close_after!(Door(host.stdout, Ok({})), |_| Error(Lost))
           stuck = close_after!(Door(host.stdout, Error(Stuck)), |_| Ok(1))
           both = close_after!(Door(host.stdout, Error(Stuck)), |_| Error(Lost))
           host.println!(\"${good} ${lost} ${stuck} ${both}\")
           host.exit!(0)
         )",
    );
    for target in support::MACHINES {
        let ran = support::faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            ran.stdout, "closed closed closed closed Ok(1) Error(Lost) Error(Stuck) Error(Lost)\n",
            "{target}: {}",
            ran.stderr
        );
    }
}

/// `ended!` keeps its file in every arm, one of which calls it again, so its
/// callers learn that they still have the file and that `end!` takes it.
#[test]
fn function_that_calls_itself_in_an_arm_lends() {
    let package = Package::new(
        "lent-by-recursion",
        "import faun.host {InputFile}

         main!(host) -> host.files.open!(\"a.txt\") is (
           Ok(file) then (
             size = end!(file)
             host.println!(\"${size}\")
             host.exit!(0)
           )
           Error(_) then host.exit!(1)
         )

         end! : InputFile => Nat
         end!(file) -> (
           size = ended!(file, 2)
           _ = file.close!()
           size
         )

         ended! : (InputFile, Nat) => Nat
         ended!(file, left) -> file.size!() is (
           Ok(size) if left == 0 then size
           Ok(_) then ended!(file, left - 1)
           Error(_) then 0
         )",
    );
    let files = Directory::from([("a.txt".to_owned(), b"four".to_vec())]);
    let ExitedAmongFiles {
        status, written, ..
    } = support::run_with_files(&package.entry(), files);
    assert_eq!((status, written.as_str()), (0, "4\n"));
}

/// `wait!` is a loop that only reads the file, so it borrows it. This also
/// holds where its two branches meet.
#[test]
fn close_after_closes_what_a_loop_reads() {
    let package = Package::new(
        "wait",
        "import faun {close_after!}
         import faun.host {Files, InputFile, IoError}

         wait! : InputFile => List(U8)
         wait!(file) -> (
           bytes = file.read_all!().ok_or([])
           if bytes.is_empty() then wait!(file) else bytes
         )

         read! : (Files, Str) => Result(List(U8), IoError)
         read!(files, path) ->
           close_after!(files.open!(path)?, |file| Ok(wait!(file)))

         main!(host) -> (
           size = read!(host.files, \"a.txt\").map(.size())
           host.print!(\"${size}\")
           host.exit!(0)
         )",
    );
    let files = [("a.txt".to_owned(), b"hello".to_vec())].into();
    let ExitedAmongFiles {
        status, written, ..
    } = support::run_with_files(&package.entry(), files);
    assert_eq!((status, written.as_str()), (0, "Ok(5)"));
}
