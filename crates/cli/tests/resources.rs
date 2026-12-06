//! Resources, which a program consumes exactly once: an open file is closed,
//! or returned to whoever closes it, on every path through a function. What
//! each function does with a file it is passed is inferred from its body.

mod support;

use std::path::PathBuf;

use support::{Directory, ExitedAmongFiles, Package};

fn example(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../frontend/examples/files")
        .join(name)
}

/// A file that is not there is `NotFound`.
#[test]
fn copy_reads_one_file_into_another() {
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
fn files_travel_in_lists_and_are_each_closed_once() {
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&example("resource-list.fn"), Directory::new());
    assert_eq!(status, 0);
    assert_eq!(left.keys().collect::<Vec<_>>(), ["a.tmp", "b.tmp"]);
}

/// A name that does not open is passed over.
#[test]
fn files_opened_by_one_recursion_are_closed_by_another() {
    let ExitedAmongFiles {
        status,
        written,
        files: left,
    } = support::run_with_files(&example("batch.fn"), Directory::new());
    assert_eq!((status, written.as_str()), (2, "a.txt\nb.txt\n"));
    assert_eq!(left.keys().collect::<Vec<_>>(), ["a.txt", "b.txt"]);
}

#[test]
fn a_lent_file_may_be_held_where_a_function_leaves() {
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

/// A branch that never returns is a path by which `main!` ends, so it
/// closes the file it holds there.
#[test]
fn a_branch_that_never_answers_closes_what_it_holds() {
    let package = Package::new(
        "never-answers",
        "import std.host {Host, Mode.*}

         main! : Host -> []
         main!(host) -> (
           opened = host.files.open!(\"a.txt\", Overwrite)
           opened is (
             Ok(file) then (
               n = if host.args.len() > 1 then 3 else (
                 closed = file.close!()
                 host.exit!(2)
               )
               wrote = file.write_all!(\"never\".to_utf8())
               closed = file.close!()
               host.exit!(U8.of_nat(n))
             )
             Err(_) then host.exit!(4)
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
fn a_file_closed_in_both_branches_of_an_if_is_closed_once() {
    let package = Package::new(
        "both-branches",
        "import std.host {Host, Files, IoError, Mode.*}

         main! : Host -> []
         main!(host) -> (
           ran = program!(host.files, host.args.len())
           host.exit!(if ran == Ok(1) then 0 else 1)
         )

         program! : (Files, Nat) -> Result(Nat, IoError)
         program!(files, n) -> (
           file = files.open!(\"a.txt\", Overwrite)?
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

/// An empty list contains no file, and neither does a pair whose rows cover
/// every value but those containing no file.
#[test]
fn a_test_showing_a_value_holds_no_file_leaves_nothing_to_close() {
    let package = Package::new(
        "nothing-held",
        "import std.host {Host, File, IoError, Mode.*}

         main! : Host -> []
         main!(host) -> (
           opened = host.files.open!(\"a.txt\", Overwrite)
           other = host.files.open!(\"b.txt\", Overwrite)
           none = close_all!([])
           some = close_all!([other])
           shut = shut!(opened, host.args.len() == 0)
           host.exit!(U8.of_nat(none + some + shut))
         )

         close_all! : List(Result(File, IoError)) -> Nat
         close_all!([]) -> 0
         close_all!([opened, *files]) -> (
           opened is Ok(file) else return close_all!(files)
           closed = file.close!()
           rest = close_all!(files)
           rest + 1
         )

         shut! : (Result(File, IoError), Bool) -> Nat
         shut!(opened, quiet) -> (
           pair = (opened, quiet)
           pair is ((Err(_), _) | (_, True) | (_, False)) else return 9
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

#[test]
fn files_in_a_record_are_used_up_field_by_field() {
    let package = Package::new(
        "record-fields",
        "import std.host {Host, File, IoError, Mode.*}

         main! : Host -> []
         main!(host) -> (
           a = host.files.open!(\"a.txt\", Overwrite)
           b = host.files.open!(\"b.txt\", Overwrite)
           pair = {a, b, count: 3}
           wrote = done!(pair.a)
           closed = done!(pair.b)
           host.exit!(U8.of_nat(wrote + closed + pair.count))
         )

         done! : Result(File, IoError) -> Nat
         done!(Ok(file)) -> (
           wrote = file.write_all!([104, 105])
           closed = file.close!()
           1
         )
         done!(Err(_)) -> 0",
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

#[test]
fn a_fake_holding_a_file_is_lent_to_a_generic_helper() {
    let package = Package::new(
        "logged",
        "import std.host {Host, File, Mode.*}

         Logged : [Logged(File)].(
           write_all! : (Logged, List(U8)) -> Result(Nat, [Lost])
           write_all!(Logged(file), bytes) -> (
             wrote = file.write_all!(bytes)
             if wrote is Ok(n) then Ok(n) else Err(Lost)
           )

           close! : Logged -> Nat
           close!(Logged(file)) -> (
             closed = file.close!()
             if closed is Ok(_) then 0 else 1
           )
         )

         say!(out, text) -> (
           wrote = out.write_all!(text.to_utf8())
           n = wrote?
           Ok(n)
         )

         main! : Host -> []
         main!(host) -> (
           opened = host.files.open!(\"log.txt\", Overwrite)
           if opened is Ok(file) then logging!(host, Logged(file)) else host.exit!(2)
         )

         logging!(host, log) -> (
           a = say!(log, \"one \")
           b = say!(host.stdout, \"two\")
           c = say!(log, \"three\")
           closed = log.close!()
           host.exit!(U8.of_nat(closed))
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

/// The name is rejected before the target sees it, since the target would
/// read it as ending at the zero byte, so no file named by its front is
/// created.
#[test]
fn a_name_holding_a_nought_byte_is_refused() {
    let package = Package::new(
        "nought-name",
        "import std.host {Host, File, IoError, Mode.*}

         main! : Host -> []
         main!(host) -> (
           opened = host.files.open!(\"bad\\0name\", Overwrite)
           status = shut!(opened)
           host.exit!(U8.of_nat(status))
         )

         shut! : Result(File, IoError) -> Nat
         shut!(Ok(file)) -> (
           closed = file.close!()
           0
         )
         shut!(Err(Other(_))) -> 6
         shut!(Err(_)) -> 7",
    );
    let ExitedAmongFiles {
        status,
        files: left,
        ..
    } = support::run_with_files(&package.entry(), Directory::new());
    assert_eq!((status, left), (6, Directory::new()));
}
