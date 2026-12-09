//! A writer of taken standard output: what it writes, how many calls that
//! takes, and what a program learns when the writes fail.
mod support;

use support::{Exited, Package, run_counting_calls, run_with_failing_writes};

/// The numbers below a count, a line each, through a writer.
const NUMBERS: &str = r#"import std.host {Host, Output, Writer}

    numbers! : (Writer(Output), Nat, Nat) => Writer(Output)
    numbers!(out, n, count) if n >= count then out
    numbers!(out, n, count) -> (
      (next, _) = out.write!("${n}\n".to_utf8())
      numbers!(next, n + 1, count)
    )

    main! : Host => []
    main!(host) -> (
      host.stdout.take!() is Ok(output) else return host.exit!(2)
      out = numbers!(Writer.new(output), 0, 20000)
      closed = out.close!()
      host.exit!(if closed.is_ok() then 0 else 1)
    )"#;

#[test]
fn writer_writes_every_line_in_few_calls() {
    let package = Package::new("writer-numbers", NUMBERS);
    let called = run_counting_calls(&package.entry(), b"");
    let expected: String = (0..20000)
        .flat_map(|n| [n.to_string(), "\n".to_owned()])
        .collect();
    assert_eq!(
        (called.status, called.written.as_str()),
        (0, expected.as_str())
    );
    // 108,890 bytes in writes of 64 KiB.
    assert_eq!(called.calls_to("write_pieces!"), 2);
    assert_eq!(called.calls_to("write!"), 0);
}

/// A failed write is returned, and the program that asks sees it.
#[test]
fn writer_reports_failed_writes() {
    let package = Package::new("writer-full", NUMBERS);
    let Exited { status, written } = run_with_failing_writes(&package.entry(), b"", Some(28));
    assert_eq!((status, written.as_str()), (1, ""));
}

/// A print that fails ends the program with status one, and one into a pipe
/// nobody reads does so quietly.
#[test]
fn failed_print_ends_program() {
    let package = Package::new(
        "print-full",
        "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           host.println!(\"hi\")
           host.exit!(0)
         )",
    );
    for errno in [28, 32] {
        let Exited { status, written } =
            run_with_failing_writes(&package.entry(), b"", Some(errno));
        assert_eq!((status, written.as_str()), (1, ""), "errno {errno}");
    }
    let Exited { status, written } = run_with_failing_writes(&package.entry(), b"", None);
    assert_eq!((status, written.as_str()), (0, "hi\n"));
}
