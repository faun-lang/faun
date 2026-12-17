//! Reading standard input through a reader or whole. Lines match
//! `Str.lines`, wherever the reads cut them.

use crate::support::{Exited, Package, run_counting_calls, run_file};

/// Each line, between `|`s, and then how many there were.
const LINES: &str = r#"import std.host {Host, Reader}

    main! : Host => []
    main!(host) -> (
      (_, read) = Reader.new(host.stdin()).fold_lines!([], |lines, line| lines.append(Str.from_utf8(line).ok_or("?")))
      read is Ok(lines) else return host.exit!(1)
      joined = lines.join("|")
      host.println!("|${joined}| ${lines.len()}")
      host.exit!(0)
    )"#;

/// What `Str.lines` makes of `text`, as `LINES` prints it.
fn expected(text: &str) -> String {
    let mut lines: Vec<&str> = text.split('\n').collect();
    if lines.last() == Some(&"") {
        lines.pop();
    }
    let lines: Vec<&str> = (0..lines.len())
        .map(|at| match lines[at].strip_suffix('\r') {
            Some(line) if at + 1 < lines.len() || text.ends_with('\n') => line,
            _ => lines[at],
        })
        .collect();
    format!("|{}| {}\n", lines.join("|"), lines.len())
}

#[test]
fn lines_match_str_lines() {
    let package = Package::new("reader-lines", LINES);
    let program = package.compile();
    for text in [
        "",
        "a",
        "a\n",
        "a\nb",
        "a\r\nb\r\n",
        "\n\n",
        "x\n\ny\r",
        "\r\n",
        "a\rb\n",
    ] {
        let Exited { status, written } = program.run(text.as_bytes());
        assert_eq!((status, written), (0, expected(text)), "{text:?}");
    }
}

/// Lines cut in two by a read of 64 KiB are joined, and no byte is lost.
#[test]
fn lines_span_reads() {
    let package = Package::new("reader-long-lines", LINES);
    let text: String = (0..3000)
        .flat_map(|n| ["ab".repeat(n % 97), "\n".to_owned()])
        .collect();
    assert!(text.len() > 3 * 65536);
    let Exited { status, written } = run_file(&package.entry(), text.as_bytes());
    assert_eq!((status, written), (0, expected(&text)));
}

#[test]
fn chunk_limit_only_bounds_new_reads() {
    let package = Package::new(
        "reader-chunk-limit",
        r#"import std.host {Reader}

        main! : Host => []
        main!(host) -> (
          (started, empty) = Reader.new(host.stdin()).next_chunk!(0)
          (after_version, version) = started.next_chunk!(2)
          (after_header, header) = after_version.next_line!()
          (after_body, body) = after_header.next_chunk!(2)
          (_, ended) = after_body.next_chunk!(2)
          valid = empty == Ok(Data([]))
            & version == Ok(Data("v1".to_utf8()))
            & header == Ok(Line("header".to_utf8()))
            & body == Ok(Data("payload".to_utf8()))
            & ended == Ok(End)
          host.exit!(if valid then 0 else 1)
        )"#,
    );
    let Exited { status, written } = run_file(&package.entry(), b"v1header\npayload");
    assert_eq!((status, written.as_str()), (0, ""));
}

/// Whole input from a file that says its size is read in two reads: one
/// for all of it and a byte more, and one that finds the end.
#[test]
fn whole_input_reads_twice() {
    let package = Package::new(
        "whole-input",
        "import std.host {Host}

         main! : Host => []
         main!(host) -> (
           read = host.stdin().read_to_end!()
           host.println!(\"${read.map_ok(|bytes| bytes.len())}\")
           host.exit!(0)
         )",
    );
    let input = vec![b'x'; 200_000];
    let called = run_counting_calls(&package.entry(), &input);
    assert_eq!(
        (called.status, called.written.as_str()),
        (0, "Ok(200000)\n")
    );
    assert_eq!(called.calls_to("read!"), 2);
}
