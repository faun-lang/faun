//! Tests reading standard input through a reader and all at once. The lines
//! must match `Str.lines`, even when a read ends in the middle of a line.

use crate::support::{
    Exited, MACHINES, Package, faun, run_counting_calls, run_file, runs_with_baseline,
};

/// Prints each line between `|`s, then the number of lines.
const LINES: &str = r#"import faun.host {Host, Reader}

    main!(host) -> (
      (_, read) = Reader.new(host.stdin).fold_lines!([], |lines, line| lines.append(Str.from_utf8(line).ok_or("?")))
      read is Ok(lines) else return host.exit!(1)
      joined = lines.join("|")
      host.println!("|${joined}| ${lines.size()}")
      host.exit!(0)
    )"#;

/// Returns what `LINES` should print for `text`, by the rules of `Str.lines`.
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

/// A read returns at most 64 KiB, which can cut a line in two. The parts must
/// be joined without losing a byte.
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
        r#"import faun.host {Reader}

        main!(host) -> (
          (started, empty) = Reader.new(host.stdin).next_chunk!(0)
          (after_version, version) = started.next_chunk!(2)
          (after_header, header) = after_version.next_line!()
          (after_body, body) = after_header.next_chunk!(2)
          (_, ended) = after_body.next_chunk!(2)
          valid = empty == Ok(Data([])) &
            version == Ok(Data("v1".to_utf8())) &
            header == Ok(Line("header".to_utf8())) &
            body == Ok(Data("payload".to_utf8())) &
            ended == Ok(End)
          host.exit!(if valid then 0 else 1)
        )"#,
    );
    let Exited { status, written } = run_file(&package.entry(), b"v1header\npayload");
    assert_eq!((status, written.as_str()), (0, ""));
}

/// `read_line!` must read nothing past the end of the line, so that any other
/// kind of read can follow it.
#[test]
fn line_read_leaves_the_rest_to_any_read() {
    let package = Package::new(
        "read-line-then-others",
        r#"import faun.host {Reader}

        main!(host) -> (
          first = host.stdin.read_line!()
          (reader, second) = Reader.new(host.stdin).next_chunk!(4)
          (_, unread) = reader.to_parts()
          third = host.stdin.read_line!()
          rest = host.stdin.read_text!()
          ended = host.stdin.read_line!()
          host.println!("${first} ${second} ${unread}")
          host.println!("${third} ${rest} ${ended}")
          host.exit!(0)
        )"#,
    );
    let Exited { status, written } = run_file(
        &package.entry(),
        "é\r\n1\n2\nthree\nfour\n\nfive".as_bytes(),
    );
    assert_eq!(
        (status, written.as_str()),
        (
            0,
            "Ok(Line(\"é\")) Ok(Data([49, 10, 50, 10])) []\n\
             Ok(Line(\"three\")) Ok(\"four\\n\\nfive\") Ok(End)\n"
        )
    );
}

/// Lines end where `Str.lines` ends them. After a line that isn't valid text,
/// reading continues with the next.
#[test]
fn lines_read_one_at_a_time_on_every_machine() {
    let package = Package::new(
        "read-line",
        r#"import faun.host {Host}

        main!(host) -> (
          show_each!(host)
          host.exit!(0)
        )

        show_each! : Host => {}
        show_each!(host) -> host.stdin.read_line!() is (
          Ok(Line(line)) then (
            host.print!("|${line}")
            show_each!(host)
          )
          Error(NotUtf8) then (
            host.print!("|?")
            show_each!(host)
          )
          _ then host.println!("|")
        )"#,
    );
    let cases: [(&[u8], &str); 6] = [
        (b"", "|\n"),
        (b"a", "|a|\n"),
        (b"a\r\nb\n", "|a|b|\n"),
        (b"\n\r\n\n", "||||\n"),
        (b"a\rb\nc\r", "|a\rb|c\r|\n"),
        (b"a\n\xff\nb\n\xc3", "|a|?|b|?|\n"),
    ];
    for run in runs_with_baseline(&MACHINES) {
        for (input, expected) in cases {
            let ran = faun(&run, &package.entry(), &[], input);
            assert_eq!(
                (ran.status, ran.stdout.as_str()),
                (Some(0), expected),
                "{run:?} {input:?}: {}",
                ran.stderr
            );
        }
    }
}

/// When the input is a file of known size, one read asks for all of it and one
/// more byte. The second read finds the end.
#[test]
fn whole_input_reads_twice() {
    let package = Package::new(
        "whole-input",
        "main!(host) -> (
           read = host.stdin.read_all!()
           host.println!(\"${read.map(|bytes| bytes.size())}\")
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

/// A read is stored directly after the list it is joined to. Another list may
/// still use that list, so `start` must keep its value through three reads
/// joined to it.
#[test]
fn a_read_joined_to_a_list_leaves_the_list_as_it_was() {
    let package = Package::new(
        "reader-shared",
        "import faun.host {Stdin}

         step! : (Stdin, List(U8)) => (List(U8), List(U8), List(U8))
         step!(input, bytes) -> input.read_some!(4) is (
           Ok(Data(chunk)) then (bytes, chunk, bytes.concat(chunk))
           _ then (bytes, [], bytes)
         )

         main!(host) -> (
           (_, _, start) = step!(host.stdin, \"xy\".to_utf8())
           (a, b, c) = step!(host.stdin, start)
           (d, e, f) = step!(host.stdin, start)
           (g, h, i) = step!(host.stdin, start)
           shown = [a, b, c, d, e, f, g, h, i].map(|part| Str.from_utf8(part).ok_or(\"?\"))
           host.println!(shown.join(\"|\"))
           host.exit!(0)
         )",
    );
    let called = run_counting_calls(&package.entry(), b"0123456789abc");
    assert_eq!(
        (called.status, called.written.as_str()),
        (
            0,
            "xy0123|4567|xy01234567|xy0123|89ab|xy012389ab|xy0123|c|xy0123c\n"
        )
    );
}
