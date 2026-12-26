//! Tests that a fold over lines of input runs while the lines are read.

use crate::support::{Directory, Exited, MACHINES, Package, faun, run_with_files};
use faun_x86_64::X86_64_LINUX;

/// Returns the names of the definitions that are left after `source` is
/// optimized.
fn definitions(name: &str, source: &str) -> Vec<String> {
    let package = Package::new(name, source);
    let platform = faun_driver::platform(&X86_64_LINUX);
    let program = faun_frontend::lower_to_barb(&package.entry(), &platform).unwrap();
    let optimized = faun_driver::optimize(program, &X86_64_LINUX);
    let program = optimized.program();
    program
        .function_ids()
        .map(|id| program.name(program.function(id).name).to_owned())
        .collect()
}

/// Returns a program whose `main!` runs `body`. In `body`, `read` is the lines
/// of standard input.
fn reading(body: &str) -> String {
    format!(
        r"
main!(host) -> (
  read = host.stdin.read_lines!()
  {body}
  host.exit!(0)
)
"
    )
}

fn builds_the_lines(name: &str, source: &str) -> bool {
    definitions(name, source)
        .iter()
        .any(|name| name == "lines_after!")
}

/// A line that isn't text, or a read that fails, returns its error even if the
/// fold has already run for earlier lines.
#[test]
fn folds_lines_as_they_are_read() {
    let source = reading(
        r#"host.println!("${read.map(|lines| lines.fold(1, |sum, line| (sum * 7 + line.size()) % 9973))}")"#,
    );
    assert!(!builds_the_lines("carried-lines", &source));
    let program = Package::new("carried-lines", &source).compile();
    for (input, expected) in [
        (&b""[..], "Ok(1)\n"),
        (b"\n", "Ok(7)\n"),
        (b"ab\nc\n", "Ok(64)\n"),
        (b"ab\nc", "Ok(64)\n"),
        (b"ab\nc\n\xff\nd\n", "Error(NotUtf8)\n"),
    ] {
        let Exited { status, written } = program.run(input);
        assert_eq!((status, &*written), (0, expected), "{input:?}");
    }
    let Exited { status, written } = program.failing_reads(b"ab\nc\n", 5);
    assert_eq!((status, &*written), (0, "Error(Other(5))\n"));
}

/// The first bad number can hold a slice of an earlier read. Later lines must
/// still be read and checked for UTF-8, even after the fold has stopped.
#[test]
fn keeps_the_first_parse_error_unless_reading_fails() {
    let source = reading(
        r#"parsed = read.map(|lines| lines.try_map(|line| Nat.from_str(line).map_error(|_| line)))
  host.println!("${parsed}")"#,
    );
    assert!(!builds_the_lines("carried-parse", &source));
    let program = Package::new("carried-parse", &source).compile();
    for (input, expected) in [
        (&b""[..], "Ok(Ok([]))\n"),
        (b"10\n20", "Ok(Ok([10, 20]))\n"),
        (b"1\nbad\nnext\n", "Ok(Error(\"bad\"))\n"),
        (b"bad\n2\n\xff", "Error(NotUtf8)\n"),
    ] {
        let Exited { status, written } = program.run(input);
        assert_eq!((status, &*written), (0, expected), "{input:?}");
    }
    let long = format!("bad\n{}last\n", "3\n".repeat(100_000));
    assert_eq!(program.run(long.as_bytes()).written, "Ok(Error(\"bad\"))\n");
    let Exited { status, written } = program.failing_reads(b"bad\n2\n", 5);
    assert_eq!((status, &*written), (0, "Error(Other(5))\n"));
}

#[test]
fn finishes_reading_after_a_match() {
    let source = reading(
        r#"found = read.map(|lines| lines.any(|line| line == "stop"))
  host.println!("${found}")"#,
    );
    assert!(!builds_the_lines("carried-any", &source));
    let program = Package::new("carried-any", &source).compile();
    assert_eq!(program.run(b"another\n").written, "Ok(False)\n");
    assert_eq!(program.run(b"stop\nmore").written, "Ok(True)\n");
    assert_eq!(program.run(b"stop\n\xff").written, "Error(NotUtf8)\n");
}

/// The file may be closed between the read and the fold. Nothing else may come
/// between them.
#[test]
fn folds_the_lines_of_a_file_it_closes() {
    let source = r#"
main!(host) -> (
  sum = total!(host)
  host.println!("${sum}")
  host.exit!(0)
)

total! : Host => Result(Nat, [Unopened, Unread])
total!(host) -> (
  file = host.files.open!("lines").map_error(|_| Unopened)?
  read = file.read_lines!()
  _ = file.close!()
  Ok(read.map_error(|_| Unread)?.fold(0, |sum, line| sum + line.size()))
)
"#;
    let source = format!("import faun.host {{Host}}\n{source}");
    assert!(!builds_the_lines("carried-file", &source));
    let package = Package::new("carried-file", &source);
    let files = Directory::from([("lines".to_owned(), b"ab\nc\n".to_vec())]);
    let ran = run_with_files(&package.entry(), files);
    assert_eq!((ran.status, &*ran.written), (0, "Ok(3)\n"));
}

/// The fold may keep slices of the lines, so a later read must not overwrite
/// them.
#[test]
fn keeps_slices_of_the_lines() {
    let source = reading(
        r#"slices = read.map(|lines| lines.fold([], |kept, line| if line.size() % 3 == 0 then kept.append(line.drop_prefix("l")) else kept).join("|"))
  host.println!("${slices}")"#,
    );
    assert!(!builds_the_lines("carried-slices", &source));
    let program = Package::new("carried-slices", &source).compile();
    let lines: Vec<_> = (0..20000).map(|at| format!("line{at}")).collect();
    let kept: Vec<_> = lines
        .iter()
        .filter(|line| line.len() % 3 == 0)
        .map(|line| &line[1..])
        .collect();
    let Exited { written, .. } = program.run(lines.join("\n").as_bytes());
    assert_eq!(written, format!("Ok(\"{}\")\n", kept.join("|")));
}

/// The lines are counted during the fold, so `lines.size()` can be read
/// anywhere after it.
#[test]
fn counts_the_lines_it_folds() {
    let source = reading(
        r#"read is (
    Ok(lines) then (
      total = lines.fold(0, |sum, line| sum + line.size())
      if total > 3 then host.println!("${total} in ${lines.size()}") else host.println!("${lines.size()}")
    )
    Error(_) then host.println!("unread")
  )"#,
    );
    assert!(!builds_the_lines("carried-count", &source));
    let program = Package::new("carried-count", &source).compile();
    for (input, expected) in [
        (&b""[..], "0\n"),
        (b"\n\n", "2\n"),
        (b"ab\nc\nd", "4 in 3\n"),
        (b"ab\nc\nd\n\xff", "unread\n"),
    ] {
        let Exited { status, written } = program.run(input);
        assert_eq!((status, &*written), (0, expected), "{input:?}");
    }
    let package = Package::new("carried-everywhere", &source);
    for target in MACHINES {
        let ran = faun(
            &["run", "--target", target],
            &package.entry(),
            &[],
            b"ab\nc\nd",
        );
        assert_eq!(
            (ran.status, &*ran.stdout),
            (Some(0), "4 in 3\n"),
            "{target}"
        );
    }
}

#[test]
fn keeps_lines_with_another_use() {
    for (name, body) in [
        (
            "carried-lines-twice",
            r#"sum = read.map(|lines| lines.fold(0, |sum, line| sum + line.size()) + lines.get(1).ok_or("").size())
  host.println!("${sum}")"#,
        ),
        (
            "carried-count-after-parse",
            r#"both = read.map(|lines| (lines.try_map(Nat.from_str), lines.size()))
  host.println!("${both}")"#,
        ),
        (
            "carried-lines-sized-first",
            r#"host.println!("${read.map(|lines| lines.fold(lines.size(), |sum, line| sum * 3 + line.size()))}")"#,
        ),
        (
            "carried-lines-guarded",
            r#"count = host.args!().size()
  host.println!("${read.map(|lines| if count > 3 then lines.fold(0, |sum, line| sum + line.size()) else 0)}")"#,
        ),
        (
            "carried-lines-past-output",
            r#"host.println!("read")
  host.println!("${read.map(|lines| lines.fold(0, |sum, line| sum + line.size()))}")"#,
        ),
        (
            "carried-lines-printed",
            r"read.ok_or([]).each!(|line| host.println!(line))",
        ),
    ] {
        assert!(builds_the_lines(name, &reading(body)), "{name}");
    }
}

/// `asked!` prints before each read. If the fold ran during the reads, a step
/// that never returned would keep the next line from being printed.
#[test]
fn keeps_a_list_read_beside_output() {
    let source = r#"
import faun.host {Host, Reader, Stdin}

asked! : (Host, Reader(Stdin), List(Nat)) => Result(List(Nat), [Unread])
asked!(host, reader, sizes) -> (
  host.println!("next")
  (rest, line) = reader.next_line!()
  line.map_error(|_| Unread)? is (
    End then Ok(sizes)
    Line(bytes) then asked!(host, rest, sizes.append(bytes.size()))
  )
)

main!(host) -> (
  sizes = asked!(host, Reader.new(host.stdin), [])
  host.println!("${sizes.map(|all| all.fold(0, |sum, size| sum + size))}")
  host.exit!(0)
)
"#;
    let names = definitions("carried-asked", source);
    assert!(names.iter().any(|name| name == "asked!"), "{names:?}");
}

/// The program decides for itself which input to reject.
///
/// A step may finish only on input that passes that check, so running steps
/// during the reads could hang where the program should return an error.
#[test]
fn keeps_a_list_the_program_checks() {
    let source = r#"
import faun.host {Stdin}

digits! : (Stdin, List(U8)) => Result(List(U8), [NotADigit, Unread])
digits!(input, digits) -> input.read_some!(1) is (
  Ok(Data([byte, *_])) then (
    if byte < '0' return Error(NotADigit)
    digits!(input, digits.append(byte))
  )
  Ok(_) then Ok(digits)
  Error(_) then Error(Unread)
)

main!(host) -> (
  digits = digits!(host.stdin, [])
  host.println!("${digits.map(|all| all.fold(1, |sum, digit| (sum * 7 + digit.to_nat()) % 9973))}")
  host.exit!(0)
)
"#;
    let names = definitions("carried-digits", source);
    assert!(names.iter().any(|name| name == "digits!"), "{names:?}");
}
