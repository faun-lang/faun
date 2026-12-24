//! A fold over lines read, run while they are read.

use crate::support::{Directory, Exited, MACHINES, Package, faun, run_with_files};
use faun_x86_64::X86_64_LINUX;

/// The names of the definitions left once `source` is optimized.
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

/// `main!` runs `body` on `read`, the lines of standard input.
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

/// Whether the lines read are still built as a list.
fn builds_the_lines(name: &str, source: &str) -> bool {
    definitions(name, source)
        .iter()
        .any(|name| name == "lines_after!")
}

/// A line that is not text and a read that fails each return their error,
/// whatever the steps before them made.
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

/// Only closing the file may come between reading it and the fold.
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

/// The fold may keep slices of the lines, which a later read must not
/// overwrite.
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

/// The number of lines is counted beside the fold, wherever it is read after.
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

/// A loop that writes between its reads: a step that never returned would
/// keep the next line from being written.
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

/// Which lines a program rejects is its own condition, which may be what
/// lets a step finish on the lines before.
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
