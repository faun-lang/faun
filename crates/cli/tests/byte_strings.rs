//! Lists of bytes reach the target's routines a byte to an element, on every
//! target, whatever Barb's ranges say of their elements. A rotation is one
//! whose ranges are wider than a byte: its result is the sum of two parts,
//! each bounded alone.
mod support;

use support::{MACHINES, Package, Ran, faun};

/// The fuzzer's program, as its shrinker left it: a list of rotated bytes
/// under a condition, beside the arguments that `stop` would report.
const FOUND: &str = r#"
    import std {Succ}

    Fault = [Bad, Worse(Nat)]

    main!(host) -> (
      n = Nat.from_str(host.args.get(1).ok_or("7")).ok_or(7)
      v125 = List.repeat(False, 0).is_empty()
      v140 = (
        b143 = U8.wrap(2)
        b143.rotate_right(n)
      )
      v157 = v140
      v158 = (
        b163 = (if v125 then List.range(n).map(|x164| v157) else List.repeat(U8.wrap(0), 0)).contains(U8.wrap(0))
        List.repeat(List.repeat(U32.wrap(0), 0), 0).find(|x166| b163).ok_or(List.repeat(U32.wrap(0), 0))
      )
      p4 = v158
      host.println!("${p4}")
      host.exit!(0)
    )
"#;

/// Every way a list of bytes is made, each written, opened as a path and read
/// into, beside rotated bytes: one rotated byte, a list built at run time from
/// one, a list that holds none, an empty list, a known list, a view, and what
/// a read filled.
const EVERY_LIST: &str = r#"
    import std.host {File, Mode.*}

    main!(host) -> (
      n = host.args.len()
      turned = U8.wrap(65).rotate_left(n * 8)
      built = List.range(n + 2).map(|i| turned + U8.wrap(i))
      plain = List.range(n + 2).map(|i| U8.wrap(i + 97))
      empty = if n > 50 then [turned] else []
      fixed = if n > 50 then [turned] else [66, 67]
      read = host.stdin.read_to_end!() is (
        Ok(bytes) then bytes
        Err(_) then []
      )
      name = Str.from_utf8(built.append(turned)).ok_or("none")
      opened = host.files.open!(name, Read) is (
        Ok(file) then closed!(file)
        Err(_) then "absent"
      )
      _ = host.stdout.write!([turned, 10])
      _ = host.stdout.write!(built.append(10))
      _ = host.stdout.write!(plain.append(10))
      _ = host.stdout.write!(empty.append(10))
      _ = host.stdout.write!(fixed.append(10))
      _ = host.stdout.write!(built.drop(1).take(2).append(10))
      _ = host.stdout.write!(read.concat(built).append(10))
      host.println!("${name} ${opened}")
      host.exit!(0)
    )

    closed! : File => Str
    closed!(file) -> (
      _ = file.close!()
      "opened"
    )
"#;

/// What a read filled, beside rotated bytes, with no routine reading bytes, so
/// only the exit status says which byte was read.
const READ_ONLY: &str = r"
    main!(host) -> (
      n = host.argument_count
      turned = U8.wrap(2).rotate_right(n)
      appended = if n > 5 then List.range(n).map(|_| turned) else []
      read = host.stdin.read_to_end!() is (
        Ok(bytes) then bytes.concat(appended)
        Err(_) then appended
      )
      host.exit!(read.get(1).ok_or(U8.wrap(99)))
    )
";

fn runs_everywhere(name: &str, source: &str, input: &[u8], expected: &str) {
    let package = Package::new(name, source);
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], input);
        assert_eq!(status, Some(0), "{target}: {stderr}");
        assert_eq!(stdout, expected, "{target}");
    }
}

#[test]
fn found_rotated_bytes_beside_arguments_build_everywhere() {
    runs_everywhere("rotated-bytes-found", FOUND, b"", "[]\n");
}

#[test]
fn every_list_of_bytes_reaches_the_target_beside_rotated_bytes() {
    runs_everywhere(
        "rotated-bytes-every-list",
        EVERY_LIST,
        b"xy",
        "A\nABC\nabc\n\nBC\nBC\nxyABC\nABCA absent\n",
    );
}

#[test]
fn read_bytes_beside_rotated_bytes_are_bytes_everywhere() {
    let package = Package::new("rotated-bytes-read", READ_ONLY);
    for target in MACHINES {
        let Ran { status, stderr, .. } =
            faun(&["run", "--target", target], &package.entry(), &[], b"AB");
        assert_eq!(status, Some(66), "{target}: {stderr}");
    }
}
