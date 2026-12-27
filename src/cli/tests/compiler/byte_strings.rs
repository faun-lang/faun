//! Tests that a list of bytes is stored one byte per element when it is passed
//! to a target's routines, whatever ranges Barb computes for the elements.
//!
//! A rotated byte is a good test. Its result is a sum of two parts that are
//! bounded separately, so its range is wider than a byte.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{Executable, MACHINES, Package, Ran, faun};
use faun_machine::ir::block::Match;

/// A program found by the fuzzer, after shrinking. It has a list of rotated
/// bytes under a condition, beside the arguments that `stop` would report.
const FOUND: &str = r#"
    import faun {Succ}

    Fault = [Bad, Worse(Nat)]

    main!(host) -> (
      args = host.args!()
      n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)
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

/// Makes a list of bytes in every way: one rotated byte, a list built from it
/// at run time, a list without rotated bytes, an empty list, a constant list, a
/// view, and the result of a read.
///
/// The program writes each list to standard output beside rotated bytes. It
/// also opens a file whose name is made of rotated bytes.
const EVERY_LIST: &str = r#"
    import faun.host {InputFile}

    main!(host) -> (
      args = host.args!()
      n = args.size()
      turned = U8.wrap(65).rotate_left(n * 8)
      built = List.range(n + 2).map(|i| turned + U8.wrap(i))
      plain = List.range(n + 2).map(|i| U8.wrap(i + 97))
      empty = if n > 50 then [turned] else []
      fixed = if n > 50 then [turned] else [66, 67]
      read = host.stdin.read_all!() is (
        Ok(bytes) then bytes
        Error(_) then []
      )
      name = Str.from_utf8(built.append(turned)).ok_or("none")
      opened = host.files.open!(name) is (
        Ok(file) then closed!(file)
        Error(_) then "absent"
      )
      _ = host.stdout.write_some!([turned, 10])
      _ = host.stdout.write_some!(built.append(10))
      _ = host.stdout.write_some!(plain.append(10))
      _ = host.stdout.write_some!(empty.append(10))
      _ = host.stdout.write_some!(fixed.append(10))
      _ = host.stdout.write_some!(built.drop(1).keep(2).append(10))
      _ = host.stdout.write_some!(read.concat(built).append(10))
      host.println!("${name} ${opened}")
      host.exit!(0)
    )

    closed! : InputFile => Str
    closed!(file) -> (
      _ = file.close!()
      "opened"
    )
"#;

/// Reads bytes into a list beside rotated bytes. No routine reads the list, so
/// only the exit status shows which byte was read.
const READ_ONLY: &str = r"
    main!(host) -> (
      args = host.args!()
      n = args.size()
      turned = U8.wrap(2).rotate_right(n)
      appended = if n > 5 then List.range(n).map(|_| turned) else []
      read = host.stdin.read_all!() is (
        Ok(bytes) then bytes.concat(appended)
        Error(_) then appended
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

#[test]
fn skips_ascii_validation_only_when_every_byte_fits() {
    let source = r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          letters = List.range(input.stdin.size()).map(|n| U8.wrap(97 + n % 26))
          bytes = letters.append(U8.wrap(127))
          text = Str.from_ascii(bytes).ok_or("")
          score = bytes.fold(0, |sum, x| sum + (if x < 97 then 200 if x < 128 then 1 else 300))
          "${text.size()} ${score}"
        )
        main!(host) -> host.run_stdin!(app)
    "#;
    for (byte, expected, checked) in [
        ("127", "41 41", false),
        ("128", "0 340", true),
        ("0", "41 240", false),
    ] {
        let source = source.replace("127", byte);
        let package = Package::new("element-bounds", &source);
        let result = crate::support::run_counting_calls(&package.entry(), &[0; 40]);
        assert_eq!(result.status, 0);
        assert_eq!(result.written.trim_end(), expected);
        assert_eq!(
            Emitted::of(Stage::Claims, &source).count(Pattern::Find(Match::Above)),
            usize::from(checked)
        );
    }
}

#[test]
fn a_shared_validator_still_checks_unknown_input() {
    let source = r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          letters = List.range(input.stdin.size()).map(|n| U8.wrap(97 + n % 26))
          text = Str.from_ascii(letters).ok_or("")
          other = Str.from_ascii(input.stdin).ok_or("")
          "${text.size()} ${other.size()}"
        )
        main!(host) -> host.run_stdin!(app)
    "#;
    assert_eq!(
        Emitted::of(Stage::Claims, source).count(Pattern::Find(Match::Above)),
        1
    );
    let package = Package::new("shared-validator", source);
    for (byte, expected) in [(127, "40 40"), (128, "40 0")] {
        let result = crate::support::run_counting_calls(&package.entry(), &[byte; 40]);
        assert_eq!(result.status, 0);
        assert_eq!(result.written.trim_end(), expected);
        assert_eq!(result.calls_to("List.all"), 0);
    }
}

#[test]
fn only_unit_steps_can_skip_to_the_first_matching_byte() {
    let source = r#"
        index : (List(U8), Nat) -> Nat
        index([], at) -> at
        index(['!', *_], at) -> at
        index([_, *rest], at) -> index(rest, at + 1)
        main!(host) -> (
          text = host.stdin.read_all!()
          host.println!("${index(text.ok_or([]), 7)}")
          host.exit!(0)
        )
    "#;
    for step in [1, 2] {
        let source = source.replace("at + 1", &format!("at + {step}"));
        let emitted = Emitted::of(Stage::Claims, &source);
        assert_eq!(
            emitted.count(Pattern::Find(Match::Equal)),
            usize::from(step == 1)
        );
        let program = Package::new("search", &source).compile();
        for n in [0, 1, 7, 8, 9, 15, 16, 17, 33] {
            let mut data = vec![b'x'; n];
            for tail in [b"".as_slice(), b"!more!"] {
                data.extend_from_slice(tail);
                let result = program.run(&data);
                assert_eq!(result.status, 0);
                assert_eq!(result.written, format!("{}\n", 7 + n * step));
            }
        }
    }
}

/// A loop can skip to the first match if each miss passes the other arguments
/// on unchanged, or adds one to a single counter.
///
/// If a miss changes anything else, or does other work first, the loop reads
/// one byte at a time.
#[test]
fn misses_that_only_pass_the_rest_on_skip_to_the_first_matching_byte() {
    let source = r#"
        after : (List(U8), Nat, Nat) -> Nat
        after([], at, base) -> base * 1000 + at
        after(['!', *rest], at, base) -> base * 1000 + at * 10 + rest.size()
        after([_, *rest], at, base) -> after(MISS)
        main!(host) -> (
          text = host.stdin.read_all!().ok_or([])
          host.println!("${after(text, 2, 3)} ${text.drop_while(|byte| byte != '!').size()}")
          host.exit!(0)
        )
    "#;
    let misses = [
        ("rest, at, base", 2),
        ("rest, at + 1, base", 2),
        ("rest, at, base + 1", 2),
        ("rest, at + 2, base", 1),
        ("rest, at + 1, base + 1", 1),
    ];
    for (miss, searches) in misses {
        let source = source.replace("MISS", miss);
        assert_eq!(
            Emitted::of(Stage::Claims, &source).count(Pattern::Find(Match::Equal)),
            searches,
            "{miss}"
        );
        runs_past_misses(&Package::new("search", &source).compile(), miss);
    }
}

/// A search that stops at a few different bytes skips to the first, however the
/// test is written. One that stops at many has short runs, so it reads byte by
/// byte.
///
/// A loop that counts matches skips only for at most four different bytes.
/// Starting a search costs more than counting one match.
#[test]
fn a_walk_skips_to_the_first_of_a_few_bytes() {
    let is_mark = |byte: u8| b",;\n".contains(&byte);
    let is_space = |byte: u8| byte == b' ' || (9..=13).contains(&byte);
    let is_special = |byte: u8| byte < 32 || byte == b'"' || byte > 127;
    let tests: [(&str, ByteTest); 7] = [
        ("byte == ',' | byte == ';' | byte == '\\n'", is_mark),
        ("byte is (';' | '\\n' | ',')", is_mark),
        ("!(byte != ',' & (byte != ';' & byte != '\\n'))", is_mark),
        ("byte < 60 & byte is (',' | ';' | '\\n')", is_mark),
        ("byte == ' ' | byte >= 9 & byte <= 13", is_space),
        ("byte < 32 | byte == '\"' | byte > 127", is_special),
        ("byte > 127", |byte| byte > 127),
    ];
    let inputs = [
        b"".to_vec(),
        b",".to_vec(),
        b"one two; three\n".to_vec(),
        [&[b'x'; 40], "é \t\"".as_bytes()].concat(),
        [&[b'x'; 63], b"\x7f;,".as_slice()].concat(),
    ];
    let searches = |test: &str| {
        let source = SKIPPING.replace("TEST", test);
        Emitted::of(Stage::Claims, &source).count(Pattern::Search)
    };
    let plain = searches("byte.is_ascii_letter()");
    assert_eq!(searches("byte is ('a' | 'c' | 'e' | 'g' | 'i')"), plain);
    for (test, stops) in tests {
        let few = (0..=u8::MAX).filter(|&byte| stops(byte)).count() <= 4;
        assert_eq!(searches(test), plain + 2 + usize::from(few), "{test}");
        let program = Package::new("search", &SKIPPING.replace("TEST", test)).compile();
        for input in &inputs {
            let at = input.iter().position(|&byte| stops(byte));
            let at = at.unwrap_or(input.len());
            let count = input.iter().filter(|&&byte| stops(byte)).count();
            assert_eq!(
                program.run(input).written,
                format!("{at} {} {count}\n", input.len() - at),
                "{test} {input:?}"
            );
        }
    }
}

type ByteTest = fn(u8) -> bool;

const SKIPPING: &str = r#"
    stops : U8 -> Bool
    stops(byte) -> TEST

    stop_count : (List(U8), Nat) -> Nat
    stop_count([], count) -> count
    stop_count([byte, *rest], count) if stops(byte) then stop_count(rest, count + 1)
    stop_count([_, *rest], count) -> stop_count(rest, count)

    main!(host) -> (
      bytes = host.stdin.read_all!().ok_or([])
      at = bytes.find_index(stops).ok_or(bytes.size())
      left = bytes.drop_while(|byte| !stops(byte)).size()
      host.println!("${at} ${left} ${stop_count(bytes, 0)}")
      host.exit!(0)
    )
"#;

/// Runs `after` on inputs with runs of misses, where each miss calls
/// `after(miss)`. The lengths of the runs cover the edges of a vector.
///
/// Each run is tried alone and followed by a match, and the test checks the
/// stopping place and the final arguments.
fn runs_past_misses(program: &Executable, miss: &str) {
    let step = |name: &str, n: usize| {
        [1, 2]
            .into_iter()
            .find(|by| miss.contains(&format!("{name} + {by}")))
            .map_or(0, |by| by * n)
    };
    for n in [0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 65] {
        let (at, base) = (2 + step("at", n), 3 + step("base", n));
        let mut data = vec![b'x'; n];
        let result = program.run(&data);
        assert_eq!(result.status, 0);
        assert_eq!(
            result.written,
            format!("{} 0\n", base * 1000 + at),
            "{miss} {n}"
        );
        data.extend_from_slice(b"!more");
        let result = program.run(&data);
        assert_eq!(result.status, 0, "{miss} {n}");
        assert_eq!(
            result.written,
            format!("{} 5\n", base * 1000 + at * 10 + 4),
            "{miss} {n}"
        );
    }
}

/// The byte to find can be a parameter instead of a literal, as long as each
/// miss passes it on unchanged. If a miss passes a different byte, the loop
/// reads one byte at a time.
#[test]
fn a_parameter_passed_on_unchanged_can_be_the_byte_searched_for() {
    let source = r#"
        index : (List(U8), U8, Nat) -> Nat
        index([], _, at) -> at
        index([byte, *_], key, at) if byte == key then at
        index([byte, *rest], key, at) -> index(rest, KEY, at + 1)
        main!(host) -> (
          text = host.stdin.read_all!().ok_or([])
          text is [key, *rest] else return host.exit!(1)
          host.println!("${index(rest, key, 7)}")
          host.exit!(0)
        )
    "#;
    for (key, searches) in [("key", 1), ("byte", 0)] {
        let source = source.replace("KEY", key);
        assert_eq!(
            Emitted::of(Stage::Claims, &source).count(Pattern::Find(Match::Equal)),
            searches,
            "{key}"
        );
        let program = Package::new("search", &source).compile();
        for n in [0, 1, 7, 8, 9, 15, 16, 17, 33] {
            let mut data = vec![b'!'];
            data.extend((0..n).map(|at| b'a' + u8::try_from(at % 2).unwrap()));
            assert_eq!(
                program.run(&data).written,
                format!("{}\n", 7 + n),
                "{key} {n}"
            );
            data.extend_from_slice(b"!!x");
            // When the misses pass `byte` as the next key, the search stops at
            // the first byte that equals the one before it.
            let stops = if key == "key" || n == 0 { 7 + n } else { 8 + n };
            assert_eq!(
                program.run(&data).written,
                format!("{stops}\n"),
                "{key} {n}"
            );
        }
    }
}

/// A walk that stops only where one byte follows another becomes a search for
/// the pair, however it is written and wherever the two bytes come from.
///
/// A walk that continues differently after the first byte alone, or that tests
/// a third byte, doesn't.
#[test]
fn a_walk_skips_to_two_bytes_side_by_side() {
    let count = |source: &str| Emitted::of(Stage::Claims, source).count(Pattern::Find(Match::Pair));
    let pairs = [
        "['*', '/', *_] then at
         [_, *rest] then find(rest, x, y, at + 1)
         [] then at",
        "[a, *rest] then (
           if a == x & rest.first() == Ok(y) then at else find(rest, x, y, at + 1)
         )
         [] then at",
        "[a, b, *_] if b == y & x == a then at
         [_, *rest] then find(rest, x, y, at + 1)
         [] then at",
        "['*', *rest] then (
           if rest is [==y, *_] then at else find(rest, x, y, at + 1)
         )
         [_, *rest] then find(rest, x, y, at + 1)
         [] then at",
    ];
    for arms in pairs {
        let source = PAIR.replace("ARMS", arms);
        assert_eq!(count(&source), 1, "{arms}");
        finds_pairs(&Package::new("pair", &source).compile(), arms);
    }
    let others = [
        "['*', '/', *_] then at
         ['*', _, *rest] then find(rest, x, y, at + 2)
         [_, *rest] then find(rest, x, y, at + 1)
         [] then at",
        "['*', '/', c, *_] if c != x then at
         ['*'] then at
         [_, *rest] then find(rest, x, y, at + 1)
         [] then at",
        "['*', b, *_] if b < y then at
         [_, *rest] then find(rest, x, y, at + 1)
         [] then at",
    ];
    for arms in others {
        assert_eq!(count(&PAIR.replace("ARMS", arms)), 0, "{arms}");
    }
}

const PAIR: &str = r#"
    find : (List(U8), U8, U8, Nat) -> Nat
    find(bytes, x, y, at) -> bytes is (
      ARMS
    )
    main!(host) -> (
      host.stdin.read_all!().ok_or([]) is [x, y, *text] else return host.exit!(1)
      host.println!("${find(text, x, y, 0)}")
      host.exit!(0)
    )
"#;

fn finds_pairs(program: &Executable, arms: &str) {
    for times in [0, 1, 7, 8, 15, 16, 17, 32, 50] {
        for before in ["x", "/*", "x*"] {
            for end in ["", "*", "/", "*/", "**/", "*x/ */*/"] {
                let text = format!("{}{end}", before.repeat(times));
                let found = text.find("*/").unwrap_or(text.len());
                let result = program.run(format!("*/{text}").as_bytes());
                assert_eq!(result.written, format!("{found}\n"), "{arms}: {text}");
            }
        }
    }
}

/// A walk becomes a search even if its counter starts from a number of any size.
#[test]
fn a_search_adds_to_a_count_past_a_word() {
    let source = r#"
        find : (List(U8), Nat) -> Nat
        find([], at) -> at
        find(['!', *_], at) -> at
        find([_, *rest], at) -> find(rest, at + 1)
        main!(host) -> (
          text = host.stdin.read_all!().ok_or([])
          host.println!("${find(text, 18446744073709551600 * text.size())}")
          host.exit!(0)
        )
    "#;
    assert_eq!(
        Emitted::of(Stage::Claims, source).count(Pattern::Find(Match::Equal)),
        1
    );
    let program = Package::new("counted", source).compile();
    for (input, expected) in [
        ("", "0"),
        ("a", "18446744073709551601"),
        ("ab!", "55340232221128654802"),
    ] {
        assert_eq!(
            program.run(input.as_bytes()).written,
            format!("{expected}\n")
        );
    }
}

/// The separator comes from input, and `Str.split` searches for its first two
/// bytes. It keeps every piece, including empty ones at either end.
#[test]
fn split_searches_for_a_separator_read_from_input() {
    let source = r#"
        main!(host) -> (
          bytes = host.stdin.read_all!().ok_or([])
          bytes is [first, second, *rest] else return host.exit!(1)
          separator = Str.from_utf8([first, second]).ok_or("")
          text = Str.from_utf8(rest).ok_or("")
          host.println!(text.split(separator).map(.size()).inspect())
          host.exit!(0)
        )
    "#;
    assert!(Emitted::of(Stage::Claims, source).count(Pattern::Find(Match::Pair)) > 0);
    let program = Package::new("split", source).compile();
    for (input, expected) in [
        (",,", "[0]"),
        (",,,a,,bcd,", "[2, 4]"),
        (",,,,x,,", "[0, 1, 0]"),
        ("::a:b::c:::", "[3, 1, 1]"),
        ("ab0123456789ab0123456789a", "[10, 11]"),
    ] {
        assert_eq!(
            program.run(input.as_bytes()).written,
            format!("{expected}\n"),
            "{input}"
        );
    }
}

#[test]
fn misses_with_effects_do_not_skip() {
    let source = r#"
        echo!(host, bytes) -> bytes is (
          [] then {}
          ['!', *_] then {}
          [_, *rest] then (
            host.print!(".")
            echo!(host, rest)
          )
        )
        main!(host) -> (
          text = host.stdin.read_all!().ok_or([])
          echo!(host, text)
          host.exit!(0)
        )
    "#;
    assert_eq!(
        Emitted::of(Stage::Claims, source).count(Pattern::Find(Match::Equal)),
        0
    );
    let program = Package::new("echo", source).compile();
    let result = program.run(b"abc!de");
    assert_eq!(result.status, 0);
    assert_eq!(result.written, "...");
}

#[test]
fn singleton_bytes_survive_validation_and_a_decimal_suffix() {
    let source = r#"
        show : List(U8) -> Str
        show([]) -> ""
        show([byte, *rest]) -> (
          first = Str.from_ascii([byte]).ok_or("?")
          "${first}${rest.size()}${show(rest)}"
        )
        main!(host) -> (
          bytes = host.stdin.read_all!()
          host.print!(show(bytes.ok_or([])))
          host.exit!(0)
        )
    "#;
    let program = Package::new("singles", source).compile();
    let input: Vec<u8> = (0..=255).collect();
    let result = program.run(&input);
    let mut expected = String::new();
    for (i, &byte) in input.iter().enumerate() {
        expected.push(if byte < 128 { char::from(byte) } else { '?' });
        expected.push_str(&(255 - i).to_string());
    }
    assert_eq!(result.status, 0);
    assert_eq!(result.written, expected);
}

#[test]
fn a_conditional_byte_preserves_an_ascii_seed_only() {
    let source = r#"
        letters : (Nat, List(U8)) -> List(U8)
        letters(0, out) -> out
        letters(n, out) -> (
          byte = if n % 2 == 0 then U8.wrap(65 + n % 26) else U8.wrap(97 + n % 26)
          letters(n - 1, [byte, *out])
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          n = input.stdin.size()
          a = Str.from_ascii(letters(n, [])).ok_or("")
          b = Str.from_ascii(letters(n, input.stdin)).ok_or("")
          "${a.size()} ${b.size()}"
        )
        main!(host) -> host.run_stdin!(app)
    "#;
    assert_eq!(
        Emitted::of(Stage::Claims, source).count(Pattern::Find(Match::Above)),
        1
    );
    let package = Package::new("conditional-byte", source);
    for (byte, expected) in [(127, "40 80"), (128, "40 0")] {
        let result = crate::support::run_counting_calls(&package.entry(), &[byte; 40]);
        assert_eq!(result.status, 0);
        assert_eq!(result.written.trim_end(), expected);
    }
}
