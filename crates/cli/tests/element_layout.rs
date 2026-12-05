//! A list of small tags, or of tuples of small numbers, holds each element's
//! numbers packed by their bits in the list's own buffer: a block's
//! symbols, a literal byte or a match's length and distance, take four
//! bytes each, as the same numbers packed into a `U32` by hand do. Every
//! target reads back what was written, through matching, equality, joins,
//! replacing, reversing and sorting.
mod support;

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

use support::{Exited, Package, Ran, faun, run_file};

/// Symbols gathered by appending and pushing, then read every way a
/// program reads a list: matched in a fold, compared, joined, replaced,
/// reversed, printed, and pairs of small numbers sorted.
const SYMBOLS: &str = r#"
    Symbol = [Literal(U8), Match(Nat, Nat)]

    gather : (Nat, Nat, List(Symbol)) -> List(Symbol)
    gather(0, _, symbols) -> symbols
    gather(Succ(left), x, symbols) if x % 3 == 0 ->
      gather(left, (x * 5 + 1) % 4096, symbols.append(Match(x % 256 + 3, x * 9 % 32768 + 1)))
    gather(Succ(left), x, symbols) -> gather(left, (x * 5 + 1) % 4096, symbols.append(Literal(U8.of_nat(x % 256))))

    weight : List(Symbol) -> Nat
    weight(symbols) -> symbols.fold(0, |total, symbol| symbol is (
      Literal(byte) then total + byte.to_nat()
      Match(length, distance) then total + length * 100000 + distance
    ))

    main!(host) -> (
      n = 200 + host.args.len()
      symbols = gather(n, 1, [])
      changed = [Literal(9)].concat(symbols).put(3, Match(258, 32768))
      pairs = List.range(n).map(|i| (i * 7 % 4, i * 37 % 300)).sort()
      same = symbols == gather(n, 1, []) & symbols.reverse().reverse() == symbols & symbols != changed
      printed = host.println!("${weight(symbols)} ${weight(changed)} ${weight(symbols.concat(changed))} ${same} ${symbols.take(3)} ${changed.drop(2).take(2)} ${pairs.take(4)} ${pairs.drop(n - 2)}")
      host.exit!(0)
    )
"#;

#[test]
fn a_list_of_small_tags_reads_back_what_was_written_on_every_target() {
    let package = Package::new("element-layout-symbols", SYMBOLS);
    let Exited {
        status,
        written: expected,
    } = run_file(&package.entry(), &[]);
    assert_eq!(status, 0);
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stdout: written,
            stderr: said,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {said}");
        assert_eq!(written, expected, "{target}");
    }
}

/// A million symbols gathered, `every_third` where the walk's number is a
/// multiple of three and `otherwise` elsewhere, then counted, the program
/// waiting on its input before it ends, so its peak memory can be read
/// while it lives.
fn write_gathering_program(
    symbol: &str,
    every_third: &str,
    otherwise: &str,
    weighed: &str,
) -> String {
    format!(
        r#"
    gather : (Nat, Nat, List({symbol})) -> List({symbol})
    gather(0, _, symbols) -> symbols
    gather(Succ(left), x, symbols) if x % 3 == 0 -> gather(left, (x * 5 + 1) % 65536, symbols.append({every_third}))
    gather(Succ(left), x, symbols) -> gather(left, (x * 5 + 1) % 65536, symbols.append({otherwise}))

    main!(host) -> (
      symbols = gather(1000000, 1, [])
      printed = host.println!("${{symbols.fold(0, |total, symbol| {weighed})}}")
      waited = host.stdin.read!(1)
      host.exit!(if symbols.len() == 1000000 then 0 else 1)
    )
"#
    )
}

/// The most memory a program held, and what it printed.
struct Peak {
    kilobytes: u64,
    printed: String,
}

/// The most memory the program at `entry`, built for x86-64, held, and
/// what it printed.
fn measure_peak(entry: &std::path::Path) -> Peak {
    let image = entry.with_file_name("image");
    let built = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["build", "-o"])
        .arg(&image)
        .arg(entry)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let mut child = Command::new(&image)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    BufReader::new(child.stdout.take().unwrap())
        .read_line(&mut line)
        .unwrap();
    let status = std::fs::read_to_string(format!("/proc/{}/status", child.id())).unwrap();
    let peak_kilobytes = status
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))
        .and_then(|rest| rest.trim().trim_end_matches("kB").trim().parse().ok())
        .expect("a peak resident size");
    child.stdin.take().unwrap().write_all(b"x").unwrap();
    assert!(child.wait().unwrap().success());
    Peak {
        kilobytes: peak_kilobytes,
        printed: line.trim().to_owned(),
    }
}

#[test]
fn a_list_of_small_tags_holds_as_little_as_the_numbers_packed_by_hand() {
    let natural = Package::new(
        "element-layout-tags",
        &format!(
            "Symbol = [Literal(U8), Match(Nat, Nat)]

    weigh : (Nat, Symbol) -> Nat
    weigh(total, Literal(byte)) -> total + byte.to_nat()
    weigh(total, Match(length, distance)) -> total + length + distance
{}",
            write_gathering_program(
                "Symbol",
                "Match(x % 256 + 3, x % 32768 + 1)",
                "Literal(U8.of_nat(x))",
                "weigh(total, symbol)",
            )
        ),
    );
    let packed = Package::new(
        "element-layout-words",
        &write_gathering_program(
            "U32",
            "U32.of_nat((x % 256 + 3) * 65536 + x % 32768 + 1)",
            "U32.of_nat(x % 256)",
            "if symbol < 65536 then total + symbol.to_nat() else total + symbol.shift_right(16).to_nat() + (symbol & 0xffff).to_nat()",
        ),
    );
    let Peak {
        kilobytes: tags,
        printed: said,
    } = measure_peak(&natural.entry());
    let Peak {
        kilobytes: words,
        printed: packed_output,
    } = measure_peak(&packed.entry());
    assert_eq!(said, packed_output);
    // Six bytes a symbol, each number in bytes of its own, would hold half
    // as much again.
    assert!(
        tags * 10 < words * 11,
        "the symbols held {tags} kB, the words {words} kB"
    );
}

/// Two lists of numbers that never meet: one of remainders by sixteen, and
/// one holding a number past any word, each walked by the same fold.
const APART: &str = r#"
    small : Nat -> List(Nat)
    small(n) -> List.range(n).map(|i| i % 16)

    large : Nat -> List(Nat)
    large(n) -> [n * n * n * n * n * n * n * n * n * n * n * n]

    main!(host) -> (
      n = 40 + host.args.len()
      a = small(n)
      b = large(n)
      printed = host.println!("${a.fold(0, |s, x| s + x)} ${a.len()} ${b.fold(0, |s, x| s + x)}")
      host.exit!(0)
    )
"#;

const PAIRS_APART: &str = r#"
    small : Nat -> List(Nat)
    small(n) -> List.range(n).map(|i| i % 16)

    large : Nat -> List(Nat)
    large(n) -> [n * n * n * n * n * n * n * n * n * n * n * n]

    main!(host) -> (
      n = 40 + host.args.len()
      (a, b) = List.range(n).fold((1, 2), |(a, b), i| ((a * 5 + b + i) % 16, (b + 3) % 16))
      (c, d) = List.range(n).fold((2, 1), |(c, d), i| (c * 3 + d, d * 2 + i))
      e = small(n)
      f = large(n)
      printed = host.println!("${a} ${b} ${c % 1000} ${d % 1000} ${e.fold(0, |s, x| s + x)} ${e.len()} ${f.fold(0, |s, x| s + x) % 1000}")
      host.exit!(0)
    )
"#;

/// Each pair is held as its own numbers say: the fold of remainders hands
/// on two numbers below sixteen, however large the other fold's pair of
/// naturals grows, and each prints what it worked out on every target.
/// Pairs are followed where lists are, so two lists apart are made too.
#[test]
fn pairs_that_never_meet_are_held_as_their_own_numbers_say() {
    let package = Package::new("pair-layout-apart", PAIRS_APART);
    let Exited {
        status,
        written: expected,
    } = run_file(&package.entry(), &[]);
    assert_eq!(status, 0);
    assert_eq!(expected, "7 13 727 62 276 41 81\n");
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stdout: written,
            stderr: said,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {said}");
        assert_eq!(written, expected, "{target}");
    }
    let Ran {
        status,
        stdout: machine,
        stderr: said,
    } = faun(&["emit", "machine"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{said}");
    let folds: Vec<&str> = machine
        .lines()
        .filter(|line| line.starts_with("fn ") && line.contains("List.fold"))
        .collect();
    assert!(
        folds
            .iter()
            .any(|line| line.contains("-> (0..15, 0..15) =")),
        "{folds:?}"
    );
    assert!(
        folds
            .iter()
            .any(|line| line.contains("-> (natural, natural) =")),
        "{folds:?}"
    );
}

const PAIR_AFTER_NEVER: &str = r#"
    small : Nat -> List(Nat)
    small(n) -> List.range(n).map(|i| i % 16)

    large : Nat -> List(Nat)
    large(n) -> [n * n * n * n * n * n * n * n * n * n * n * n]

    ends : List(Nat) -> (Nat, Nat)
    ends([]) -> (0, 0)
    ends([*_, last]) -> (last, last * 1000)

    main!(host) -> (
      n = 40 + host.args.len()
      e = small(n)
      f = large(n)
      (a, b) = ends(e)
      printed = host.println!("${a} ${b} ${e.len()} ${f.fold(0, |s, x| s + x) % 1000}")
      host.exit!(0)
    )
"#;

/// Matching a list's last element is written with an arm that never comes
/// back first, which answers no pair: the pair the other arm builds is
/// still the one the match answers, and is held as the one it is read as.
#[test]
fn a_pair_answered_beside_an_arm_that_never_comes_back_is_the_match_s() {
    let package = Package::new("pair-after-never", PAIR_AFTER_NEVER);
    let Exited {
        status,
        written: expected,
    } = run_file(&package.entry(), &[]);
    assert_eq!(status, 0);
    assert_eq!(expected, "8 8000 41 81\n");
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stdout: written,
            stderr: said,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {said}");
        assert_eq!(written, expected, "{target}");
    }
}

/// Each list is held as its own elements say: the remainders as numbers
/// below sixteen, however large the other list's numbers are, and each
/// reads back what was written on every target.
#[test]
fn lists_that_never_meet_are_held_as_their_own_elements_say() {
    let package = Package::new("element-layout-apart", APART);
    let Exited {
        status,
        written: expected,
    } = run_file(&package.entry(), &[]);
    assert_eq!(status, 0);
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let Ran {
            status,
            stdout: written,
            stderr: said,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {said}");
        assert_eq!(written, expected, "{target}");
    }
    let Ran {
        status,
        stdout: machine,
        stderr: said,
    } = faun(&["emit", "machine"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{said}");
    let layouts: Vec<&str> = machine
        .lines()
        .filter(|line| line.starts_with('s') && line.contains(" = ("))
        .collect();
    assert!(
        layouts.iter().any(|line| line.ends_with("= (0..15)")),
        "{layouts:?}"
    );
    assert!(
        layouts.iter().any(|line| line.ends_with("= (natural)")),
        "{layouts:?}"
    );
}
