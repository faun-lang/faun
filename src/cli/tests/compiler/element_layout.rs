//! Checks that a list of small tags or tuples packs each element's numbers into
//! as few bits as they need, inside the list's own buffer.
//!
//! A symbol of a compressed block is either a literal byte or a match's length
//! and distance. It takes four bytes, the same as packing the numbers into a
//! `U32` by hand. The tests read the elements back on every target by matching,
//! comparing, joining, replacing, reversing and sorting.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

use crate::support::{Exited, MACHINES, Package, Ran, faun, run_file};

const SYMBOLS: &str = r#"
    import faun {Succ}

    Symbol = [Literal(U8), Match(Nat, Nat)]

    gather : (Nat, Nat, List(Symbol)) -> List(Symbol)
    gather(0, _, symbols) -> symbols
    gather(Succ(left), x, symbols) if x % 3 == 0 then
      gather(left, (x * 5 + 1) % 4096, symbols.append(Match(x % 256 + 3, x * 9 % 32768 + 1)))
    gather(Succ(left), x, symbols) -> gather(left, (x * 5 + 1) % 4096, symbols.append(Literal(U8.wrap(x % 256))))

    weight : List(Symbol) -> Nat
    weight(symbols) -> symbols.fold(0, |total, symbol| symbol is (
      Literal(byte) then total + byte.to_nat()
      Match(length, distance) then total + length * 100000 + distance
    ))

    main!(host) -> (
      args = host.args!()
      n = 200 + args.size()
      symbols = gather(n, 1, [])
      changed = [Literal(9)].concat(symbols).set(3, Match(258, 32768))
      pairs = List.range(n).map(|i| (i * 7 % 4, i * 37 % 300)).sort()
      same = symbols == gather(n, 1, []) & symbols.reverse().reverse() == symbols & symbols != changed
      host.println!("${weight(symbols)} ${weight(changed)} ${weight(symbols.concat(changed))} ${same} ${symbols.keep(3)} ${changed.drop(2).keep(2)} ${pairs.keep(4)} ${pairs.drop(n - 2)}")
      host.exit!(0)
    )
"#;

#[test]
fn small_tags_round_trip() {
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

#[test]
fn a_row_needs_a_start_only_if_it_can_shift() {
    for (suffix, bytes, total) in [("", 16, "27"), (".drop(i % 2)", 24, "51")] {
        let source = format!(
            r"
            main!(host) -> (
              n = host.args!().size() + 5
              rows = List.range(n).fold(List.repeat([], n), |rows, i|
                rows.update(i, |row| row.append(i).append(i + 9){suffix})
              )
              total = rows.map(|row| row.get(0).ok_or(0) + row.size()).sum()
              host.println!(total.inspect())
              host.exit!(0)
            )
            "
        );
        let package = Package::new("row-start", &source);
        let entry = package.entry();
        let report = faun(&["emit", "storage", "--facts"], &entry, &[], b"");
        assert_eq!(report.status, Some(0), "{}", report.stderr);
        let rows = report.stdout.split_once("List<List<Nat>>:").unwrap().1;
        let layout = rows
            .lines()
            .find(|line| line.contains("heap element"))
            .unwrap();
        assert!(layout.contains(&format!("holds {bytes} bytes")), "{layout}");
        for target in ["x86_64-linux", "wasm32-wasi"] {
            let run = faun(&["run", "--target", target], &entry, &[], b"");
            assert_eq!(run.status, Some(0), "{}", run.stderr);
            assert_eq!(run.stdout.trim_end(), total, "{target} {suffix}");
        }
    }
}

/// Read across the rows in reverse order, including an out-of-bounds
/// column and an empty row in the triangular case.
#[test]
fn indexed_rows_share_storage() {
    for (width, change, buffers, expected) in [
        ("n", "", 1, "294"),
        ("24", "", 1, "294"),
        ("y", "", 2, "198"),
        ("n", ".set(1, U32.wrap(900))", 0, "1128"),
    ] {
        let source = format!(
            r"
            main!(host) -> (
              n = host.args!().get(1).try_map(Nat.from_utf8).ok_or(256).min(8192)
              rows = List.range(n).map(|y| List.range({width}).map(|x| U32.wrap(y * 13 + x)))
              total = List.range(n).fold(0, |s, i|
                s + rows.get(n - 1 - i).ok_or([]){change}.get(i).ok_or(U32.wrap(0)).to_nat()
              )
              host.println!(total.inspect())
              host.exit!(0)
            )
            "
        );
        let package = Package::new("indexed-rows", &source);
        let entry = package.entry();
        for target in ["x86_64-linux", "aarch64-macos"] {
            let command = ["emit", "machine", "--after=flat-rows", "--target", target];
            let ir = faun(&command, &entry, &[], b"");
            assert_eq!(ir.status, Some(0), "{}", ir.stderr);
            assert_eq!(
                ir.stdout.matches("buffer_room ").count(),
                buffers,
                "{target} {width} {change}"
            );
        }
        for (n, total) in [("0", "0"), ("1", "0"), ("7", expected)] {
            let run = faun(&["run", "--target=x86_64-linux"], &entry, &[n], b"");
            assert_eq!(run.status, Some(0), "{}", run.stderr);
            assert_eq!(run.stdout.trim_end(), total, "{width} {change} {n}");
        }
    }
}

// Some updates miss at the middle or last dimension. Checking just the
// linear index would overwrite cells in the next plane or row.
const CELLS: &str = r"
    main!(host) -> (
      n = host.args!().get(1).try_map(Nat.from_utf8).ok_or(0).min(8192)
      rows = List.range(n).map(|y|
        List.range(8).map(|z|
          List.range(4).map(|x| U32.wrap((y * 8 + z) * 4 + x))
        )
      )
      changed = List.range(n * 16).fold(rows, |a, i|
        a.update(i * 7919 % n, |plane|
          plane.update(i % 9, |row| row.set(i % 5, U32.wrap(i + 77)))
        )
      )
      total = List.range(n).fold(0, |s, i| (
        plane = changed.get(i * 7919 % n).ok_or([])
        row = plane.get(i % 8).ok_or([])
        s + row.get(i % 4).ok_or(U32.wrap(0)).to_nat()
      ))
      host.println!(total.inspect())
      host.exit!(0)
    )
";

#[test]
fn fixed_dimensions_share_storage_across_cell_updates() {
    let snapshot = CELLS.replace(
        "s + row.get",
        "s + rows.get(i).ok_or([]).get(0).ok_or([]).get(0).ok_or(U32.wrap(0)).to_nat() + row.get",
    );
    for (source, rooms, expected) in [(CELLS, 1, "3944"), (snapshot.as_str(), 0, "8296")] {
        let package = Package::new("fixed-dimensions", source);
        let entry = package.entry();
        for target in ["x86_64-linux", "aarch64-macos"] {
            let command = ["emit", "machine", "--after=reduce", "--target", target];
            let ir = faun(&command, &entry, &[], b"");
            assert_eq!(ir.status, Some(0), "{}", ir.stderr);
            assert_eq!(ir.stdout.matches("buffer_room ").count(), rooms, "{target}");
            if rooms == 1 {
                assert_eq!(ir.stdout.matches("buffer_replace ").count(), 1, "{target}");
            }
        }
        for (n, total) in [("0", "0"), ("1", "77"), ("17", expected)] {
            let run = faun(&["run", "--target=x86_64-linux"], &entry, &[n], b"");
            assert_eq!(run.status, Some(0), "{}", run.stderr);
            assert_eq!(run.stdout.trim_end(), total, "{n}");
        }
    }
}

/// Two lists of the same type in one record. The numbers in `powers` grow
/// without limit, and those in `columns` stay below a thousand.
const BESIDE: &str = r#"
    Table = {powers: List(Nat), columns: List(Nat)}

    pick : (Table, Nat) -> Nat
    pick({powers, columns}, i) -> powers.get(i).ok_or(0) + columns.get(i).ok_or(0)

    main!(host) -> (
      n = 90 + host.args!().size()
      table = {
        powers: List.range(n).map(|i| 2.pow(i)),
        columns: List.range(n).map(|i| i * 37 % 1000),
      }
      host.println!("${List.range(n).fold(0, |total, i| total + pick(table, i))}")
      host.exit!(0)
    )
"#;

/// The bounded list takes two bytes per element, although the list beside it
/// holds naturals. Appending still builds it in place.
#[test]
fn a_small_number_is_stored_as_one_beside_a_list_of_large_ones() {
    let package = Package::new("element-layout-beside", BESIDE);
    let entry = package.entry();
    let machine = faun(&["emit", "machine"], &entry, &[], b"").stdout;
    assert!(machine.contains("= (0..999)"), "{machine}");
    assert!(machine.contains("= (natural)"), "{machine}");
    assert!(!machine.contains("reverse_onto"), "{machine}");
    let of = |n: u32| {
        let columns: u128 = (0..u128::from(n)).map(|i| i * 37 % 1000).sum();
        (1u128 << n) - 1 + columns
    };
    let Ran { status, stdout, .. } = faun(&["run"], &entry, &[], b"");
    assert_eq!(status, Some(0));
    assert_eq!(stdout.trim_end(), of(91).to_string());
}

/// A program with one list of slots built at run time and one constant list. It
/// joins, replaces, reverses and compares them, and appends `last`.
fn slots(last: &str) -> String {
    format!(
        r#"
    Slot : [Filled(U32, Str), Removed].(
      equals : (Slot, Slot) -> Bool
    )

    shown : Slot -> Str
    shown(Filled(key, name)) -> "${{key}}${{name}}"
    shown(Removed) -> "-"

    main!(host) -> (
      n = host.args!().size()
      built = List.range(n + 3).map(|i| Filled(U32.wrap(i * 70000), "s${{i}}"))
      slots = built.concat([Filled(7, "seven"), Filled(9, "nine")])
      changed = slots.set(n, Filled(U32.wrap(n), "one")).append({last})
      host.println!(slots.map(shown).join(" "))
      host.println!(changed.reverse().map(shown).join(" "))
      host.println!("${{slots == changed}} ${{changed.get(n + 1).is_ok()}}")
      host.exit!(0)
    )
"#
    )
}

/// A tag that is the same in every element isn't stored. If a single element
/// has a different tag, every list of that type in the program stores it.
#[test]
fn a_tag_every_element_shares_is_not_stored() {
    for (last, tag, shown) in [("Filled(5, \"five\")", 0, "5five"), ("Removed", 1, "-")] {
        let package = Package::new(&format!("element-layout-slots-{tag}"), &slots(last));
        let entry = package.entry();
        let machine = faun(&["emit", "machine"], &entry, &[], b"").stdout;
        for other in 0..=1 {
            let slot = format!("= (0..{other}, 0..4294967295, ");
            assert_eq!(machine.contains(&slot), other == tag, "{machine}");
        }
        let expected = format!(
            "0s0 70000s1 140000s2 210000s3 7seven 9nine\n\
             {shown} 9nine 7seven 210000s3 140000s2 1one 0s0\nFalse True\n"
        );
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&["run", "--target", target], &entry, &[], b"");
            assert_eq!(status, Some(0), "{target}: {stderr}");
            assert_eq!(stdout, expected, "{target}");
        }
    }
}

/// The program waits for input before it exits, so the test can read its peak
/// memory while it is still running.
fn write_gathering_program(
    symbol: &str,
    every_third: &str,
    otherwise: &str,
    weighed: &str,
) -> String {
    format!(
        r#"
    import faun {{Succ}}

    gather : (Nat, Nat, List({symbol})) -> List({symbol})
    gather(0, _, symbols) -> symbols
    gather(Succ(left), x, symbols) if x % 3 == 0 then gather(left, (x * 5 + 1) % 65536, symbols.append({every_third}))
    gather(Succ(left), x, symbols) -> gather(left, (x * 5 + 1) % 65536, symbols.append({otherwise}))

    main!(host) -> (
      symbols = gather(1000000, 1, [])
      host.println!("${{symbols.fold(0, |total, symbol| {weighed})}}")
      waited = host.stdin.read_some!(1)
      host.exit!(if symbols.size() == 1000000 & symbols.get(999999).is_ok() then 0 else 1)
    )
"#
    )
}

struct Peak {
    kilobytes: u64,
    printed: String,
}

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
fn small_tags_pack_tightly() {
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
                "Literal(U8.wrap(x))",
                "weigh(total, symbol)",
            )
        ),
    );
    let packed = Package::new(
        "element-layout-words",
        &write_gathering_program(
            "U32",
            "U32.wrap((x % 256 + 3) * 65536 + x % 32768 + 1)",
            "U32.wrap(x % 256)",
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
    // Storing each number in its own bytes would take six bytes per symbol,
    // which is half as much again.
    assert!(
        tags * 10 < words * 11,
        "the symbols held {tags} kB, the words {words} kB"
    );
}

// The program also reads single elements. With only a fold and a length, the
// compiler would fuse the buffers away and leave no layouts to check.
const APART: &str = r#"
    small : Nat -> List(Nat)
    small(n) -> List.range(n).map(|i| i % 16)

    large : Nat -> List(Nat)
    large(n) -> List.repeat(n * n * n * n * n * n * n * n * n * n * n * n, n)

    main!(host) -> (
      args = host.args!()
      n = 40 + args.size()
      a = small(n)
      b = large(n)
      host.println!("${a.fold(0, |s, x| s + x)} ${a.get(n / 2)} ${b.fold(0, |s, x| s + x)} ${b.get(n / 2)}")
      host.exit!(0)
    )
"#;

const PAIRS_APART: &str = r#"
    small : Nat -> List(Nat)
    small(n) -> List.range(n).map(|i| i % 16)

    large : Nat -> List(Nat)
    large(n) -> List.range(n).map(|i| i * n * n * n * n * n * n * n * n * n * n * n)

    main!(host) -> (
      args = host.args!()
      n = 40 + args.size()
      (a, b) = List.range(n).fold((1, 2), |(a, b), i| ((a * 5 + b + i) % 16, (b + 3) % 16))
      (c, d) = List.range(n).fold((2, 1), |(c, d), i| (c * 3 + d, d * 2 + i))
      e = small(n)
      f = large(n)
      host.println!("${a} ${b} ${c % 1000} ${d % 1000} ${e.fold(0, |s, x| s + x)} ${e.get(n / 2).ok_or(16)} ${f.fold(0, |s, x| s + x) % 997} ${f.get(n / 2).ok_or(16) % 997}")
      host.exit!(0)
    )
"#;

/// The compiler tracks the layouts of pairs only when lists of the same type
/// have different layouts, so the program builds two such lists too.
#[test]
fn separate_pairs_keep_own_layout() {
    let package = Package::new("pair-layout-apart", PAIRS_APART);
    let Exited {
        status,
        written: expected,
    } = run_file(&package.entry(), &[]);
    assert_eq!(status, 0);
    assert_eq!(expected, "7 13 727 62 276 4 709 455\n");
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
      args = host.args!()
      n = 40 + args.size()
      e = small(n)
      f = large(n)
      (a, b) = ends(e)
      host.println!("${a} ${b} ${e.size()} ${f.fold(0, |s, x| s + x) % 1000}")
      host.exit!(0)
    )
"#;

/// A match on a list's last element, such as `[*_, last]`, is lowered with a
/// first arm that never returns. That arm has no pair to take a layout from.
#[test]
fn pair_beside_diverging_arm() {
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

#[test]
fn separate_lists_keep_own_layout() {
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
