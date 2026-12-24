//! Tests that a branch on a number just converted to a fixed width reads the
//! number, on every target: x86-64 narrows to 8 and 16 bits
//! with a zero extension, which sets no flags, so a branch that read the
//! flags there read what a print or a list walk before it had left.

use crate::support::{MACHINES, Package, Ran, faun};

/// What the program prints on each target, with the target's name.
fn printed_everywhere(package: &Package, argument: &str) -> Vec<(&'static str, String)> {
    MACHINES
        .iter()
        .map(|&target| {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(
                &["run", "--target", target],
                &package.entry(),
                &[argument],
                b"",
            );
            assert_eq!(status, Some(0), "{target}: {stderr}");
            (target, stdout)
        })
        .collect()
}

/// The program the fuzzer found: the walk of an empty list and the print
/// leave flags that say "not equal", and the 16-bit zero is compared after.
#[test]
fn compares_converted_number_after_walk_and_print() {
    let package = Package::new(
        "compared-after-walk",
        r#"
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)
          v = List.repeat(U16.wrap(0), n).min().ok_or(U16.wrap(0))
          host.println!("${v}")
          w = if U16.wrap(n) == 0 then 0 else 1
          host.println!("${w}")
          host.exit!(0)
        )
        "#,
    );
    for (argument, expected) in [("0", "0\n0\n"), ("3", "0\n1\n")] {
        for (target, printed) in printed_everywhere(&package, argument) {
            assert_eq!(printed, expected, "{target} with {argument}");
        }
    }
}

const WIDTHS: [(&str, u32); 4] = [("U8", 8), ("U16", 16), ("U32", 32), ("U64", 64)];

/// Compares the argument at one width with zero both ways, then one more
/// than it, which a later print also reads.
fn comparisons_at(width: &str) -> String {
    format!(
        r#"
          host.println!("{width}")
          a{width} = if {width}.wrap(n) == 0 then 0 else 1
          walked{width} = List.repeat({width}.wrap(0), n % 3).min().ok_or({width}.wrap(0))
          host.println!("${{a{width}}} ${{walked{width}}}")
          b{width} = if {width}.wrap(n) != 0 then 0 else 1
          grown{width} = [n, n + 1].map(|each| each + 1)
          host.println!("${{b{width}}} ${{grown{width}.size()}}")
          held{width} = {width}.wrap(n + 1)
          c{width} = if held{width} == 0 then 0 else 1
          host.println!("${{c{width}}} ${{held{width}}}")"#
    )
}

fn printed_at(width: &str, bits: u32, number: u128) -> String {
    let wrapped = number % (1 << bits);
    let next = (number + 1) % (1 << bits);
    format!(
        "{width}\n{} 0\n{} 2\n{} {next}\n",
        u8::from(wrapped != 0),
        u8::from(wrapped == 0),
        u8::from(next != 0),
    )
}

/// Each width compared with zero after a print, a list walk and an
/// allocation, with the number used once and held for a later print.
#[test]
fn compares_each_width_with_zero_after_other_work() {
    let lines: Vec<String> = WIDTHS
        .iter()
        .map(|(width, _)| comparisons_at(width))
        .collect();
    let package = Package::new(
        "compared-widths",
        &format!(
            r"
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)
          {}
          host.exit!(0)
        )
        ",
            lines.join("\n").trim_start()
        ),
    );
    let numbers = [
        0,
        1,
        255,
        256,
        65535,
        65536,
        (1 << 32) - 1,
        1 << 32,
        u128::from(u64::MAX),
    ];
    for number in numbers {
        let expected: Vec<String> = WIDTHS
            .iter()
            .map(|&(width, bits)| printed_at(width, bits, number))
            .collect();
        for (target, printed) in printed_everywhere(&package, &number.to_string()) {
            assert_eq!(printed, expected.concat(), "{target} with {number}");
        }
    }
}

/// A place a branch bounds fits the word the system reads, though the loop that
/// moves it holds a natural.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn passes_bounded_natural_to_the_system() {
    let package = Package::new(
        "bounded-place",
        "
        main!(host) -> (
          host.display.share!(4096) is Ok(memory) else return host.exit!(1)
          written = memory.write!(0, [U32.wrap(host.args!().size())])
          _ = memory.close!()
          host.exit!(if written.is_ok() then 0 else 2)
        )
        ",
    );
    let ran = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
}
