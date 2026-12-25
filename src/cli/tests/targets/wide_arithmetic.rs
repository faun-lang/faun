//! Tests that arithmetic on numbers wider than a 16-bit or 32-bit word gives
//! the same result on every target.

use crate::support::{MACHINES, Package, Ran, faun, runs_with_baseline};

struct Step {
    faun: &'static str,
    rust: fn(u128, u128) -> u128,
}

/// The updates to `sum` in a fold over a list of `size` elements. Each has a
/// product, a sum or a remainder that grows past one, two or three 16-bit
/// words.
///
/// The divisors are above and below half a word and a full word.
const STEPS: [Step; 11] = [
    Step {
        faun: "(sum * 31 + list.size() + 102) % 65521",
        rust: |sum, len| (sum * 31 + len + 102) % 65521,
    },
    Step {
        faun: "(sum * 31 + list.size() + 102) % 251 + sum / 2",
        rust: |sum, len| (sum * 31 + len + 102) % 251 + sum / 2,
    },
    Step {
        faun: "(sum * 31 + list.size() + 102) % 100003",
        rust: |sum, len| (sum * 31 + len + 102) % 100_003,
    },
    Step {
        faun: "sum * 31 % 65521 + 1",
        rust: |sum, _| sum * 31 % 65521 + 1,
    },
    Step {
        faun: "(sum * 100003 + list.size()) % 65521",
        rust: |sum, len| (sum * 100_003 + len) % 65521,
    },
    Step {
        faun: "(sum * 4000000007 + list.size() + 102) % 4294967291",
        rust: |sum, len| (sum * 4_000_000_007 + len + 102) % 4_294_967_291,
    },
    Step {
        faun: "((sum * 31) | list.size()) % 65521",
        rust: |sum, len| ((sum * 31) | len) % 65521,
    },
    Step {
        faun: "(sum * 31 + list.size()) / 3 % 65521 + list.size()",
        rust: |sum, len| (sum * 31 + len) / 3 % 65521 + len,
    },
    Step {
        faun: "(sum * 70001 + 99) / (list.size() + 1) % 65521 + 3",
        rust: |sum, len| (sum * 70001 + 99) / (len + 1) % 65521 + 3,
    },
    Step {
        faun: "(sum * 31 + 99) % (list.size() + 60000)",
        rust: |sum, len| (sum * 31 + 99) % (len + 60000),
    },
    Step {
        faun: "(sum * 100003 + list.size()) / 40000 % 65521 + list.size()",
        rust: |sum, len| (sum * 100_003 + len) / 40000 % 65521 + len,
    },
];

/// A program that takes a list length as its argument and prints the result of
/// folding each step over a list that long.
fn folding_program() -> Package {
    let folds: Vec<_> = STEPS
        .iter()
        .enumerate()
        .map(|(at, step)| format!("  v{at} = list.fold(0, |sum, _| {})\n", step.faun))
        .collect();
    let printed: Vec<_> = (0..STEPS.len()).map(|at| format!("${{v{at}}}")).collect();
    Package::new(
        "wide-arithmetic",
        &format!(
            "import faun.host {{Host}}\n\n\
             main!(host) -> (\n  \
             args = host.args!()\n  \
             n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)\n  \
             list = List.range(n)\n\
             {}  \
             host.println!(\"{}\")\n  \
             host.exit!(0)\n\
             )\n",
            folds.concat(),
            printed.join(" ")
        ),
    )
}

#[test]
fn folds_wide_arithmetic_alike_on_every_target() {
    let package = folding_program();
    for len in [3u8, 5, 40] {
        let expected: Vec<_> = STEPS
            .iter()
            .map(|step| {
                (0..len)
                    .fold(0, |sum, _| (step.rust)(sum, len.into()))
                    .to_string()
            })
            .collect();
        for run in runs_with_baseline(&MACHINES) {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&run, &package.entry(), &[&len.to_string()], b"");
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), expected.join(" ").as_str()),
                "{run:?}, {len}: {stderr}"
            );
        }
    }
}

/// An operation on two `U64`s `a` and `b` and a shift distance `s`, in Faun and
/// in Rust.
struct Operation {
    faun: &'static str,
    rust: fn(u64, u64, u32) -> u128,
}

/// Each `U64` operation once. The operands are read at run time and are near
/// the limits of 32 and 64 bits. Some operations store them in a list or a
/// record.
const OPERATIONS: [Operation; 22] = [
    Operation {
        faun: "a + b",
        rust: |a, b, _| a.wrapping_add(b).into(),
    },
    Operation {
        faun: "a.to_nat() * b.to_nat() / 18446744073709551616",
        rust: |a, b, _| (u128::from(a) * u128::from(b)) >> 64,
    },
    Operation {
        faun: "a - b",
        rust: |a, b, _| a.wrapping_sub(b).into(),
    },
    Operation {
        faun: "a * b",
        rust: |a, b, _| a.wrapping_mul(b).into(),
    },
    Operation {
        faun: "if b == 0 then a else a / b",
        rust: |a, b, _| a.checked_div(b).unwrap_or(a).into(),
    },
    Operation {
        faun: "if b == 0 then a else a % b",
        rust: |a, b, _| a.checked_rem(b).unwrap_or(a).into(),
    },
    Operation {
        faun: "(a & b) ^ (a | b)",
        rust: |a, b, _| ((a & b) ^ (a | b)).into(),
    },
    Operation {
        faun: "!a",
        rust: |a, _, _| (!a).into(),
    },
    Operation {
        faun: "a.shift_left(s)",
        rust: |a, _, s| a.checked_shl(s).unwrap_or(0).into(),
    },
    Operation {
        faun: "a.shift_right(s)",
        rust: |a, _, s| a.checked_shr(s).unwrap_or(0).into(),
    },
    Operation {
        faun: "a.rotate_left(s)",
        rust: |a, _, s| a.rotate_left(s).into(),
    },
    Operation {
        faun: "a.count_ones() + a.leading_zeros() * 100 + a.trailing_zeros() * 10000",
        rust: |a, _, _| {
            (a.count_ones() + a.leading_zeros() * 100 + a.trailing_zeros() * 10000).into()
        },
    },
    Operation {
        faun: "U32.wrap(a).rotate_left(s) + U32.wrap(b)",
        rust: |a, b, s| {
            let low = |x: u64| u32::try_from(x & 0xFFFF_FFFF).expect("a low word");
            low(a).rotate_left(s).wrapping_add(low(b)).into()
        },
    },
    Operation {
        faun: "if a < b then 1 else 0",
        rust: |a, b, _| (a < b).into(),
    },
    Operation {
        faun: "a.max(b)",
        rust: |a, b, _| a.max(b).into(),
    },
    Operation {
        faun: "a.to_nat() * b.to_nat()",
        rust: |a, b, _| u128::from(a) * u128::from(b),
    },
    Operation {
        faun: "U64.wrap(a.to_nat() * b.to_nat() + s)",
        rust: |a, b, s| a.wrapping_mul(b).wrapping_add(s.into()).into(),
    },
    Operation {
        faun: "U32.wrap(a).to_nat() + U16.wrap(b).to_nat()",
        rust: |a, b, _| u128::from(a % (1 << 32)) + u128::from(b % (1 << 16)),
    },
    Operation {
        faun: "U64.of_u32(U32.wrap(b)) * a",
        rust: |a, b, _| (b % (1 << 32)).wrapping_mul(a).into(),
    },
    Operation {
        faun: "[a, b, a + b].fold(U64.wrap(s), |t, x| t * 31 + x)",
        rust: |a, b, s| {
            [a, b, a.wrapping_add(b)]
                .into_iter()
                .fold(u64::from(s), |t, x| t.wrapping_mul(31).wrapping_add(x))
                .into()
        },
    },
    Operation {
        faun: "[a, b].map(|x| x ^ 0x5555555555555555).get(1).ok_or(a)",
        rust: |_, b, _| (b ^ 0x5555_5555_5555_5555).into(),
    },
    Operation {
        faun: "Wide({low: a, high: b, count: s}).high - Wide({low: b, high: a, count: s}).high",
        rust: |a, b, _| b.wrapping_sub(a).into(),
    },
];

const EDGES: [u64; 7] = [
    0,
    1,
    0xFFFF_FFFF,
    0x1_0000_0000,
    0x1_2345_6789,
    0x8000_0000_0000_0001,
    u64::MAX,
];

/// A program whose first argument is the shift distance. It prints a line for
/// each pair of its other arguments, with the result of every operation.
fn operations_program() -> Package {
    let bound: Vec<_> = OPERATIONS
        .iter()
        .enumerate()
        .map(|(at, operation)| format!("  v{at} = {}\n", operation.faun))
        .collect();
    let printed: Vec<_> = (0..OPERATIONS.len())
        .map(|at| format!("${{v{at}}}"))
        .collect();
    Package::new(
        "wide-operations",
        &format!(
            "import faun.host {{Host}}\n\n\
             Wide : {{low: U64, high: U64, count: Nat}}\n\n\
             row : (U64, U64, Nat) -> Str\n\
             row(a, b, s) -> (\n\
             {}  \
             \"{}\"\n\
             )\n\n\
             main!(host) -> (\n  \
             args = host.args!()\n  \
             s = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)\n  \
             values = args.drop(2).map(|bytes| U64.wrap(Nat.from_utf8(bytes).ok_or(0)))\n  \
             rows = values.flat_map(|a| values.map(|b| row(a, b, s)))\n  \
             host.println!(rows.join(\"\\n\"))\n  \
             host.exit!(0)\n\
             )\n",
            bound.concat(),
            printed.join(" ")
        ),
    )
}

/// The program is too large for the 6502. wasm32 can hold a `U64` in one value,
/// so it doesn't need to split these numbers.
#[test]
fn computes_u64_edges_alike_on_x86_64_and_wasm32() {
    let package = operations_program();
    let edges: Vec<String> = EDGES.iter().map(u64::to_string).collect();
    for shift in [1u32, 33, 64] {
        let expected: Vec<String> = EDGES
            .iter()
            .flat_map(|&a| EDGES.iter().map(move |&b| (a, b)))
            .map(|(a, b)| {
                let row: Vec<_> = OPERATIONS
                    .iter()
                    .map(|operation| (operation.rust)(a, b, shift).to_string())
                    .collect();
                row.join(" ")
            })
            .collect();
        let mut args = vec![shift.to_string()];
        args.extend(edges.iter().cloned());
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        for run in runs_with_baseline(&["x86_64-linux", "wasm32-wasi"]) {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(&run, &package.entry(), &args, b"");
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), expected.join("\n").as_str()),
                "{run:?}, shift {shift}: {stderr}"
            );
        }
    }
}
