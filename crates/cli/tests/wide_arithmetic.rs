//! Arithmetic on numbers wider than a 16-bit or a 32-bit word answers on
//! every target what it does where a word holds them.
mod support;

use support::{MACHINES, Package, Ran, faun};

struct Step {
    faun: &'static str,
    rust: fn(u128, u128) -> u128,
}

/// What a fold over a list of `len` elements does with its `sum` each time:
/// a product, a sum with a word or a remainder that crosses one, two or
/// three 16-bit words, by divisors below and above half a word and a word.
const STEPS: [Step; 11] = [
    Step {
        faun: "(sum * 31 + list.len() + 102) % 65521",
        rust: |sum, len| (sum * 31 + len + 102) % 65521,
    },
    Step {
        faun: "(sum * 31 + list.len() + 102) % 251 + sum / 2",
        rust: |sum, len| (sum * 31 + len + 102) % 251 + sum / 2,
    },
    Step {
        faun: "(sum * 31 + list.len() + 102) % 100003",
        rust: |sum, len| (sum * 31 + len + 102) % 100_003,
    },
    Step {
        faun: "sum * 31 % 65521 + 1",
        rust: |sum, _| sum * 31 % 65521 + 1,
    },
    Step {
        faun: "(sum * 100003 + list.len()) % 65521",
        rust: |sum, len| (sum * 100_003 + len) % 65521,
    },
    Step {
        faun: "(sum * 4000000007 + list.len() + 102) % 4294967291",
        rust: |sum, len| (sum * 4_000_000_007 + len + 102) % 4_294_967_291,
    },
    Step {
        faun: "((sum * 31) | list.len()) % 65521",
        rust: |sum, len| ((sum * 31) | len) % 65521,
    },
    Step {
        faun: "(sum * 31 + list.len()) / 3 % 65521 + list.len()",
        rust: |sum, len| (sum * 31 + len) / 3 % 65521 + len,
    },
    Step {
        faun: "(sum * 70001 + 99) / (list.len() + 1) % 65521 + 3",
        rust: |sum, len| (sum * 70001 + 99) / (len + 1) % 65521 + 3,
    },
    Step {
        faun: "(sum * 31 + 99) % (list.len() + 60000)",
        rust: |sum, len| (sum * 31 + 99) % (len + 60000),
    },
    Step {
        faun: "(sum * 100003 + list.len()) / 40000 % 65521 + list.len()",
        rust: |sum, len| (sum * 100_003 + len) / 40000 % 65521 + len,
    },
];

/// A program printing, for a list as long as its argument says, what each
/// step folds to over it.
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
            "import std.host {{Host}}\n\n\
             main! : Host => []\n\
             main!(host) -> (\n  \
             n = Nat.from_str(host.args.get(1).ok_or(\"\")).ok_or(0)\n  \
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
        for target in MACHINES {
            let Ran {
                status,
                stdout,
                stderr,
            } = faun(
                &["run", "--target", target],
                &package.entry(),
                &[&len.to_string()],
                b"",
            );
            assert_eq!(
                (status, stdout.trim()),
                (Some(0), expected.join(" ").as_str()),
                "{target}, {len}: {stderr}"
            );
        }
    }
}
