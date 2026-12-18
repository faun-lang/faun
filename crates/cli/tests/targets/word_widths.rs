//! A fixed-width word computes at its type's width on every target, however
//! few bits its value is known to fit: one widened from a narrower word
//! counts, rotates, shifts and wraps as Rust's integer of that width does.

use crate::support::{MACHINES, Package, Ran, faun, runs_with_baseline};

/// A word of `bits` bits held in a `u64`, and the argument `n` it was read
/// from.
#[derive(Clone, Copy)]
struct Word {
    value: u64,
    bits: u64,
    n: u64,
}

impl Word {
    const fn wrap(self, value: u64) -> u64 {
        value & (u64::MAX >> (64 - self.bits))
    }

    const fn not(self) -> u64 {
        self.wrap(!self.value)
    }

    const fn less_one(self) -> u64 {
        self.wrap(self.value.wrapping_sub(1))
    }

    const fn rotated_left(self, by: u64) -> u64 {
        let by = by % self.bits;
        if by == 0 {
            return self.value;
        }
        self.wrap(self.value << by | self.value >> (self.bits - by))
    }

    fn leading_zeros_of(self, value: u64) -> u64 {
        u64::from(value.leading_zeros()) - (64 - self.bits)
    }
}

struct Operation {
    faun: &'static str,
    rust: fn(Word) -> u64,
}

/// What depends on the type's width: the counts of a word's bits, its
/// complement, rotations and shifts by distances known and read, and
/// arithmetic that wraps, with a count and a comparison of what wrapped.
const OPERATIONS: [Operation; 22] = [
    Operation {
        faun: "x.leading_zeros()",
        rust: |x| x.leading_zeros_of(x.value),
    },
    Operation {
        faun: "x.leading_ones()",
        rust: |x| x.leading_zeros_of(x.not()),
    },
    Operation {
        faun: "x.trailing_zeros()",
        rust: |x| u64::from(x.value.trailing_zeros()).min(x.bits),
    },
    Operation {
        faun: "x.trailing_ones()",
        rust: |x| u64::from(x.value.trailing_ones()),
    },
    Operation {
        faun: "x.count_ones()",
        rust: |x| u64::from(x.value.count_ones()),
    },
    Operation {
        faun: "x.count_zeros()",
        rust: |x| u64::from(x.not().count_ones()),
    },
    Operation {
        faun: "!x",
        rust: Word::not,
    },
    Operation {
        faun: "x.rotate_left(3)",
        rust: |x| x.rotated_left(3),
    },
    Operation {
        faun: "x.rotate_right(3)",
        rust: |x| x.rotated_left(x.bits - 3),
    },
    Operation {
        faun: "x.rotate_left(n)",
        rust: |x| x.rotated_left(x.n),
    },
    Operation {
        faun: "x.rotate_right(n)",
        rust: |x| x.rotated_left(x.bits - x.n % x.bits),
    },
    Operation {
        faun: "x.shift_left(7)",
        rust: |x| x.wrap(x.value << 7),
    },
    Operation {
        faun: "x.shift_left(n % 67)",
        rust: |x| match x.n % 67 {
            by if by < x.bits => x.wrap(x.value << by),
            _ => 0,
        },
    },
    Operation {
        faun: "x.shift_right(n % 67)",
        rust: |x| match x.n % 67 {
            by if by < x.bits => x.value >> by,
            _ => 0,
        },
    },
    Operation {
        faun: "x - 1",
        rust: Word::less_one,
    },
    Operation {
        faun: "!x + 2",
        rust: |x| x.wrap(x.not().wrapping_add(2)),
    },
    Operation {
        faun: "x * !x",
        rust: |x| x.wrap(x.value.wrapping_mul(x.not())),
    },
    Operation {
        faun: "(x - 1).max(x)",
        rust: |x| x.less_one().max(x.value),
    },
    Operation {
        faun: "(x - 1).leading_zeros()",
        rust: |x| x.leading_zeros_of(x.less_one()),
    },
    Operation {
        faun: "(x - 1).count_ones()",
        rust: |x| u64::from(x.less_one().count_ones()),
    },
    Operation {
        faun: "(x - 1) / 3",
        rust: |x| x.less_one() / 3,
    },
    Operation {
        faun: "x.shift_right(1).leading_zeros()",
        rust: |x| x.leading_zeros_of(x.value >> 1),
    },
];

/// As many operations as one program computes: a 6502 image of more, on
/// 64-bit words, does not fit its memory.
const OPERATIONS_PER_PROGRAM: usize = 8;

/// Zero, one, and each side of where 8, 16, 32 and 64 bits end and of where
/// their top bits begin.
const ARGUMENTS: [u64; 22] = [
    0,
    1,
    2,
    0x7f,
    0x80,
    0xff,
    0x100,
    0x101,
    0x7fff,
    0x8000,
    0xffff,
    0x1_0000,
    0x1_0001,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    0x1_0000_0001,
    0x00f0_0f00_8ff0_7e3c,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    u64::MAX,
];

/// sim65 drops the arguments that do not fit its argument area, which all
/// of them in one run do not.
const ARGUMENTS_PER_RUN: usize = 8;

/// A `U{to}` made from the low `from` bits of each argument.
#[derive(Clone, Copy)]
struct Widening {
    from: u64,
    to: u64,
}

impl Widening {
    fn every() -> Vec<Self> {
        let widths = [8, 16, 32, 64];
        widths
            .iter()
            .flat_map(|&to| {
                widths
                    .iter()
                    .filter(move |&&from| from <= to)
                    .map(move |&from| Self { from, to })
            })
            .collect()
    }

    fn faun(self) -> String {
        let Self { from, to } = self;
        if from == to {
            format!("U{to}.wrap(n)")
        } else {
            format!("U{to}.of_u{from}(U{from}.wrap(n))")
        }
    }

    const fn word(self, n: u64) -> Word {
        Word {
            value: n & (u64::MAX >> (64 - self.from)),
            bits: self.to,
            n,
        }
    }

    /// A program printing, for each of its arguments, what `operations`
    /// compute of the word made from it.
    fn program(self, operations: &[Operation]) -> Package {
        let printed: Vec<_> = operations
            .iter()
            .map(|operation| format!("${{{}}}", operation.faun))
            .collect();
        Package::new(
            "word-widths",
            &format!(
                "import std.host {{Host}}\n\n\
                 main! : Host => []\n\
                 main!(host) -> (\n  \
                 args = host.args!()\n  \
                 args.drop(1).each!(|arg| (\n    \
                 n = Str.from_ascii(arg).and_then(Nat.from_str).ok_or(0)\n    \
                 x = {}\n    \
                 host.println!(\"{}\")\n  \
                 ))\n  \
                 host.exit!(0)\n\
                 )\n",
                self.faun(),
                printed.join(" ")
            ),
        )
    }

    /// A line for each argument.
    fn expected(self, operations: &[Operation], arguments: &[u64]) -> Vec<String> {
        arguments
            .iter()
            .map(|&n| {
                let computed: Vec<_> = operations
                    .iter()
                    .map(|operation| (operation.rust)(self.word(n)).to_string())
                    .collect();
                computed.join(" ")
            })
            .collect()
    }

    fn check(self, operations: &[Operation]) {
        let Self { from, to } = self;
        let package = self.program(operations);
        for arguments in ARGUMENTS.chunks(ARGUMENTS_PER_RUN) {
            let passed: Vec<_> = arguments.iter().map(u64::to_string).collect();
            let passed: Vec<_> = passed.iter().map(String::as_str).collect();
            for run in runs_with_baseline(&MACHINES) {
                let Ran {
                    status,
                    stdout,
                    stderr,
                } = faun(&run, &package.entry(), &passed, b"");
                let printed: Vec<_> = stdout.lines().map(str::to_owned).collect();
                assert_eq!(
                    (status, printed),
                    (Some(0), self.expected(operations, arguments)),
                    "{run:?}, U{to} from {from} bits: {stderr}"
                );
            }
        }
    }
}

#[test]
fn computes_narrow_values_at_type_width_on_every_target() {
    std::thread::scope(|scope| {
        for widening in Widening::every() {
            for operations in OPERATIONS.chunks(OPERATIONS_PER_PROGRAM) {
                scope.spawn(move || widening.check(operations));
            }
        }
    });
}
