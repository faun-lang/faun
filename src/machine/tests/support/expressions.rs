//! Small programs that test code generation for expressions. Constants are
//! folded as usual, but `n` is the number of arguments, which is only known at
//! run time.
//!
//! The conformance tests of the backends and the cost measurements for the 6502
//! share these.

/// The argument counts to test, including the program's name.
///
/// They cover both sides of the monus and carry boundaries. The programs accept
/// counts below 32, so 31 is the last accepted, 32 is the first rejected, and
/// 33 is beyond that.
pub(super) const COUNTS: &[u16] = &[1, 2, 4, 5, 6, 15, 16, 17, 31, 32, 33];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Case {
    Chain,
    Shared,
    ConstantLeft,
    Carry,
    Monus,
}

pub(super) const CASES: [Case; 5] = [
    Case::Chain,
    Case::Shared,
    Case::ConstantLeft,
    Case::Carry,
    Case::Monus,
];

impl Case {
    const fn expression(self) -> &'static str {
        match self {
            Self::Chain => "host.exit!(U8.wrap(n + three + five))",
            Self::Shared => {
                "a = n + three
                   b = a + n
                   host.exit!(U8.wrap(a + b))"
            }
            Self::ConstantLeft => "host.exit!(U8.wrap(five + (n + three)))",
            // `n + 250` passes 255 at `n = 6`. An exit status only has eight
            // bits, so 255 is subtracted to make the high byte visible. If the
            // sum wrapped by mistake, the difference would be zero.
            Self::Carry => {
                "ten = five + five
                   base = five * (five * ten)
                   boundary = base + five
                   sum = n + base
                   host.exit!(U8.wrap(sum - boundary))"
            }
            Self::Monus => "host.exit!(U8.wrap(n - five))",
        }
    }

    pub(super) fn source(self) -> String {
        program(self.expression())
    }

    /// Calculates the expected exit status in Rust, without the compiler's
    /// evaluator. Every result fits in a status, so none is truncated.
    pub(super) fn expected(self, argc: u16) -> i32 {
        if argc >= 32 {
            return 100;
        }
        let n = i32::from(argc);
        match self {
            Self::Chain | Self::ConstantLeft => n + 8,
            Self::Shared => 3 * n + 6,
            Self::Carry | Self::Monus => {
                if n < 5 {
                    0
                } else {
                    n - 5
                }
            }
        }
    }
}

/// Returns the program that every case shares, with the count itself as its
/// exit status. The cost of a case above this one is the cost of its
/// expression.
#[allow(dead_code, reason = "only the cost measurements subtract it")]
pub(super) fn baseline() -> String {
    program("host.exit!(U8.wrap(n))")
}

fn program(expression: &str) -> String {
    format!(
        "import faun.host {{Host}}
             import faun {{Succ}}

             below : (Nat, Nat) -> Bool
             below(_, 0) -> False
             below(0, Succ(_)) -> True
             below(Succ(a), Succ(b)) -> below(a, b)

             finish! : (Host, Bool, Nat) => []
             finish!(host, False, _) -> (
               five = 5
               host.exit!(U8.wrap(five * five * 4))
             )
             finish!(host, True, n) -> (
               two = 2
               three = two + 1
               five = three + two
               {expression}
             )

             main!(host) -> (
               args = host.args!()
               count = args.size()
               finish!(host, below(count, 32), count)
             )"
    )
}
