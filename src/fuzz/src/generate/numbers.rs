//! Generates numerals near the values where bugs are likely, and the small
//! numbers that a program uses as list lengths and positions.

use super::{Generator, Scope, texts};
use crate::program::{Expr, Float, Kind, Ty, Word};

/// The powers of two a representation changes at.
const EDGES: [u32; 13] = [7, 8, 15, 16, 31, 32, 47, 48, 63, 64, 100, 126, 127];

/// Strings with lengths near those at which a buffer grows. One has letters of
/// two bytes.
const TEXTS: [&str; 16] = [
    "",
    "a",
    "ab",
    "b a",
    "\u{e9}t\u{e9}",
    "abcdefg",
    "abcdefgh",
    "abcdefghi",
    "abcdefghijklmno",
    "abcdefghijklmnop",
    "abcdefghijklmnopq",
    "abcdefghijklmnopqrstuvw",
    "abcdefghijklmnopqrstuvwx",
    "abcdefghijklmnopqrstuvwxyz abcd",
    "abcdefghijklmnopqrstuvwxyz abcde",
    "abcdefghijklmnopqrstuvwxyz abcdef",
];

const LENGTHS: [u128; 11] = [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17];

/// Lengths near those at which a list's buffer grows. A buffer starts with room
/// for eight elements, or fewer if they are large, and then doubles.
const GROWN: [u128; 18] = [
    2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 129,
];

const MODULI: [u128; 15] = [
    251,
    256,
    65521,
    65536,
    1_000_000_007,
    4_294_967_291,
    1 << 32,
    (1 << 47) - 115,
    1 << 47,
    (1 << 64) - 1,
    1 << 64,
    (1 << 64) + 13,
    1 << 127,
    u128::MAX - 158,
    u128::MAX,
];

/// Numbers past what two words hold.
const HUGE: [&str; 4] = [
    "340282366920938463463374607431768211455",
    "340282366920938463463374607431768211456",
    "340282366920938463463374607431768211473",
    "6277101735386680763835789423207666416102355444464034512896",
];

/// Floats as an `F64` rounds them.
const DECIMALS: [&str; 12] = [
    "0.0",
    "(-0.0)",
    "1.0",
    "(-1.5)",
    "0.1",
    "2.5",
    "0.30000000000000004",
    "1.0e16",
    "16777217.0",
    "4294967296.0",
    "9007199254740993.0",
    "(-1.0e300)",
];
/// Some an `F32` tells apart.
const NARROW_DECIMALS: [&str; 8] = [
    "(-0.0)",
    "1.0",
    "(-1.5)",
    "0.1",
    "2.5",
    "16777217.0",
    "4294967296.0",
    "1.0e-40",
];

const NAMED_FLOATS: [&str; 9] = [
    "{T}.nan",
    "{T}.infinity",
    "(-{T}.infinity)",
    "{T}.largest",
    "{T}.epsilon",
    "{T}.smallest_normal",
    "{T}.smallest_subnormal",
    "(-{T}.smallest_subnormal)",
    "{T}.pi",
];

impl Generator {
    /// A numeral for a `Nat` or a word. Many are near one of [`EDGES`].
    pub(super) fn number(&mut self, ty: &Ty) -> u128 {
        let value = match self.rng.below(10) {
            0..=3 => u128::try_from(self.rng.below(20)).expect("a small number"),
            4..=7 => {
                let edge = 1_u128 << *self.rng.pick(&EDGES);
                let near = [edge - 1, edge, edge + 1, edge - 2, edge / 2 * 3];
                *self.rng.pick(&near)
            }
            8 => u128::from(self.rng.next() >> self.rng.below(64)),
            _ => *self.rng.pick(&MODULI),
        };
        match ty {
            Ty::Word(word) => value & ((1 << word.bits()) - 1),
            _ => value,
        }
    }

    /// A float at an edge of its format or a plain one, a tenth of which no
    /// format holds exactly, or any pattern of bits.
    pub(super) fn float(&mut self, float: Float) -> Expr {
        let ty = Ty::Float(float);
        match (self.rng.below(10), float) {
            (0..=3, _) => Expr::apply(ty, self.rng.pick(&NAMED_FLOATS), Vec::new()),
            (4, _) => {
                let word = match float {
                    Float::F32 => Word::U32,
                    Float::F64 => Word::U64,
                };
                let bits = u128::from(self.rng.next()) & ((1 << word.bits()) - 1);
                let bits = Expr::number(Ty::Word(word), bits);
                Expr::apply(ty, "{T}.of_bits({0})", vec![bits])
            }
            (_, Float::F64) => Expr::apply(ty, self.rng.pick(&DECIMALS), Vec::new()),
            (_, Float::F32) => {
                let near = Expr::apply(
                    Ty::Float(Float::F64),
                    self.rng.pick(&NARROW_DECIMALS),
                    Vec::new(),
                );
                Expr::apply(ty, "F32.round_of_f64({0})", vec![near])
            }
        }
    }

    /// A number the program's size takes to either side of an edge, so that
    /// no pass knows which.
    pub(super) fn near_edge(&mut self, ty: &Ty, scope: &Scope) -> Option<Expr> {
        let small = self.small_variable(scope)?;
        let template = *self.rng.pick(&[
            "({0} + {1})",
            "({1} - {0})",
            "({1} / ({0} + 1))",
            "(if {0} % 2 == 0 then {0} + {1} else {0})",
            "(if {0} % 3 == 1 then {0} else {1} - {0})",
        ]);
        let edge = if self.rng.chance(15) {
            Expr::apply(Ty::Nat, self.rng.pick(&HUGE), Vec::new())
        } else {
            let edge = 1_u128 << *self.rng.pick(&EDGES);
            let below = u128::from(self.rng.next() % 8);
            Expr::number(Ty::Nat, edge - below)
        };
        let edge = Expr::apply(Ty::Nat, template, vec![small, edge]);
        Some(match ty {
            Ty::Word(_) => Expr::apply(ty.clone(), "{T}.wrap({0})", vec![edge]),
            Ty::Int if self.rng.chance(50) => {
                Expr::apply(Ty::Int, "(-Int.of_nat({0}))", vec![edge])
            }
            Ty::Int => Expr::apply(Ty::Int, "Int.of_nat({0})", vec![edge]),
            _ => edge,
        })
    }

    /// Half of these strings are near the length that a list's slot can hold
    /// inline. The others are near a length at which a buffer grows.
    pub(super) fn text(&mut self) -> &'static str {
        if self.rng.chance(50) {
            texts::NEAR_INLINE[self.rng.below(texts::NEAR_INLINE.len())]
        } else {
            TEXTS[self.rng.below(TEXTS.len())]
        }
    }

    /// Combines a number above 32 bits with one that fits in a word, such as a
    /// length. If a target wrongly computes the result in a 32-bit word, the
    /// wide number loses its upper bits.
    pub(super) fn wide_with_word(&mut self, scope: &Scope, depth: usize) -> Expr {
        const WIDE: [u128; 6] = [
            (1 << 32) + 1,
            6_870_046_360,
            (1 << 33) - 1,
            (1 << 47) + 5,
            (1 << 63) + 7,
            (1 << 64) - 1,
        ];
        const JOINED: [&str; 8] = [
            "({0} | {1})",
            "({0} + {1})",
            "({0} ^ {1})",
            "({0} & {1})",
            "({0} - {1})",
            "({0} * {1})",
            "({0} % {1})",
            "{0}.max({1})",
        ];
        // Either operand may be the right side of `&` or `|`.
        let narrow = self.word_sized(&scope.guard(), depth.saturating_sub(1));
        let wide = Expr::number(Ty::Nat, *self.rng.pick(&WIDE));
        let mut operands = vec![wide, narrow];
        if self.rng.chance(30) {
            operands.reverse();
        }
        let joined = JOINED[self.rng.below(JOINED.len())];
        Expr::apply(Ty::Nat, joined, operands)
    }

    /// A `Nat` that fits in a word: the size of a list, or the value of a word.
    fn word_sized(&mut self, scope: &Scope, depth: usize) -> Expr {
        match self.rng.below(3) {
            0 => {
                let count = self.count(scope, depth);
                let range = Expr::apply(Ty::list(Ty::Nat), "List.range({0})", vec![count]);
                Expr::apply(Ty::Nat, "{0}.size()", vec![range])
            }
            1 => {
                let word = Ty::Word(self.types().word());
                let word = self.expr(&word, scope, depth);
                Expr::apply(Ty::Nat, "{0}.to_nat()", vec![word])
            }
            _ => {
                let list = Ty::list(self.types().element());
                let list = self.expr(&list, scope, depth);
                Expr::apply(Ty::Nat, "{0}.size()", vec![list])
            }
        }
    }

    fn small_variable(&mut self, scope: &Scope) -> Option<Expr> {
        if scope.small.is_empty() {
            return None;
        }
        let name: &String = self.rng.pick(&scope.small);
        Some(Expr::var(name, Ty::Nat))
    }

    /// Any number, reduced below one of `bounds`.
    fn reduced(&mut self, bounds: &[u128], scope: &Scope, depth: usize) -> Expr {
        let any = self.expr(&Ty::Nat, scope, depth.min(2));
        let bound = Expr::number(Ty::Nat, *self.rng.pick(bounds));
        Expr::apply(Ty::Nat, "({0} % {1})", vec![any, bound])
    }

    /// The length of a list to build. Outside a loop it's often the program's
    /// size or near it. Inside a loop it's small.
    pub(super) fn count(&mut self, scope: &Scope, depth: usize) -> Expr {
        let few = Expr::number(Ty::Nat, LENGTHS[self.rng.below(5 - scope.loops.min(2))]);
        if scope.loops > 1 || (scope.loops == 1 && self.rng.chance(70)) {
            return if self.rng.chance(60) {
                few
            } else {
                self.reduced(&[2, 3, 5], scope, depth)
            };
        }
        let Some(size) = self.small_variable(scope) else {
            return self.reduced(&[2, 9, 17, 33], scope, depth);
        };
        let other = Expr::number(Ty::Nat, 1 + u128::from(self.rng.next() % 3));
        match self.rng.below(8) {
            0 | 1 => size,
            2 => Expr::apply(Ty::Nat, "({0} + {1})", vec![size, other]),
            3 => Expr::apply(Ty::Nat, "({0} / {1})", vec![size, other]),
            4 => Expr::apply(Ty::Nat, "({0} * {1})", vec![size, other]),
            5 => self.grown_length(),
            _ => self.reduced(&[2, 9, 17, 33], scope, depth),
        }
    }

    pub(super) fn grown_length(&mut self) -> Expr {
        Expr::number(Ty::Nat, *self.rng.pick(&GROWN))
    }

    /// A position in a list: often at its end or past it.
    pub(super) fn index(&mut self, scope: &Scope, depth: usize) -> Expr {
        match (self.rng.below(4), self.small_variable(scope)) {
            (0, Some(small)) => small,
            (0 | 1, _) => Expr::number(Ty::Nat, *self.rng.pick(&LENGTHS)),
            (2, _) => self.reduced(&[2, 5, 9, 17, 33], scope, depth),
            _ => self.expr(&Ty::Nat, scope, depth.min(1)),
        }
    }

    /// A number of bits to shift by. Many are near the width of a word.
    pub(super) fn amount(&mut self, scope: &Scope, depth: usize) -> Expr {
        const AMOUNTS: [u128; 14] = [0, 1, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64];
        if self.rng.chance(70) {
            Expr::number(Ty::Nat, *self.rng.pick(&AMOUNTS))
        } else {
            self.reduced(&[9, 17, 33, 66], scope, depth)
        }
    }

    /// Usually reduces a `Nat` that could be far larger than its operands, so
    /// that numbers stay a few words long.
    pub(super) fn kept_small(&mut self, made: Expr) -> Expr {
        let Kind::Apply(template, _) = &made.kind else {
            return made;
        };
        let multiplies = ["({0} * {1})", "{0}.shift_left({1})", "{0}.pow({1} % 4)"];
        let chance = if multiplies.contains(template) { 60 } else { 5 };
        if made.ty == Ty::Nat && self.rng.chance(chance) {
            self.bounded(made)
        } else {
            made
        }
    }

    /// Limits `value`, a `Nat`, to a bound with `%` or `min`.
    pub(super) fn bounded(&mut self, value: Expr) -> Expr {
        let bound = Expr::number(Ty::Nat, *self.rng.pick(&MODULI));
        let template = if self.rng.chance(85) {
            "({0} % {1})"
        } else {
            "{0}.min({1})"
        };
        Expr::apply(Ty::Nat, template, vec![value, bound])
    }
}
