use super::{
    A, Binary, Builder, Carry, DigitTail, Direction, FunctionId, Program, Run, Runs, Storage,
    ValueId, W, add, carried_on, declare, digit_address, eq, first_digit, handle, length, lt,
    mul_wide, number, promotion, read_digit, set_length, small, sub, write_digit,
};

#[derive(Clone, Copy)]
struct Scaling {
    factor: ValueId,
    carry: ValueId,
}

struct QuotientPosition {
    dividend: ValueId,
    divisor: ValueId,
    index: ValueId,
    factor: ValueId,
}

/// Divides two words by one. The divisor must be normalized, which means that
/// its highest bit is set.
fn dividing_word(p: &mut Program, word: usize) -> FunctionId {
    let bits = u16::try_from(word * 4).expect("half a word's bits fit u16");
    let f = declare(p, "nat.divide_word", &[W, W, W], &[W]);
    p.define(f, |b, args| {
        let (high, low, divisor) = (args[0], args[1], args[2]);
        let base = number(b, 1 << bits);
        let upper = b.shift(W, Direction::Down, divisor, bits);
        let lower = b.binary(Binary::Mod, divisor, base);
        let first = b.shift(W, Direction::Down, low, bits);
        let second = b.binary(Binary::Mod, low, base);
        let halves = DivisorHalves { upper, lower };
        let q1 = half_quotient(b, high, first, halves, bits);
        // The remainder is below the divisor, so it fits in a word.
        let lifted = b.shift(W, Direction::Up, high, bits);
        let lifted = add(b, lifted, first);
        let taken = b.binary(Binary::Mul, q1, divisor);
        let rest = sub(b, lifted, taken);
        let q0 = half_quotient(b, rest, second, halves, bits);
        let q = b.shift(W, Direction::Up, q1, bits);
        let q = add(b, q, q0);
        b.ret(&[q]);
    });
    f
}

#[derive(Clone, Copy)]
struct DivisorHalves {
    upper: ValueId,
    lower: ValueId,
}

/// Returns one half-word digit of a quotient. It is estimated from the upper
/// half of the divisor and then corrected with the lower half.
fn half_quotient(
    b: &mut Builder<'_>,
    high: ValueId,
    next: ValueId,
    DivisorHalves { upper, lower }: DivisorHalves,
    bits: u16,
) -> ValueId {
    let base = number(b, 1 << bits);
    let guess = b.binary(Binary::Div, high, upper);
    let product = b.binary(Binary::Mul, guess, upper);
    let rest = sub(b, high, product);
    b.loop_(&[guess, rest], &[W], |b, state| {
        let (q, r) = (state[0], state[1]);
        let most = number(b, (1 << bits) - 1);
        let wide = lt(b, most, q);
        let over = b.if_(
            wide,
            &[W],
            |b| {
                let yes = number(b, 1);
                b.yield_(&[yes]);
            },
            |b| {
                let product = b.binary(Binary::Mul, q, lower);
                let lifted = b.shift(W, Direction::Up, r, bits);
                let lifted = add(b, lifted, next);
                let over = lt(b, lifted, product);
                b.yield_(&[over]);
            },
        )[0];
        let one = number(b, 1);
        let fine = lt(b, over, one);
        b.exit_if(fine, |b| b.break_(&[q]));
        let q = sub(b, q, one);
        let r = add(b, r, upper);
        let small = lt(b, r, base);
        b.if_(small, &[], |b| b.continue_(&[q, r]), |b| b.break_(&[q]));
    })[0]
}

/// Returns the power of two that normalizes a divisor's top digit, which must
/// not be zero.
fn normalizing(p: &mut Program, half: u64) -> FunctionId {
    let f = declare(p, "nat.normal", &[W], &[W]);
    p.define(f, |b, args| {
        let one = number(b, 1);
        let two = number(b, 2);
        let pow = b.loop_(&[one, args[0]], &[W], |b, state| {
            let (pow, x) = (state[0], state[1]);
            let below = number(b, half - 1);
            let set = lt(b, below, x);
            b.exit_if(set, |b| b.break_(&[pow]));
            let pow = b.binary(Binary::Mul, pow, two);
            let x = b.binary(Binary::Mul, x, two);
            b.continue_(&[pow, x]);
        })[0];
        b.ret(&[pow]);
    });
    f
}

/// Estimates a digit of the quotient from the top two digits of the dividend,
/// as Knuth's algorithm D does.
fn estimating(p: &mut Program, divide: FunctionId, half: u64, word: usize) -> FunctionId {
    let f = declare(p, "nat.estimate", &[A, A, W, W], &[W]);
    p.define(f, |b, args| {
        let (u, v, j, pow) = (args[0], args[1], args[2], args[3]);
        let worth = worth(b, half, pow);
        let scaled = |b: &mut Builder<'_>, x, i| {
            scaled_digit(
                b,
                x,
                i,
                Scaling {
                    factor: pow,
                    carry: worth,
                },
                word,
            )
        };
        let n = length(b, v);
        let one = number(b, 1);
        let at = add(b, j, n);
        let u2 = scaled(b, u, at);
        let at = sub(b, at, one);
        let u1 = scaled(b, u, at);
        let top = sub(b, n, one);
        let v1 = scaled(b, v, top);
        let [q, r, over] = first_estimate(b, divide, u2, u1, v1, word);
        let two = number(b, 2);
        let short = lt(b, n, two);
        let settled = add(b, over, short);
        let zero = number(b, 0);
        let open = eq(b, settled, zero);
        b.exit_unless(open, |b| b.ret(&[q]));
        let next = sub(b, top, one);
        let v2 = scaled(b, v, next);
        let at = sub(b, at, one);
        let u0 = scaled(b, u, at);
        let q = corrected(b, [q, r], v1, v2, u0);
        b.ret(&[q]);
    });
    f
}

/// Returns the estimate, its remainder, and whether that remainder overflowed a
/// digit. The divisor's top digit `v1` must be normalized.
fn first_estimate(
    b: &mut Builder<'_>,
    divide: FunctionId,
    u2: ValueId,
    u1: ValueId,
    v1: ValueId,
    word: usize,
) -> [ValueId; 3] {
    let below = lt(b, u2, v1);
    // The narrowest target can only carry two values out of a branch.
    let start = b.if_(
        below,
        &[W, W],
        |b| {
            let q = b.call_one(divide, &[u2, u1, v1]);
            let taken = b.binary(Binary::Mul, q, v1);
            let r = sub(b, u1, taken);
            b.yield_(&[q, r]);
        },
        |b| {
            let q = number(b, u64::MAX >> (64 - 8 * word));
            let r = add(b, u1, v1);
            b.yield_(&[q, r]);
        },
    );
    let (q, r) = (start[0], start[1]);
    // Only the largest possible estimate can leave a remainder wider than a
    // digit.
    let wrapped = lt(b, r, u1);
    let one = number(b, 1);
    let largest = sub(b, one, below);
    let over = b.binary(Binary::Mul, wrapped, largest);
    [q, r, over]
}

/// Corrects the estimate with the divisor's next digit.
fn corrected(
    b: &mut Builder<'_>,
    start: [ValueId; 2],
    v1: ValueId,
    v2: ValueId,
    u0: ValueId,
) -> ValueId {
    b.loop_(&start, &[W], |b, state| {
        let (q, r) = (state[0], state[1]);
        let crate::ir::digits::WideProduct { low, high } = mul_wide(b, q, v2);
        let past = lt(b, r, high);
        let level = eq(b, high, r);
        let low_past = lt(b, u0, low);
        let level_past = b.binary(Binary::Mul, level, low_past);
        let over = add(b, past, level_past);
        let one = number(b, 1);
        let fine = lt(b, over, one);
        b.exit_if(fine, |b| b.break_(&[q]));
        let q = sub(b, q, one);
        let grown = add(b, r, v1);
        let wrapped = lt(b, grown, r);
        b.if_(
            wrapped,
            &[],
            |b| b.break_(&[q]),
            |b| b.continue_(&[q, grown]),
        );
    })[0]
}

#[derive(Clone, Copy)]
struct Steps {
    estimate: FunctionId,
    runs: Runs,
}

/// Computes one digit of the quotient, and subtracts that multiple of the
/// divisor from the dividend.
fn quotient_digit(
    b: &mut Builder<'_>,
    steps: Steps,
    QuotientPosition {
        dividend: u,
        divisor: v,
        index: j,
        factor: pow,
    }: QuotientPosition,
    word: usize,
) -> ValueId {
    let q = b.call_one(steps.estimate, &[u, v, j, pow]);
    let n = length(b, v);
    let at = digit_address(b, u, j, word);
    let from = first_digit(b, v, word);
    let carry = steps.runs.call(b, Run::MulSub, [at, from, n, q]);
    let top = add(b, j, n);
    let x = read_digit(b, u, top, word);
    let rest = sub(b, x, carry);
    write_digit(b, u, top, rest, word);
    // If the top digit has to borrow, the estimate was one too high.
    let short = lt(b, x, carry);
    b.if_(
        short,
        &[W],
        |b| {
            let carry = steps.runs.call(b, Run::Add, [at, at, from, n]);
            let x = read_digit(b, u, top, word);
            let x = add(b, x, carry);
            write_digit(b, u, top, x, word);
            let one = number(b, 1);
            let q = sub(b, q, one);
            b.yield_(&[q]);
        },
        |b| b.yield_(&[q]),
    )[0]
}

#[derive(Clone, Copy)]
pub(super) struct Divisions {
    two_by_one: FunctionId,
    normal: FunctionId,
    pub(super) short: FunctionId,
}

impl Divisions {
    pub(super) fn append(p: &mut Program, storage: Storage) -> Self {
        let two_by_one = dividing_word(p, storage.word);
        let normal = normalizing(p, storage.half);
        Self {
            two_by_one,
            normal,
            short: short_division(p, storage, normal, two_by_one),
        }
    }
}

/// Divides by a single digit. It only allocates a quotient if the caller wants
/// one.
fn short_division(
    p: &mut Program,
    storage: Storage,
    normal: FunctionId,
    divide: FunctionId,
) -> FunctionId {
    let Storage {
        alloc,
        finish,
        word,
        half,
        ..
    } = storage;
    let from_word = promotion(p, storage);
    let f = declare(p, "nat.divide_short", &[A, W, W], &[A]);
    p.define(f, |b, args| {
        let (a, d, remainder) = (args[0], args[1], args[2]);
        zero_if_empty(b, a);
        let pow = b.call_one(normal, &[d]);
        let q = quotient_room(b, alloc, a, remainder);
        let short = Shortened {
            a,
            q,
            remainder,
            pow,
            worth: worth(b, half, pow),
            divisor: b.binary(Binary::Mul, d, pow),
        };
        let r = short_digits(b, short, divide, word);
        let out = b.if_(
            remainder,
            &[A],
            |b| {
                let r = b.binary(Binary::Div, r, pow);
                let out = b.call_one(from_word, &[r]);
                b.yield_(&[out]);
            },
            |b| {
                let out = b.call_one(finish, &[q]);
                b.yield_(&[out]);
            },
        )[0];
        b.ret(&[out]);
    });
    f
}

/// A natural without digits is zero, so the result is zero too.
fn zero_if_empty(b: &mut Builder<'_>, a: ValueId) {
    let len = length(b, a);
    let zero = number(b, 0);
    let empty = eq(b, len, zero);
    b.exit_if(empty, |b| {
        let none = small(b, 0);
        b.ret(&[none]);
    });
}

/// Allocates the quotient, unless only the remainder is wanted. It has at most
/// as many digits as the dividend.
fn quotient_room(
    b: &mut Builder<'_>,
    alloc: FunctionId,
    a: ValueId,
    remainder: ValueId,
) -> ValueId {
    b.if_(
        remainder,
        &[A],
        |b| {
            let none = small(b, 0);
            b.yield_(&[none]);
        },
        |b| {
            let len = length(b, a);
            let q = b.call_one(alloc, &[len]);
            b.yield_(&[q]);
        },
    )[0]
}

#[derive(Clone, Copy)]
struct Shortened {
    a: ValueId,
    q: ValueId,
    remainder: ValueId,
    pow: ValueId,
    worth: ValueId,
    divisor: ValueId,
}

/// Divides digit by digit from the top. Returns the scaled remainder, which
/// fits in a word.
fn short_digits(b: &mut Builder<'_>, short: Shortened, divide: FunctionId, word: usize) -> ValueId {
    let Shortened {
        a,
        q,
        remainder,
        pow,
        worth,
        divisor,
    } = short;
    let len = length(b, a);
    let zero = number(b, 0);
    let one = number(b, 1);
    let last = sub(b, len, one);
    let x = read_digit(b, a, last, word);
    let first = b.binary(Binary::Div, x, worth);
    b.loop_(&[len, first], &[W], |b, state| {
        let (n, r) = (state[0], state[1]);
        let done = eq(b, n, zero);
        b.exit_if(done, |b| b.break_(&[r]));
        let i = sub(b, n, one);
        let digit = scaled_digit(
            b,
            a,
            i,
            Scaling {
                factor: pow,
                carry: worth,
            },
            word,
        );
        let quotient = b.call_one(divide, &[r, digit, divisor]);
        let taken = b.binary(Binary::Mul, quotient, divisor);
        let r = sub(b, digit, taken);
        b.unless(remainder, |b| {
            write_digit(b, q, i, quotient, word);
        });
        b.continue_(&[i, r]);
    })[0]
}

/// Returns a digit of `a * pow`, computed from two neighboring digits, so the
/// product is never stored.
fn scaled_digit(
    b: &mut Builder<'_>,
    a: ValueId,
    i: ValueId,
    Scaling {
        factor: pow,
        carry: worth,
    }: Scaling,
    word: usize,
) -> ValueId {
    let x = read_digit(b, a, i, word);
    let moved = b.binary(Binary::Mul, x, pow);
    let zero = number(b, 0);
    let bottom = eq(b, i, zero);
    let below = b.if_(
        bottom,
        &[W],
        |b| b.yield_(&[zero]),
        |b| {
            let one = number(b, 1);
            let lower = sub(b, i, one);
            let y = read_digit(b, a, lower, word);
            let up = b.binary(Binary::Div, y, worth);
            b.yield_(&[up]);
        },
    )[0];
    add(b, moved, below)
}

/// Returns the word's base divided by `pow`. Dividing a digit by this gives the
/// bits that scaling moves into the next digit. If `pow` is one, this wraps to
/// zero, and dividing by zero gives zero.
fn worth(b: &mut Builder<'_>, half: u64, pow: ValueId) -> ValueId {
    let top = number(b, half);
    let two = number(b, 2);
    let worth = b.binary(Binary::Div, top, pow);
    b.binary(Binary::Mul, worth, two)
}

/// Divides by a number of several digits, using Knuth's algorithm D.
#[expect(
    clippy::too_many_lines,
    reason = "one generated div/mod routine and its scratch lifetimes"
)]
pub(super) fn division(
    p: &mut Program,
    storage: Storage,
    compare: FunctionId,
    retain: FunctionId,
    divisions: Divisions,
) -> FunctionId {
    let Storage {
        alloc,
        finish,
        word,
        half,
        release,
        ..
    } = storage;
    let Divisions {
        two_by_one,
        normal,
        short,
    } = divisions;
    let steps = Steps {
        estimate: estimating(p, two_by_one, half, word),
        runs: storage.runs,
    };
    let f = declare(p, "nat.divmod", &[A, A, W], &[A]);
    p.define(f, |b, args| {
        let a = args[0];
        let c = args[1];
        let remainder = args[2];
        let la = length(b, a);
        let lc = length(b, c);
        let nil = number(b, 0);
        let one = number(b, 1);
        let empty = eq(b, lc, nil);
        let order = b.call_one(compare, &[a, c]);
        let less = eq(b, order, nil);
        // The input is borrowed here, so returning it takes a claim.
        for trivial in [empty, less] {
            b.exit_if(trivial, |b| {
                let result = b.if_(
                    remainder,
                    &[A],
                    |b| {
                        let kept = b.call_one(retain, &[a]);
                        let kept = handle(b, kept);
                        b.yield_(&[kept]);
                    },
                    |b| {
                        let z = small(b, 0);
                        b.yield_(&[z]);
                    },
                )[0];
                b.ret(&[result]);
            });
        }
        let last = sub(b, lc, one);
        let top = read_digit(b, c, last, word);
        let single = eq(b, lc, one);
        b.exit_if(single, |b| {
            let out = b.call_one(short, &[a, top, remainder]);
            b.ret(&[out]);
        });
        let pow = b.call_one(normal, &[top]);
        let cap = add(b, la, one);
        let u = b.call_one(alloc, &[cap]);
        copied(b, storage.runs, u, a, word);
        write_digit(b, u, la, nil, word);
        let v = c;
        let count = sub(b, la, lc);
        let count = add(b, count, one);
        let q = b.call_one(alloc, &[count]);
        b.loop_(&[count], &[], |b, state| {
            let n = state[0];
            let done = eq(b, n, nil);
            b.exit_if(done, |b| b.break_(&[]));
            let j = sub(b, n, one);
            let digit = quotient_digit(
                b,
                steps,
                QuotientPosition {
                    dividend: u,
                    divisor: v,
                    index: j,
                    factor: pow,
                },
                word,
            );
            write_digit(b, q, j, digit, word);
            b.continue_(&[j]);
        });
        let out = b.if_(
            remainder,
            &[A],
            |b| {
                b.call(release, &[q]);
                set_length(b, u, lc);
                let out = b.call_one(finish, &[u]);
                b.yield_(&[out]);
            },
            |b| {
                b.call(release, &[u]);
                let out = b.call_one(finish, &[q]);
                b.yield_(&[out]);
            },
        )[0];
        b.ret(&[out]);
    });
    f
}

/// Copies the digits of `a` to `out`. The caller adds one more digit, which
/// holds the carry when the dividend is scaled.
fn copied(b: &mut Builder<'_>, runs: Runs, out: ValueId, a: ValueId, word: usize) {
    let len = length(b, a);
    let nil = number(b, 0);
    if let Some(mul) = runs.provided(Run::Mul) {
        let one = number(b, 1);
        let [to, from] = [out, a].map(|x| first_digit(b, x, word));
        b.call(mul, &[to, from, len, one]);
    } else {
        carried_on(
            b,
            out,
            a,
            DigitTail {
                from: nil,
                len,
                carry: nil,
            },
            Carry::Add,
            word,
        );
    }
}

#[derive(Clone, Copy)]
pub(super) enum DivisionResult {
    Quotient,
    Remainder,
}
