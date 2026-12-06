use super::{
    A, Binary, Builder, Carry, DigitTail, Direction, FunctionId, Program, Run, Runs, Storage,
    ValueId, W, add, carried_on, declare, digit_address, eq, first_digit, handle, length, lt,
    mul_wide, number, promotion, read_digit, set_length, small, sub, write_digit,
};

/// The quotient of the two digits `high:low` by `divisor`, whose top bit
/// is set and which is more than `high`, so that the quotient is a digit:
/// Hacker's Delight's `divlu`, a half digit at a time, so that nothing it
/// divides or multiplies is wider than a word.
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
        let halves = (upper, lower);
        let q1 = half_quotient(b, (high, first), halves, bits);
        // What is left is less than the divisor, so the word it wraps to
        // is exactly it.
        let lifted = b.shift(W, Direction::Up, high, bits);
        let lifted = add(b, lifted, first);
        let taken = b.binary(Binary::Mul, q1, divisor);
        let rest = sub(b, lifted, taken);
        let q0 = half_quotient(b, (rest, second), halves, bits);
        let q = b.shift(W, Direction::Up, q1, bits);
        let q = add(b, q, q0);
        b.ret(&[q]);
    });
    f
}

/// One half digit of `divlu`'s quotient: `high` and the next half digit
/// `next`, divided by the divisor's halves. The estimate from the upper
/// half alone is too big by two at most, and is brought down while it is
/// at least a half digit's base or its product with the lower half passes
/// what is left.
fn half_quotient(
    b: &mut Builder<'_>,
    (high, next): (ValueId, ValueId),
    (upper, lower): (ValueId, ValueId),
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
                // `r` is below the base here, so this is a word.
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

/// The power of two taking `top`, a digit that is not nought, to one whose
/// top bit is set: what both operands of a division are scaled by.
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

/// Knuth's estimate of the quotient digit at `j`: the top two digits there
/// of the remainder `u`, divided by the divisor `v`'s top digit, then
/// brought down while its product with `v`'s next digit passes what the
/// three top digits of `u` leave. It is then at most one too big. Each
/// digit is read as the digit of the number scaled by `pow`, the power of
/// two setting `v`'s top bit, which is what makes the estimate close; the
/// numbers themselves are left as they are, as what is taken from one
/// scaled is what is taken from it unscaled, scaled.
fn estimating(p: &mut Program, divide: FunctionId, half: u64, word: usize) -> FunctionId {
    let f = declare(p, "nat.estimate", &[A, A, W, W], &[W]);
    p.define(f, |b, args| {
        let (u, v, j, pow) = (args[0], args[1], args[2], args[3]);
        let worth = worth(b, half, pow);
        let scaled = |b: &mut Builder<'_>, x, i| scaled_digit(b, (x, i), (pow, worth), word);
        let n = length(b, v);
        let one = number(b, 1);
        let at = add(b, j, n);
        let u2 = scaled(b, u, at);
        let at = sub(b, at, one);
        let u1 = scaled(b, u, at);
        let top = sub(b, n, one);
        let v1 = scaled(b, v, top);
        let [q, r, over] = first_estimate(b, divide, (u2, u1, v1), word);
        // A remainder past a digit, or no next digit, settles it.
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
        let q = corrected(b, [q, r], (v1, v2, u0));
        b.ret(&[q]);
    });
    f
}

/// The estimate from the top two digits `u2:u1` of what is left and the
/// top digit `v1` of the divisor, the remainder it leaves, and one where
/// that remainder is past a digit. The top digit of what is left is at most
/// the divisor's; where it is the divisor's, the quotient digit is the
/// largest there is.
fn first_estimate(
    b: &mut Builder<'_>,
    divide: FunctionId,
    (u2, u1, v1): (ValueId, ValueId, ValueId),
    word: usize,
) -> [ValueId; 3] {
    let below = lt(b, u2, v1);
    // Two values cross the edge, which is all the narrowest target carries.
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
    // Only the largest estimate's remainder can pass a digit: `u1 + v1`
    // wrapping, which leaves less than `u1`.
    let wrapped = lt(b, r, u1);
    let one = number(b, 1);
    let largest = sub(b, one, below);
    let over = b.binary(Binary::Mul, wrapped, largest);
    [q, r, over]
}

/// The estimate, and `r` it leaves, as `start` holds them, brought down while its product with the
/// divisor's next digit `v2` passes `r` and the next digit `u0` of what is
/// left, or until `r` passes a digit. Twice at most.
fn corrected(
    b: &mut Builder<'_>,
    start: [ValueId; 2],
    (v1, v2, u0): (ValueId, ValueId, ValueId),
) -> ValueId {
    b.loop_(&start, &[W], |b, state| {
        let (q, r) = (state[0], state[1]);
        let (low, high) = mul_wide(b, q, v2);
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

/// The routines one quotient digit of a long division calls.
#[derive(Clone, Copy)]
struct Steps {
    estimate: FunctionId,
    runs: Runs,
}

/// The quotient digit at `j` of dividing `u` by `v`, whose digits are
/// read scaled by `pow`, taking that many `v` from `u`, as Knuth's
/// algorithm D does.
fn quotient_digit(
    b: &mut Builder<'_>,
    steps: Steps,
    (u, v, j, pow): (ValueId, ValueId, ValueId, ValueId),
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
    // Taking too much leaves the top digit short; the estimate was one too
    // big, and one `v` goes back.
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

/// What every division shares: dividing two digits by one, the power of
/// two that sets a digit's top bit, and short division by one digit.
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
            short: short_division(p, storage, (normal, two_by_one)),
        }
    }
}

/// Division by one digit, `d`, a digit of the quotient at a time from the
/// top: the dividend is scaled as it is read, each digit from itself and
/// the one below, so nothing but the quotient is allocated, and nothing at
/// all for a remainder. This is what writing a number in decimal asks.
fn short_division(
    p: &mut Program,
    storage: Storage,
    (normal, divide): (FunctionId, FunctionId),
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
        let q = quotient_room(b, alloc, (a, remainder));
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
                // What is left, scaled back: a word, held as a natural.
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

/// Answer nought where `a` is an object with no digits, which is nought,
/// and so is all it divides to.
fn zero_if_empty(b: &mut Builder<'_>, a: ValueId) {
    let len = length(b, a);
    let zero = number(b, 0);
    let empty = eq(b, len, zero);
    b.exit_if(empty, |b| {
        let none = small(b, 0);
        b.ret(&[none]);
    });
}

/// Room for the quotient of dividing `a`, as many digits as it has, where
/// more than the `remainder` is wanted; otherwise an immediate nothing
/// writes to.
fn quotient_room(
    b: &mut Builder<'_>,
    alloc: FunctionId,
    (a, remainder): (ValueId, ValueId),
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

/// What a short division's loop reads and writes: the dividend `a`, the quotient
/// `q` it writes unless it wants only the `remainder`, the power `pow` the
/// digit was scaled by, what a digit is `worth` in the next one up, and the
/// scaled `divisor`.
#[derive(Clone, Copy)]
struct Shortened {
    a: ValueId,
    q: ValueId,
    remainder: ValueId,
    pow: ValueId,
    worth: ValueId,
    divisor: ValueId,
}

/// A short division's digits, from the top: what is left of the scaled
/// dividend at the end.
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
        let digit = scaled_digit(b, (a, i), (pow, worth), word);
        let quotient = b.call_one(divide, &[r, digit, divisor]);
        let taken = b.binary(Binary::Mul, quotient, divisor);
        let r = sub(b, digit, taken);
        b.unless(remainder, |b| {
            write_digit(b, q, i, quotient, word);
        });
        b.continue_(&[i, r]);
    })[0]
}

/// Digit `i` of `a` scaled by `pow`: its own bits moved up, and the top
/// bits of the digit below moved in, which dividing that by `worth` gives.
fn scaled_digit(
    b: &mut Builder<'_>,
    (a, i): (ValueId, ValueId),
    (pow, worth): (ValueId, ValueId),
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

/// What a digit is worth in the one below it once both are scaled by
/// `pow`, a power of two: the base over `pow`. Where `pow` is one that is
/// the base, which wraps to nought, and a quotient by nought is nought, so
/// nothing moves between digits, as nothing should.
fn worth(b: &mut Builder<'_>, half: u64, pow: ValueId) -> ValueId {
    let top = number(b, half);
    let two = number(b, 2);
    let worth = b.binary(Binary::Div, top, pow);
    b.binary(Binary::Mul, worth, two)
}

/// Long division a digit at a time, each quotient digit estimated from the
/// top digits of both operands as scaled by the power of two setting the
/// divisor's top bit, and taken from what is left of the dividend as it
/// is: so the divisor is read where it lies, and what is left at the end
/// is the remainder.
#[expect(
    clippy::too_many_lines,
    reason = "one generated div/mod routine and its scratch lifetimes"
)]
pub(super) fn division(
    p: &mut Program,
    storage: Storage,
    (compare, retain): (FunctionId, FunctionId),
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
        // Both trivial paths borrow `a` and must create an owned result.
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
        // What is left of `a`, with a digit past its own, nought, for the
        // digit scaling moves its top bits into.
        // `la+1` cannot overflow: a valid object also has its header.
        let cap = add(b, la, one);
        let u = b.call_one(alloc, &[cap]);
        copied(b, storage.runs, (u, a), word);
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
            let digit = quotient_digit(b, steps, (u, v, j, pow), word);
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

/// The digits of `a` written to `out`: by the run writing a product, times
/// one, where the target provides it, and a digit a step otherwise.
fn copied(b: &mut Builder<'_>, runs: Runs, (out, a): (ValueId, ValueId), word: usize) {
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
