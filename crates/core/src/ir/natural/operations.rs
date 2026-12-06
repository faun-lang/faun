use super::{
    A, Binary, Builder, Class, Direction, DivisionResult, FunctionId, Program, Run, Runs, Storage,
    ValueId, W, add, address, both_small, declare, digit_address, divide_by_zero_result, eq,
    handle, is_object, is_small, length, lt, number, object, read_digit, set_length, size64, small,
    small_word, sub, unwrapped, word_bits, write_digit,
};

/// The entries arithmetic calls: each answers what it can from immediates
/// alone, and hands anything else to the routine reading digits, with each
/// immediate in an object of its own for as long as that takes.
impl Storage {
    pub(super) fn sum(self, p: &mut Program, objects: FunctionId) -> FunctionId {
        let half = self.half;
        let f = declare(p, "nat.add", &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            both_small(b, a, c, |b, x, y| {
                // Each is below half a word, so their sum is below a word.
                let sum = add(b, x, y);
                let top = number(b, half);
                let fits = lt(b, sum, top);
                b.exit_if(fits, |b| {
                    let encoded = small_word(b, sum);
                    b.ret(&[encoded]);
                });
                b.yield_(&[]);
            });
            let out = self.through_scratch(b, objects, a, c);
            b.ret(&[out]);
        });
        f
    }

    /// A bitwise operation: of two immediates, the immediate of their
    /// numbers', which is below half a word as both are.
    pub(super) fn bitwise(
        self,
        p: &mut Program,
        objects: FunctionId,
        (op, name): (Binary, &str),
    ) -> FunctionId {
        let f = declare(p, &format!("nat.{name}"), &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            both_small(b, a, c, |b, x, y| {
                let result = b.binary(op, x, y);
                let encoded = small_word(b, result);
                b.ret(&[encoded]);
            });
            let out = self.through_scratch(b, objects, a, c);
            b.ret(&[out]);
        });
        f
    }

    /// A natural moved up or down by a natural number of places. An
    /// immediate moved down, or moved up while it stays below half a word,
    /// is a shift of the word holding it; anything else is a pass over its
    /// digits, a whole digit of the distance at a time and the rest a part
    /// of each digit carried into the next. A distance no immediate holds
    /// moves every bit of any number out, down, and up asks for more
    /// digits than any request may.
    pub(super) fn shift(
        self,
        p: &mut Program,
        objects: FunctionId,
        direction: Direction,
    ) -> FunctionId {
        let name = match direction {
            Direction::Up => "nat.shift_up",
            Direction::Down => "nat.shift_down",
        };
        let f = declare(p, name, &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, k) = (args[0], args[1]);
            let far = is_object(b, k);
            b.exit_if(far, |b| self.shift_far(b, direction, a));
            let k = unwrapped(b, k);
            let named = is_object(b, a);
            b.exit_unless(named, |b| {
                let x = unwrapped(b, a);
                self.shift_immediate(b, direction, x, k);
            });
            let out = self.shift_digits(b, objects, (a, named), k);
            b.ret(&[out]);
        });
        f
    }

    /// A natural moved by a distance no immediate holds: down, nought; up,
    /// nought if it is, and otherwise more digits than any request may ask
    /// for, which fails.
    fn shift_far(self, b: &mut Builder<'_>, direction: Direction, a: ValueId) {
        let zero = small(b, 0);
        if direction == Direction::Up {
            let none = eq(b, a, zero);
            b.exit_if(none, |b| b.ret(&[zero]));
            let most = number(b, u64::MAX >> (64 - word_bits(self.word)));
            let all = b.call_one(self.alloc, &[most]);
            b.ret(&[all]);
        } else {
            b.ret(&[zero]);
        }
    }

    /// `a` moved `k` places through its digits, a whole digit of `k` at a
    /// time and the rest in each digit, boxed for the routine where it is
    /// an immediate, as `named` says it is not.
    fn shift_digits(
        self,
        b: &mut Builder<'_>,
        objects: FunctionId,
        (a, named): (ValueId, ValueId),
        k: ValueId,
    ) -> ValueId {
        let bits = word_bits(self.word);
        let size = number(b, u64::from(bits));
        let whole = b.binary(Binary::Div, k, size);
        let part = b.binary(Binary::Mod, k, size);
        let part = b.convert(distance_class(bits), part);
        let encoded = b.if_(
            named,
            &[A],
            |b| {
                let at = object(b, a);
                b.yield_(&[at]);
            },
            |b| {
                let n = unwrapped(b, a);
                let at = b.call_one(self.boxed, &[n]);
                b.yield_(&[at]);
            },
        )[0];
        let out = b.call_one(objects, &[encoded, whole, part]);
        b.unless(named, |b| {
            b.call(self.release, &[encoded]);
        });
        out
    }

    /// An immediate's number `x` moved `k` places, answered where the
    /// answer is an immediate too, and left to the digits otherwise: down,
    /// always; up, while it stays below half a word, which is while `x` is
    /// no more than the most below it moved back down as far.
    fn shift_immediate(self, b: &mut Builder<'_>, direction: Direction, x: ValueId, k: ValueId) {
        let bits = word_bits(self.word);
        let narrow = distance_class(bits);
        let width = number(b, u64::from(bits));
        let near = lt(b, k, width);
        if direction == Direction::Down {
            let moved = shifted_down_within(b, x, k, (near, narrow));
            let encoded = small_word(b, moved);
            b.ret(&[encoded]);
            return;
        }
        let zero = number(b, 0);
        let none = eq(b, x, zero);
        b.exit_if(none, |b| {
            let encoded_zero = small(b, 0);
            b.ret(&[encoded_zero]);
        });
        b.exit_if(near, |b| {
            let by = b.convert(narrow, k);
            let top = number(b, self.half - 1);
            let room = b.binary(Binary::ShiftDown, top, by);
            let over = lt(b, room, x);
            b.exit_unless(over, |b| {
                let moved = b.binary(Binary::ShiftUp, x, by);
                let encoded = small_word(b, moved);
                b.ret(&[encoded]);
            });
            b.yield_(&[]);
        });
        b.yield_(&[]);
    }

    pub(super) fn difference(self, p: &mut Program, objects: FunctionId) -> FunctionId {
        let f = declare(p, "nat.sub", &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            let small_a = is_small(b, a);
            b.exit_if(small_a, |b| {
                both_small(b, a, c, |b, x, y| {
                    let rest = b.binary(Binary::Monus, x, y);
                    let encoded = small_word(b, rest);
                    b.ret(&[encoded]);
                });
                // An object is more than any immediate.
                let z = small(b, 0);
                b.ret(&[z]);
            });
            let out = self.through_scratch(b, objects, a, c);
            b.ret(&[out]);
        });
        f
    }

    pub(super) fn product(self, p: &mut Program, objects: FunctionId) -> FunctionId {
        let half = self.half;
        // Two numbers each below this multiply to one below half a word.
        let root = 1u64 << (half.trailing_zeros() / 2);
        let f = declare(p, "nat.mul", &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            both_small(b, a, c, |b, x, y| {
                let bound = number(b, root);
                let low_x = lt(b, x, bound);
                let both = b.both(low_x, |b| lt(b, y, bound));
                b.exit_if(both, |b| {
                    let product = b.binary(Binary::Mul, x, y);
                    let encoded = small_word(b, product);
                    b.ret(&[encoded]);
                });
                b.yield_(&[]);
            });
            // A product's rows are the first number's digits, each a call,
            // and a program writes a large number times a small one more
            // often than the other way round: the second's digits are the
            // rows, so that is a call or two of many steps.
            let out = self.through_scratch(b, objects, c, a);
            b.ret(&[out]);
        });
        f
    }

    pub(super) fn quotient(
        self,
        p: &mut Program,
        divmod: FunctionId,
        result: DivisionResult,
    ) -> FunctionId {
        let (name, mode) = match result {
            DivisionResult::Quotient => ("nat.div", 0),
            DivisionResult::Remainder => ("nat.mod", 1),
        };
        let f = declare(p, name, &[A, A], &[A]);
        p.define(f, |b, args| {
            let (a, c) = (args[0], args[1]);
            // Where the divisor is more than the dividend, the quotient is
            // nought and the remainder the dividend: an immediate divided by
            // an object, or anything by nought.
            let whole = |b: &mut Builder<'_>| {
                let out = match result {
                    DivisionResult::Quotient => small(b, 0),
                    DivisionResult::Remainder => a,
                };
                b.ret(&[out]);
            };
            let small_a = is_small(b, a);
            b.exit_if(small_a, |b| {
                both_small(b, a, c, |b, x, y| {
                    let nil = number(b, 0);
                    let divisor_is_zero = eq(b, y, nil);
                    b.exit_if(divisor_is_zero, |b| whole(b));
                    let op = match result {
                        DivisionResult::Quotient => Binary::Div,
                        DivisionResult::Remainder => Binary::Mod,
                    };
                    let out = b.binary(op, x, y);
                    let encoded = small_word(b, out);
                    b.ret(&[encoded]);
                });
                whole(b);
            });
            let mode = number(b, mode);
            let out = self.through_digits(b, divmod, a, c, &[mode]);
            b.ret(&[out]);
        });
        f
    }

    /// A quotient or remainder by `d`, a word: by nought as every division
    /// by nought answers, an immediate by the word's own division, and an
    /// object by short division. No long division is reached, so a program
    /// dividing only by words carries none.
    pub(super) fn by_word(
        p: &mut Program,
        short: FunctionId,
        result: DivisionResult,
        retain: FunctionId,
    ) -> FunctionId {
        let (name, mode, op) = match result {
            DivisionResult::Quotient => ("nat.div_word", 0, Binary::Div),
            DivisionResult::Remainder => ("nat.mod_word", 1, Binary::Mod),
        };
        let f = declare(p, name, &[A, W], &[A]);
        p.define(f, |b, args| {
            let (a, d) = (args[0], args[1]);
            let zero = number(b, 0);
            let divisor_is_zero = eq(b, d, zero);
            let small_a = is_small(b, a);
            b.exit_if(divisor_is_zero, |b| {
                let out = divide_by_zero_result(b, (a, small_a), result, retain);
                b.ret(&[out]);
            });
            b.exit_if(small_a, |b| {
                let x = unwrapped(b, a);
                let out = b.binary(op, x, d);
                let encoded = small_word(b, out);
                b.ret(&[encoded]);
            });
            let mode = number(b, mode);
            let at = object(b, a);
            let out = b.call_one(short, &[at, d, mode]);
            b.ret(&[out]);
        });
        f
    }

    /// Call a routine answering a new object with `a` and `c` as objects,
    /// writing whichever is an immediate into its scratch object, which no
    /// routine answers or keeps: nothing is allocated for it, and nothing
    /// given up after.
    fn through_scratch(
        self,
        b: &mut Builder<'_>,
        objects: FunctionId,
        a: ValueId,
        c: ValueId,
    ) -> ValueId {
        let word = self.word;
        let Some(scratch) = self.scratch else {
            return self.through_digits(b, objects, a, c, &[]);
        };
        let encoded = [(a, scratch[0]), (c, scratch[1])].map(|(value, scratch)| {
            let named = is_object(b, value);
            b.if_(
                named,
                &[A],
                |b| {
                    let at = object(b, value);
                    b.yield_(&[at]);
                },
                |b| {
                    let n = unwrapped(b, value);
                    let at = b.address_of(scratch);
                    let zero = number(b, 0);
                    write_digit(b, at, zero, n, word);
                    // Nought has no digits.
                    let len = lt(b, zero, n);
                    set_length(b, at, len);
                    b.yield_(&[at]);
                },
            )[0]
        });
        b.call_one(objects, &encoded)
    }

    /// Call a routine reading digits with `a` and `c` as objects, then
    /// `rest`, boxing whichever is an immediate and releasing that box
    /// afterwards.
    fn through_digits(
        self,
        b: &mut Builder<'_>,
        objects: FunctionId,
        a: ValueId,
        c: ValueId,
        rest: &[ValueId],
    ) -> ValueId {
        let (boxed, release) = (self.boxed, self.release);
        let encoded = [a, c].map(|value| {
            let named = is_object(b, value);
            let object = b.if_(
                named,
                &[A],
                |b| {
                    let at = object(b, value);
                    b.yield_(&[at]);
                },
                |b| {
                    let n = unwrapped(b, value);
                    let object = b.call_one(boxed, &[n]);
                    b.yield_(&[object]);
                },
            )[0];
            (named, object)
        });
        let mut args = vec![encoded[0].1, encoded[1].1];
        args.extend_from_slice(rest);
        let out = b.call_one(objects, &args);
        for (named, object) in encoded {
            b.unless(named, |b| {
                b.call(release, &[object]);
            });
        }
        out
    }
}

pub(super) fn digit_reader(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.digit", &[A, W], &[W]);
    p.define(f, |b, args| {
        let len = length(b, args[0]);
        let inside = lt(b, args[1], len);
        let value = b.if_(
            inside,
            &[W],
            |b| {
                let digit = read_digit(b, args[0], args[1], word);
                b.yield_(&[digit]);
            },
            |b| {
                let zero = number(b, 0);
                b.yield_(&[zero]);
            },
        )[0];
        b.ret(&[value]);
    });
    f
}

pub(super) fn trimming(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.trim", &[A], &[]);
    p.define(f, |b, args| {
        let a = args[0];
        let len = length(b, a);
        let zero = number(b, 0);
        let one = number(b, 1);
        let n = b.loop_(&[len], &[W], |b, state| {
            let n = state[0];
            let empty = eq(b, n, zero);
            b.exit_if(empty, |b| b.break_(&[n]));
            let last = sub(b, n, one);
            let digit = read_digit(b, a, last, word);
            let empty = eq(b, digit, zero);
            b.if_(empty, &[], |b| b.continue_(&[last]), |b| b.break_(&[n]));
        })[0];
        set_length(b, a, n);
        b.ret(&[]);
    });
    f
}

/// Trim an object a routine has written, and answer the value it holds:
/// the object itself, or the immediate its number is where it is small.
pub(super) fn finishing(
    p: &mut Program,
    (trim, narrow): (FunctionId, FunctionId),
    release: FunctionId,
    half: u64,
) -> FunctionId {
    let f = declare(p, "nat.finish", &[A], &[A]);
    p.define(f, |b, args| {
        let a = args[0];
        b.call(trim, &[a]);
        let len = length(b, a);
        // Two digits is more than half a word holds.
        let one = number(b, 1);
        let wide = lt(b, one, len);
        b.exit_if(wide, |b| {
            let named = handle(b, a);
            b.ret(&[named]);
        });
        let value = b.call_one(narrow, &[a]);
        let top = number(b, half);
        let fits = lt(b, value, top);
        b.exit_if(fits, |b| {
            b.call(release, &[a]);
            let encoded = small_word(b, value);
            b.ret(&[encoded]);
        });
        let named = handle(b, a);
        b.ret(&[named]);
    });
    f
}

/// Allocate an object for `count` digits. Its address is even, as every
/// block's is, so it is never taken for an immediate.
pub(super) fn digits_allocation(
    p: &mut Program,
    (alloc, fail): (FunctionId, FunctionId),
    (word, most): (usize, u64),
) -> FunctionId {
    let f = declare(p, "nat.digits", &[W], &[A]);
    p.define(f, |b, args| {
        let count = args[0];
        let limit = number(b, most);
        let huge = lt(b, limit, count);
        b.fail_if(huge, fail);
        let bytes = number(b, size64(word));
        let bytes = b.binary(Binary::Mul, count, bytes);
        let out = b.call_one(alloc, &[bytes]);
        // No request is for none, which would be the shared empty object.
        set_length(b, out, count);
        b.ret(&[out]);
    });
    f
}

/// An object holding a word, trimmed but never read back as an immediate,
/// for a routine that reads digits of a number an immediate holds.
pub(super) fn boxing(
    p: &mut Program,
    digits: FunctionId,
    trim: FunctionId,
    word: usize,
) -> FunctionId {
    let f = declare(p, "nat.box", &[W], &[A]);
    p.define(f, |b, args| {
        let one = number(b, 1);
        let out = b.call_one(digits, &[one]);
        let nil = number(b, 0);
        write_digit(b, out, nil, args[0], word);
        b.call(trim, &[out]);
        b.ret(&[out]);
    });
    f
}

pub(super) fn comparison(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.compare_digits", &[A, A], &[W]);
    p.define(f, |b, args| {
        let a = args[0];
        let c = args[1];
        let la = length(b, a);
        let lc = length(b, c);
        let zero = number(b, 0);
        let one = number(b, 1);
        let two = number(b, 2);
        let less = lt(b, la, lc);
        b.exit_if(less, |b| b.ret(&[zero]));
        let greater = lt(b, lc, la);
        b.exit_if(greater, |b| b.ret(&[two]));
        let order = b.loop_(&[la], &[W], |b, state| {
            let n = state[0];
            let empty = eq(b, n, zero);
            b.exit_if(empty, |b| b.break_(&[one]));
            let i = sub(b, n, one);
            let x = read_digit(b, a, i, word);
            let y = read_digit(b, c, i, word);
            let less = lt(b, x, y);
            b.exit_if(less, |b| b.break_(&[zero]));
            let greater = lt(b, y, x);
            b.if_(greater, &[], |b| b.break_(&[two]), |b| b.continue_(&[i]));
        })[0];
        b.ret(&[order]);
    });
    f
}

/// The longer of `a` and `c`, then the other.
fn longer_first(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> [ValueId; 2] {
    let la = length(b, a);
    let lc = length(b, c);
    let less = lt(b, la, lc);
    let pair = b.if_(less, &[A, A], |b| b.yield_(&[c, a]), |b| b.yield_(&[a, c]));
    [pair[0], pair[1]]
}

/// Where the first digit of the object at `a` lies.
pub(super) fn first_digit(b: &mut Builder<'_>, a: ValueId, word: usize) -> ValueId {
    let header = number(b, size64(3 * word));
    address(b, a, header)
}

#[derive(Clone, Copy)]
pub(super) enum Carry {
    Add,
    Subtract,
}

impl Carry {
    const fn run(self) -> Run {
        match self {
            Self::Add => Run::Add,
            Self::Subtract => Run::Sub,
        }
    }
}

pub(super) struct DigitTail {
    pub(super) from: ValueId,
    pub(super) len: ValueId,
    pub(super) carry: ValueId,
}

/// Digits `from` up to `len` of `a` written to `out`, `carry` added to the
/// first and what that carries to the next, and what carries out of the
/// last: the rest of a sum past the shorter operand. A borrow taken
/// propagates through the remaining digits of a difference.
pub(super) fn carried_on(
    b: &mut Builder<'_>,
    out: ValueId,
    a: ValueId,
    DigitTail { from, len, carry }: DigitTail,
    operation: Carry,
    word: usize,
) -> ValueId {
    let one = number(b, 1);
    b.loop_(&[from, carry], &[W], |b, state| {
        let (i, carry) = (state[0], state[1]);
        let done = eq(b, i, len);
        b.exit_if(done, |b| b.break_(&[carry]));
        let x = read_digit(b, a, i, word);
        let (digit, carry) = match operation {
            Carry::Subtract => (sub(b, x, carry), lt(b, x, carry)),
            Carry::Add => {
                let sum = add(b, x, carry);
                (sum, lt(b, sum, carry))
            }
        };
        write_digit(b, out, i, digit, word);
        let next = add(b, i, one);
        b.continue_(&[next, carry]);
    })[0]
}

/// `long ± short` written to `out`, as `run` says, as many digits as
/// `long` has: what carries out of the last. Where the target provides the
/// run, it takes the digits both have, and the carry is carried on through
/// the rest; otherwise one loop reads a digit of `short` or nought past
/// its last, which is less to write than a loop and another after it.
struct Operands {
    out: ValueId,
    long: ValueId,
    short: ValueId,
}

fn paired(
    b: &mut Builder<'_>,
    runs: Runs,
    operation: Carry,
    Operands { out, long, short }: Operands,
    word: usize,
) -> ValueId {
    let len = length(b, long);
    let common = length(b, short);
    let run = operation.run();
    if runs.provided(run).is_some() {
        let at = [out, long, short].map(|v| first_digit(b, v, word));
        let carry = runs.call(b, run, [at[0], at[1], at[2], common]);
        let tail = DigitTail {
            from: common,
            len,
            carry,
        };
        return carried_on(b, out, long, tail, operation, word);
    }
    let (zero, one) = (number(b, 0), number(b, 1));
    b.loop_(&[zero, zero], &[W], |b, state| {
        let (i, carry) = (state[0], state[1]);
        let done = eq(b, i, len);
        b.exit_if(done, |b| b.break_(&[carry]));
        let x = read_digit(b, long, i, word);
        let inside = lt(b, i, common);
        let y = b.if_(
            inside,
            &[W],
            |b| {
                let y = read_digit(b, short, i, word);
                b.yield_(&[y]);
            },
            |b| b.yield_(&[zero]),
        )[0];
        let (digit, carry) = match operation {
            Carry::Subtract => crate::ir::digits::sub_borrow(b, x, y, carry),
            Carry::Add => crate::ir::digits::add_carry(b, x, y, carry),
        };
        write_digit(b, out, i, digit, word);
        let next = add(b, i, one);
        b.continue_(&[next, carry]);
    })[0]
}

pub(super) fn addition(p: &mut Program, storage: Storage) -> FunctionId {
    let Storage {
        alloc,
        finish,
        fail,
        most,
        word,
        runs,
        ..
    } = storage;
    let f = declare(p, "nat.add_digits", &[A, A], &[A]);
    p.define(f, |b, args| {
        let [long, short] = longer_first(b, args[0], args[1]);
        let len = length(b, long);
        let limit = number(b, most);
        let fits = lt(b, len, limit);
        b.fail_unless(fits, fail);
        let one = number(b, 1);
        let cap = add(b, len, one);
        let out = b.call_one(alloc, &[cap]);
        let carry = paired(b, runs, Carry::Add, Operands { out, long, short }, word);
        write_digit(b, out, len, carry, word);
        let result = b.call_one(finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// A bitwise operation on two objects, a digit of each at a time: as many
/// digits as the longer has, since a digit past the shorter's last is
/// nought, and trimmed after, since an and or an exclusive or may clear the
/// top ones.
pub(super) fn bitwise_digits(
    p: &mut Program,
    storage: Storage,
    digit: FunctionId,
    (op, name): (Binary, &str),
) -> FunctionId {
    let Storage {
        alloc,
        finish,
        word,
        ..
    } = storage;
    let f = declare(p, &format!("nat.{name}_digits"), &[A, A], &[A]);
    p.define(f, |b, args| {
        let a = args[0];
        let c = args[1];
        let la = length(b, a);
        let lc = length(b, c);
        let less = lt(b, la, lc);
        let len = b.if_(less, &[W], |b| b.yield_(&[lc]), |b| b.yield_(&[la]))[0];
        let one = number(b, 1);
        let zero = number(b, 0);
        // A digit more than the answer needs, nought, as a sum's carry
        // is: an operand may be a nought with no digits, and no request
        // is for none.
        let cap = add(b, len, one);
        let out = b.call_one(alloc, &[cap]);
        b.loop_(&[zero], &[], |b, state| {
            let i = state[0];
            let done = eq(b, i, len);
            b.exit_if(done, |b| b.break_(&[]));
            let x = b.call_one(digit, &[a, i]);
            let y = b.call_one(digit, &[c, i]);
            let result = b.binary(op, x, y);
            write_digit(b, out, i, result, word);
            let next = add(b, i, one);
            b.continue_(&[next]);
        });
        write_digit(b, out, len, zero, word);
        let result = b.call_one(finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// `x` moved down `k` places where `near` says `k` is below the word, read
/// at `narrow`; nought where it is not.
fn shifted_down_within(
    b: &mut Builder<'_>,
    x: ValueId,
    k: ValueId,
    (near, narrow): (ValueId, Class),
) -> ValueId {
    b.if_(
        near,
        &[W],
        |b| {
            let by = b.convert(narrow, k);
            let moved = b.binary(Binary::ShiftDown, x, by);
            b.yield_(&[moved]);
        },
        |b| {
            let zero = number(b, 0);
            b.yield_(&[zero]);
        },
    )[0]
}

/// `count` noughts written from the start of `out`.
fn write_zeros(b: &mut Builder<'_>, out: ValueId, count: ValueId, word: usize) {
    let (one, zero) = (number(b, 1), number(b, 0));
    b.loop_(&[zero], &[], |b, state| {
        let i = state[0];
        let done = eq(b, i, count);
        b.exit_if(done, |b| b.break_(&[]));
        write_digit(b, out, i, zero, word);
        let next = add(b, i, one);
        b.continue_(&[next]);
    });
}

/// The class of a distance below a word of `bits`: as few bits as hold
/// every one, so that a target shifts by it in one instruction.
fn distance_class(bits: u16) -> Class {
    let needed = (u16::BITS - (bits - 1).leading_zeros()).max(1);
    Class::fixed(u16::try_from(needed).expect("a word's bits"))
}

/// An object's digits moved `whole` digits and `part` bits, up or down:
/// up, each digit's low bits go up `part` places and its high bits carry
/// into the next digit; down, each digit is the one `whole` above it moved
/// down `part` places, with the low bits of the one above that carried in.
/// No distance is ever the word or more, which a machine takes modulo it.
pub(super) fn shifting_digits(
    p: &mut Program,
    storage: Storage,
    digit: FunctionId,
    direction: Direction,
) -> FunctionId {
    let bits = word_bits(storage.word);
    let narrow = distance_class(bits);
    let name = match direction {
        Direction::Up => "nat.shift_up_digits",
        Direction::Down => "nat.shift_down_digits",
    };
    let f = declare(p, name, &[A, W, narrow], &[A]);
    p.define(f, |b, args| {
        let moved = Moved {
            storage,
            digit,
            a: args[0],
            whole: args[1],
            part: args[2],
        };
        let out = match direction {
            Direction::Up => moved.up(b),
            Direction::Down => moved.down(b),
        };
        let result = b.call_one(storage.finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// An object's digits being moved, and how far.
#[derive(Clone, Copy)]
struct Moved {
    storage: Storage,
    digit: FunctionId,
    a: ValueId,
    whole: ValueId,
    part: ValueId,
}

impl Moved {
    /// How far the bits carried between digits move: the rest of the word
    /// less one, after one place moved first, so that no distance is the
    /// word; and a distance of one.
    pub(super) fn rest(self, b: &mut Builder<'_>) -> (ValueId, ValueId) {
        let narrow = distance_class(word_bits(self.storage.word));
        let top = b.constant(narrow, u64::from(word_bits(self.storage.word) - 1));
        let rest = b.binary_at(narrow, Binary::Sub, top, self.part);
        (rest, b.constant(narrow, 1))
    }

    /// The digits moved up, `whole` noughts below them, as an object of
    /// digits not yet trimmed.
    pub(super) fn up(self, b: &mut Builder<'_>) -> ValueId {
        let Self {
            storage,
            digit,
            a,
            whole,
            part,
        } = self;
        let word = storage.word;
        let (rest, single) = self.rest(b);
        let la = length(b, a);
        let (one, zero) = (number(b, 1), number(b, 0));
        let len = add(b, la, whole);
        let cap = add(b, len, one);
        let out = b.call_one(storage.alloc, &[cap]);
        write_zeros(b, out, whole, word);
        let all = number(b, u64::MAX >> (64 - word_bits(word)));
        let low = b.binary(Binary::ShiftDown, all, part);
        let carry = b.loop_(&[zero, zero], &[W], |b, state| {
            let (i, carry) = (state[0], state[1]);
            let done = eq(b, i, la);
            b.exit_if(done, |b| b.break_(&[carry]));
            let x = b.call_one(digit, &[a, i]);
            let kept = b.binary(Binary::And, x, low);
            let moved = b.binary(Binary::ShiftUp, kept, part);
            let result = b.binary(Binary::Or, moved, carry);
            let at = add(b, i, whole);
            write_digit(b, out, at, result, word);
            let halved = b.binary(Binary::ShiftDown, x, single);
            let carried = b.binary(Binary::ShiftDown, halved, rest);
            let next = add(b, i, one);
            b.continue_(&[next, carried]);
        })[0];
        write_digit(b, out, len, carry, word);
        out
    }

    /// The digits moved down, those below `whole` gone, as an object of
    /// digits not yet trimmed; nought where every digit is gone.
    pub(super) fn down(self, b: &mut Builder<'_>) -> ValueId {
        let Self {
            storage,
            digit,
            a,
            whole,
            part,
        } = self;
        let word = storage.word;
        let (rest, single) = self.rest(b);
        let la = length(b, a);
        let (one, zero) = (number(b, 1), number(b, 0));
        let gone = lt(b, whole, la);
        b.exit_unless(gone, |b| {
            let zero = small(b, 0);
            b.ret(&[zero]);
        });
        let len = sub(b, la, whole);
        let cap = add(b, len, one);
        let out = b.call_one(storage.alloc, &[cap]);
        let power = b.binary(Binary::ShiftUp, one, part);
        let below = sub(b, power, one);
        b.loop_(&[zero], &[], |b, state| {
            let i = state[0];
            let done = eq(b, i, len);
            b.exit_if(done, |b| b.break_(&[]));
            let at = add(b, i, whole);
            let x = b.call_one(digit, &[a, at]);
            let moved = b.binary(Binary::ShiftDown, x, part);
            let above = add(b, at, one);
            let y = b.call_one(digit, &[a, above]);
            let kept = b.binary(Binary::And, y, below);
            let lifted = b.binary(Binary::ShiftUp, kept, single);
            let lifted = b.binary(Binary::ShiftUp, lifted, rest);
            let result = b.binary(Binary::Or, moved, lifted);
            write_digit(b, out, i, result, word);
            let next = add(b, i, one);
            b.continue_(&[next]);
        });
        write_digit(b, out, len, zero, word);
        out
    }
}

/// `a - c` where `a` is the greater, or nought where it is not: the
/// shorter run taken from as much of the longer, then the borrow carried
/// on through the rest.
pub(super) fn monus(p: &mut Program, storage: Storage, compare: FunctionId) -> FunctionId {
    let Storage {
        alloc,
        finish,
        word,
        runs,
        ..
    } = storage;
    let f = declare(p, "nat.sub_digits", &[A, A], &[A]);
    p.define(f, |b, args| {
        let a = args[0];
        let c = args[1];
        let order = b.call_one(compare, &[a, c]);
        let two = number(b, 2);
        let greater = eq(b, order, two);
        b.exit_unless(greater, |b| {
            let z = small(b, 0);
            b.ret(&[z]);
        });
        let len = length(b, a);
        let out = b.call_one(alloc, &[len]);
        paired(
            b,
            runs,
            Carry::Subtract,
            Operands {
                out,
                long: a,
                short: c,
            },
            word,
        );
        let result = b.call_one(finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// The product of two objects, a row for each digit of the shorter: the
/// first row writes the longer times its digit, and each after it adds
/// the longer times its digit into what the rows before wrote, from one
/// digit further up.
pub(super) fn multiplication(p: &mut Program, storage: Storage) -> FunctionId {
    let Storage {
        alloc,
        finish,
        fail,
        most,
        word,
        runs,
        ..
    } = storage;
    let f = declare(p, "nat.mul_digits", &[A, A], &[A]);
    p.define(f, |b, args| {
        let [long, short] = longer_first(b, args[0], args[1]);
        let ll = length(b, long);
        let ls = length(b, short);
        let nil = number(b, 0);
        // The shorter is no longer than the longer, so one empty is enough.
        let empty = eq(b, ls, nil);
        b.exit_if(empty, |b| {
            let z = small(b, 0);
            b.ret(&[z]);
        });
        // Check each component before addition, including large static inputs.
        let limit = number(b, most);
        let huge = lt(b, limit, ll);
        b.fail_if(huge, fail);
        let room = sub(b, limit, ll);
        let huge = lt(b, room, ls);
        b.fail_if(huge, fail);
        let cap = add(b, ll, ls);
        let out = b.call_one(alloc, &[cap]);
        rows(b, runs, (out, long, short), word);
        let result = b.call_one(finish, &[out]);
        b.ret(&[result]);
    });
    f
}

/// Each row of a product into `out`: the longer times each digit of the
/// shorter, the first written, or added into nought where there is no run
/// writing it, and each after added in a digit further up, and what
/// carries out of each the digit past it.
fn rows(
    b: &mut Builder<'_>,
    runs: Runs,
    (out, long, short): (ValueId, ValueId, ValueId),
    word: usize,
) {
    let ll = length(b, long);
    let ls = length(b, short);
    let nil = number(b, 0);
    let one = number(b, 1);
    let from = first_digit(b, long, word);
    let to = first_digit(b, out, word);
    let first = if let Some(mul) = runs.provided(Run::Mul) {
        let x = read_digit(b, short, nil, word);
        let carry = b.call_one(mul, &[to, from, ll, x]);
        write_digit(b, out, ll, carry, word);
        one
    } else {
        write_zeros(b, out, ll, word);
        nil
    };
    b.loop_(&[first], &[], |b, state| {
        let i = state[0];
        let done = eq(b, i, ls);
        b.exit_if(done, |b| b.break_(&[]));
        let x = read_digit(b, short, i, word);
        let to = digit_address(b, out, i, word);
        let carry = runs.call(b, Run::MulAdd, [to, from, ll, x]);
        let top = add(b, i, ll);
        write_digit(b, out, top, carry, word);
        let next = add(b, i, one);
        b.continue_(&[next]);
    });
}
