//! Tests of how values are represented and who holds the claims to them. The
//! interpreter's memory is checked as well as the results. Inputs are
//! parameters, so that nothing is folded.
use barb::parameter;
use num_bigint::BigUint;

use super::evaluate::{Evaluation, Host, HostResult, Memory};
use super::natural::{Config, Heap, ReferenceCounts, WordAccess};
use super::test_support::{live_objects, no_live_objects, word};
use super::*;
use crate::ir::test_support::{BUFFERS, CELLS};

/// All cells of one constructor without fields are the same, so the program
/// shares one immortal object for them. It is laid out before the program runs.
///
/// Nothing allocates it, counts claims to it or frees it.
#[test]
#[expect(
    clippy::redundant_closure_for_method_calls,
    reason = "the builder method is not lifetime-general enough as a direct callback"
)]
fn encodes_empty_cell_without_allocation() {
    let (mut source, main) = test_support::program("main");
    let identity = source.declare("identity", &[Class::Cell(CELLS)], &[Class::Cell(CELLS)]);
    source.define(identity, |b, params| b.ret(params));
    source.define(main, |b, _| {
        let none = b.shape(&[]);
        let first = b.cell(CELLS, 1, none, &[]);
        let again = b.cell(CELLS, 1, none, &[]);
        let other = b.cell(CELLS, 2, none, &[]);
        let passed = b.call_one(identity, &[again]);
        let tags: Vec<_> = [first, passed, other]
            .iter()
            .map(|&cell| b.cell_tag(cell))
            .collect();
        let sum = b.binary(Binary::Add, tags[0], tags[1]);
        let sum = b.binary(Binary::Add, sum, tags[2]);
        b.ret(&[sum]);
    });
    for reference_counts in [ReferenceCounts::Calls, ReferenceCounts::Inline] {
        let config = Config {
            word_bits: 64,
            heap: Heap::Globals { bytes: 512 },
            inline_small: true,
            reference_counts,
            join_routines: false,
            digit_runs: false,
            size_classes: false,
            word_access: WordAccess::Anywhere,
            blocks: block::Native::Nothing,
        };
        let legalized = legalize(&source, config).unwrap();
        let allocations = allocations_in(&legalized, &[main, identity]);
        assert_eq!(allocations, 0, "{reference_counts:?}");
        let evaluation = run(&legalized, main, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(4u8)]);
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// Lays out a buffer with one element of `shape` for each of `bytes`, before
/// the program runs.
fn known_bytes(b: &mut Builder<'_>, shape: ShapeId, bytes: &[u8]) -> ValueId {
    let numbers: Vec<u64> = bytes.iter().copied().map(u64::from).collect();
    b.known(
        Known {
            tag: None,
            shape,
            count: u32::try_from(bytes.len()).unwrap(),
            leaves: KnownLeaves::numbers(&numbers),
        },
        BUFFERS,
    )
}

/// A buffer laid out before the program runs is immortal. A table can hold any
/// number of views into it without claiming it.
#[test]
fn skips_claims_on_immortal_buffer() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let bytes = b.shape(&[Class::fixed(8)]);
        let table = known_bytes(b, bytes, b"table");
        let rows = b.shape(&[Class::Buffer(BUFFERS), Class::Word, Class::Word]);
        let mut outer = b.buffer_empty(BUFFERS, rows);
        let mut start = b.constant(Class::Word, 0);
        for (at, (first, len)) in [(0, 2), (2, 3)].into_iter().enumerate() {
            let value = b.constant(Class::Word, u64::try_from(at).unwrap());
            let first = b.constant(Class::Word, first);
            let len = b.constant(Class::Word, len);
            [outer, start] = b.buffer_push(
                BufferSlice::new(outer, start, value),
                rows,
                &[table, first, len],
            );
        }
        let len = b.buffer_field(Class::Word, rows, BufferPosition::new(outer, start), 2);
        b.ret(&[len]);
    });
    let config = fixed_heap(64, 512);
    let legalized = legalize(&source, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(3u8)]);
    let retain = legalized
        .functions()
        .iter()
        .position(|function| legalized.name(function.name) == "nat.retain");
    if let Some(retain) = retain {
        assert_eq!(evaluation.counts.calls[retain], 0, "{}", legalized.render());
    }
    no_live_objects(&legalized, &evaluation, config);
}

/// Counts the calls to the allocator in the bodies of `functions`. Calls inside
/// the runtime don't count.
fn allocations_in(program: &Program, functions: &[FunctionId]) -> usize {
    functions
        .iter()
        .filter_map(|f| program.functions()[f.index()].body())
        .flat_map(|body| program.walk_within(body))
        .filter(|(op, _)| {
            matches!(op, Op::Call { function, .. }
            if matches!(
                program.name(program.functions()[function.index()].name),
                "nat.allocate" | "cell.take"
            ))
        })
        .count()
}

#[derive(Default)]
struct TestHost {
    calls: Vec<String>,
}

impl Host for TestHost {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        _: &mut Memory<'_>,
    ) -> Result<HostResult, evaluate::Error> {
        self.calls.push(name.to_owned());
        if name == "exit!" {
            Ok(HostResult::Halt(args.to_vec()))
        } else if name == "mark" {
            Ok(HostResult::Return(vec![]))
        } else {
            Err(evaluate::Error::Host(name.to_owned()))
        }
    }
}

fn run(p: &Program, f: FunctionId, args: &[BigUint], word_bits: u16) -> Evaluation {
    evaluate::evaluate(
        p,
        f,
        args,
        evaluate::Config {
            word_bits,
            fuel: 100_000_000,
            ..evaluate::Config::default()
        },
        &mut TestHost::default(),
    )
    .expect("reference execution")
}

fn decoded(p: &Program, evaluation: &Evaluation, bits: u16) -> BigUint {
    let address = word(&evaluation.returned().unwrap()[0].to_bytes_le());
    // An immediate is twice its number. For an object, the word is the address
    // of the object plus one.
    if address.is_multiple_of(2) {
        return BigUint::from(address >> 1);
    }
    let address = address - 1;
    let globals = usize::try_from(evaluate::globals_base(p).unwrap()).unwrap();
    let data = usize::try_from(evaluate::DATA_BASE).unwrap();
    let (bytes, start) = if address >= globals {
        (&evaluation.globals[..], address - globals)
    } else {
        (p.data(), address - data)
    };
    let w = usize::from(bits / 8);
    let len = word(&bytes[start + 2 * w..start + 3 * w]);
    let digits = &bytes[start + 3 * w..start + 3 * w + len * w];
    assert!(
        digits.is_empty() || digits[digits.len() - w..].iter().any(|&byte| byte != 0),
        "normalized"
    );
    if address >= globals {
        assert_eq!(
            word(&bytes[start + w..start + 2 * w]),
            1,
            "one returned claim"
        );
    }
    BigUint::from_bytes_le(digits)
}

/// Tests each operation on numbers around half a word, where naturals change
/// from immediates to objects. The results must match the reference at every
/// word width.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "differential fixture over widths, operations, and pairs either side of the boundary"
)]
fn matches_arithmetic_across_immediate_boundary() {
    for bits in [16, 32, 64] {
        let half = natural::half(bits);
        let most = u64::MAX >> (64 - bits);
        let values = [0, 1, half - 2, half - 1, half, half + 1, most];
        let ops = [
            Ok(Binary::Add),
            Ok(Binary::Sub),
            Ok(Binary::Mul),
            Ok(Binary::Div),
            Ok(Binary::Mod),
            Err(Relation::Equal),
            Err(Relation::Less),
        ];
        for op in ops {
            let (mut p, main) = test_support::program("main");
            p.define(main, |b, _| {
                let zero = b.constant(Class::Word, 0);
                b.ret(&[zero]);
            });
            let result = if op.is_ok() {
                Class::Natural
            } else {
                Class::Word
            };
            let test = p.declare("test", &[Class::Word, Class::Word], &[result]);
            p.define(test, |b, args| {
                let left = b.convert(Class::Natural, args[0]);
                let right = b.convert(Class::Natural, args[1]);
                let result = match op {
                    Ok(op) => b.binary(op, left, right),
                    Err(relation) => b.compare(relation, left, right),
                };
                b.ret(&[result]);
            });
            let config = Config {
                word_bits: bits,
                heap: Heap::Globals { bytes: 2048 },
                inline_small: true,
                reference_counts: ReferenceCounts::Calls,
                join_routines: false,
                digit_runs: false,
                size_classes: false,
                word_access: WordAccess::Anywhere,
                blocks: block::Native::Nothing,
            };
            let scalar = legalize(&p, config).expect("legalized");
            for &x in &values {
                for &y in &values {
                    let args = [BigUint::from(x), BigUint::from(y)];
                    let expected = run(&p, test, &args, bits).returned().unwrap()[0].clone();
                    let actual = run(&scalar, test, &args, bits);
                    let result = if op.is_ok() {
                        decoded(&scalar, &actual, bits)
                    } else {
                        actual.returned().unwrap()[0].clone()
                    };
                    assert_eq!(result, expected, "{bits} {op:?} {x} {y}");
                    // A result below half a word is an immediate. Any other is
                    // an object, and the only one still claimed.
                    let object = op.is_ok() && result >= BigUint::from(half);
                    assert_eq!(
                        live_objects(&scalar, &actual, config),
                        usize::from(object),
                        "{bits} {op:?} {x} {y}"
                    );
                }
            }
        }
    }
}

/// The boundary between immediates and objects is at half a word for every
/// width. Only the arm that the guard protects may read the word by shifting
/// it.
#[test]
fn guards_immediate_natural_decoding() {
    for (bits, limit) in [16u16, 32, 64]
        .into_iter()
        .flat_map(|bits| [1, 256, 1u64 << (bits - 1)].map(|limit| (bits, limit)))
    {
        let (mut p, main) = test_support::program_with_params("main", &[("n", Class::Word)]);
        p.define(main, |b, args| {
            // Adding zero keeps the conversion to a word from reading `n`
            // directly.
            let n = b.convert(Class::Natural, args[0]);
            let nothing = b.natural(&BigUint::ZERO);
            let n = b.binary_at(Class::Natural, Binary::Add, n, nothing);
            let bound = b.constant(Class::fixed(bits), limit);
            let bound = b.convert(Class::Natural, bound);
            let below = b.compare(Relation::Less, n, bound);
            let result = b.if_(
                below,
                &[Class::Word],
                |b| {
                    let word = b.convert(Class::Word, n);
                    b.yield_(&[word]);
                },
                |b| {
                    let word = b.convert(Class::Word, n);
                    b.yield_(&[word]);
                },
            );
            b.ret(&result);
        });
        let config = fixed_heap(bits, 512);
        let scalar = legalize(&p, config).unwrap();
        for n in [0, limit - 1, limit, limit + 1, u64::MAX >> (64 - bits)] {
            let args = [BigUint::from(n)];
            let actual = run(&scalar, main, &args, bits);
            assert_eq!(actual.outcome, run(&p, main, &args, bits).outcome);
            // An immediate that fails the guard is still read in place. Only an
            // object needs the helper.
            assert_eq!(
                actual.counts.calls_to(&scalar, "nat.to_word"),
                u64::from(n >= natural::half(bits))
            );
            no_live_objects(&scalar, &actual, config);
        }
    }
}

/// Returns the smaller of a natural and `limit`. The test is `limit < n` if
/// `flipped`, and otherwise `n < limit`.
fn capped(limit: u64, flipped: bool) -> (Program, FunctionId) {
    let (mut p, main) = test_support::program_with_params("main", &[("n", Class::Word)]);
    p.define(main, |b, args| {
        let n = b.convert(Class::Natural, args[0]);
        let nothing = b.natural(&BigUint::ZERO);
        let n = b.binary_at(Class::Natural, Binary::Add, n, nothing);
        let bound = b.constant(Class::fixed(9), limit);
        let bound = b.convert(Class::Natural, bound);
        let number = |b: &mut Builder| {
            let number = b.fit_word(Class::fixed(9), n);
            let number = b.convert(Class::Word, number);
            b.yield_(&[number]);
        };
        let limit = |b: &mut Builder| {
            let limit = b.constant(Class::Word, limit);
            b.yield_(&[limit]);
        };
        let result = if flipped {
            let above = b.compare(Relation::Less, bound, n);
            b.if_(above, &[Class::Word], limit, number)
        } else {
            let below = b.compare(Relation::Less, n, bound);
            b.if_(below, &[Class::Word], number, limit)
        };
        b.ret(&result);
    });
    (p, main)
}

/// An object is greater than every immediate, so the comparison needs no call
/// in either order.
#[test]
fn compares_a_natural_with_an_immediate_once() {
    let limit = 256;
    for (bits, flipped) in [(32u16, false), (32, true), (64, false), (64, true)] {
        let (p, main) = capped(limit, flipped);
        let config = fixed_heap(bits, 512);
        let scalar = legalize(&p, config).unwrap();
        for n in [0, limit - 1, limit, limit + 1, u64::MAX >> (64 - bits)] {
            let actual = run(&scalar, main, &[BigUint::from(n)], bits);
            let expected = BigUint::from(n.min(limit));
            assert_eq!(actual.returned(), Some(&[expected][..]), "{n} of {bits}");
            assert_eq!(actual.counts.calls_to(&scalar, "nat.compare"), 0);
            no_live_objects(&scalar, &actual, config);
        }
    }
}

/// One test of the bits of both naturals shows that they are below the same
/// power of two. Two different limits, or a limit that isn't a power of two,
/// need two tests.
#[test]
fn tests_that_two_naturals_are_small_at_once() {
    for (limits, tests) in [([256, 256], 1), ([256, 128], 2), ([255, 255], 2)] {
        let params = [("m", Class::Word), ("n", Class::Word)];
        let (mut p, main) = test_support::program_with_params("main", &params);
        p.define(main, |b, args| {
            let nothing = b.natural(&BigUint::ZERO);
            let below = [0, 1].map(|at| {
                let n = b.convert(Class::Natural, args[at]);
                let n = b.binary_at(Class::Natural, Binary::Add, n, nothing);
                let bound = b.constant(Class::Natural, limits[at]);
                b.compare(Relation::Less, n, bound)
            });
            let both = b.binary(Binary::And, below[0], below[1]);
            b.ret(&[both]);
        });
        let config = fixed_heap(64, 512);
        let scalar = legalize(&p, config).unwrap();
        let scalar = simplify(&scalar, Optimization::Lowered);
        let scalar = prune(scalar);
        validate(&scalar).unwrap();
        let body = scalar.function(main).body().unwrap();
        let compares = |op: &&Op| matches!(op, Op::Compare { .. });
        // Converting each word to a natural also tests it.
        assert_eq!(scalar.every(body).filter(compares).count(), tests + 2);
        let edges = limits.iter().flat_map(|&limit| [limit - 1, limit]);
        let numbers: Vec<u64> = edges.chain([0, 1 << 62, 1 << 63]).collect();
        for (&m, &n) in numbers
            .iter()
            .flat_map(|m| numbers.iter().map(move |n| (m, n)))
        {
            let actual = run(&scalar, main, &[m, n].map(BigUint::from), 64);
            let both = u8::from(m < limits[0] && n < limits[1]);
            assert_eq!(actual.returned(), Some(&[BigUint::from(both)][..]));
        }
    }
}

/// Returns the number of claims that the legalized entry makes. It passes a
/// natural to a call in one arm of `n < 100` and again after the branch. With
/// `below`, that is the arm where the test holds.
fn claimed_in_arm(below: bool) -> usize {
    let (mut p, main) = test_support::program_with_params("main", &[("n", Class::Word)]);
    let keep = p.declare("keep", &[Class::Natural], &[Class::Natural]);
    p.define(keep, |b, params| b.ret(&[params[0]]));
    p.define(main, |b, args| {
        let n = b.convert(Class::Natural, args[0]);
        let nothing = b.natural(&BigUint::ZERO);
        let n = b.binary_at(Class::Natural, Binary::Add, n, nothing);
        let bound = b.constant(Class::fixed(8), 100);
        let bound = b.convert(Class::Natural, bound);
        let test = b.compare(Relation::Less, n, bound);
        let passes = |b: &mut Builder| {
            let kept = b.call(keep, &[n])[0];
            let kept = b.convert(Class::Word, kept);
            b.yield_(&[kept]);
        };
        let neither = |b: &mut Builder| {
            let zero = b.constant(Class::Word, 0);
            b.yield_(&[zero]);
        };
        let result = if below {
            b.if_(test, &[Class::Word], passes, neither)
        } else {
            b.if_(test, &[Class::Word], neither, passes)
        }[0];
        let last = b.call(keep, &[n])[0];
        let last = b.convert(Class::Word, last);
        let sum = b.binary(Binary::Add, result, last);
        b.ret(&[sum]);
    });
    claims_made(&p, main)
}

/// Returns the number of claims to naturals in the legalized `main`, after
/// checking that it returns the same as `p` does.
fn claims_made(p: &Program, main: FunctionId) -> usize {
    let scalar = legalize(p, fixed_heap(64, 512)).unwrap();
    for n in [0u64, 5, 99, 100, 1 << 40] {
        let args = [BigUint::from(n)];
        assert_eq!(
            run(&scalar, main, &args, 64).outcome,
            run(p, main, &args, 64).outcome
        );
    }
    let body = scalar.function(main).body().unwrap();
    scalar
        .every(body)
        .filter(|op| {
            matches!(**op, Op::Call { function, .. }
                if scalar.name(scalar.function(function).name) == "nat.keep")
        })
        .count()
}

/// A natural below a small bound is an immediate, so passing it on needs no
/// claim. In the other arm it may be an object, which has to be claimed.
#[test]
fn claims_nothing_of_a_natural_found_below_a_small_bound() {
    assert_eq!(claimed_in_arm(true), 0);
    assert!(claimed_in_arm(false) > 0);
}

/// Two immediates below the square root of half a word are multiplied in place.
/// The helper is called for larger ones.
#[test]
fn multiplies_small_immediates_without_the_helper() {
    for bits in [16u16, 32, 64] {
        let half = natural::half(bits);
        let root = 1u64 << (half.trailing_zeros() / 2);
        let (mut p, main) =
            test_support::program_with_params("main", &[("x", Class::Word), ("y", Class::Word)]);
        p.define(main, |b, args| {
            let x = b.convert(Class::Natural, args[0]);
            let y = b.convert(Class::Natural, args[1]);
            let product = b.binary(Binary::Mul, x, y);
            let below = b.compare(Relation::Less, product, x);
            b.ret(&[below]);
        });
        let config = fixed_heap(bits, 512);
        let scalar = legalize(&p, config).unwrap();
        let values = [0, 1, 3, root - 1, root, half - 1, half];
        for x in values {
            for y in values {
                let args = [BigUint::from(x), BigUint::from(y)];
                let actual = run(&scalar, main, &args, bits);
                assert_eq!(actual.outcome, run(&p, main, &args, bits).outcome);
                assert_eq!(
                    actual.counts.calls_to(&scalar, "nat.mul"),
                    u64::from(x >= root || y >= root),
                    "{bits} {x} {y}"
                );
                no_live_objects(&scalar, &actual, config);
            }
        }
    }
}

/// An immediate is multiplied by a constant in place, as long as the product is
/// still an immediate. The helper is called for greater numbers and for
/// objects.
#[test]
fn multiplies_an_immediate_by_a_constant_while_it_fits() {
    for (bits, factor) in [(16u16, 10), (32, 10), (64, 10), (64, 7)] {
        let half = natural::half(bits);
        let (mut p, main) = test_support::program_with_params("main", &[("x", Class::Word)]);
        p.define(main, |b, args| {
            let x = b.convert(Class::Natural, args[0]);
            let by = b.constant(Class::Natural, factor);
            let product = b.binary(Binary::Mul, x, by);
            let below = b.compare(Relation::Less, product, x);
            b.ret(&[below]);
        });
        let config = fixed_heap(bits, 512);
        let scalar = legalize(&p, config).unwrap();
        let most = (half - 1) / factor;
        for x in [0, 1, most, most + 1, half - 1, half, half + 1] {
            let args = [BigUint::from(x)];
            let actual = run(&scalar, main, &args, bits);
            assert_eq!(actual.outcome, run(&p, main, &args, bits).outcome);
            assert_eq!(
                actual.counts.calls_to(&scalar, "nat.mul"),
                u64::from(x > most),
                "{bits} {x}"
            );
            no_live_objects(&scalar, &actual, config);
        }
    }
}

/// A call that doesn't return ends its region, so a release after it would
/// never run. The called function must therefore own the cell that it reads.
///
/// This happens on the 6502, which passes every argument after the fourth in a
/// cell. An example is md5's loop over its input, which takes five and doesn't
/// return.
#[test]
fn releases_what_a_nonreturning_call_reads() {
    let (mut p, main) = test_support::program("main");
    let exit = crate::platform::Routines::builtin().declare(&mut p, "exit!");
    let leave = p.declare_never("leave", &[Class::Cell(CELLS)]);
    let word = p.shape(&[Class::Word]);
    p.define(leave, |b, params| {
        let status = b.cell_field(Class::Word, word, params[0], 0);
        b.call(exit, &[status]);
    });
    p.define(main, |b, _| {
        let status = b.constant(Class::Word, 42);
        let cell = b.cell(CELLS, 0, word, &[status]);
        b.call(leave, &[cell]);
    });
    for bits in [16, 32, 64] {
        let legalized = legalize(&p, fixed_heap(bits, 256)).unwrap();
        let ops = legalized.ops(legalized.function(main).body().unwrap());
        assert!(matches!(ops.last(), Some(Op::Call { function, .. }) if *function == leave));
        let mut host = TestHost::default();
        let config = evaluate::Config {
            word_bits: bits,
            ..evaluate::Config::default()
        };
        let result = evaluate::evaluate(&legalized, main, &[], config, &mut host).unwrap();
        assert_eq!(result.halted().unwrap(), [BigUint::from(42u8)]);
        assert_eq!(natural::live_objects(&legalized, &result), Some(0));
    }
}

/// An unused call to a function without effects is removed after claims are
/// placed, unless the function takes over a claim. `wrap` stores its cell in
/// another one, so its call has to stay to release it.
///
/// `peek` only reads its cell.
#[test]
fn keeps_unused_call_given_a_claim() {
    let (mut p, main) = test_support::program("main");
    let word = p.shape(&[Class::Word]);
    let holder = p.shape(&[Class::Cell(CELLS)]);
    let wrap = p.declare("wrap", &[Class::Cell(CELLS)], &[Class::Word]);
    let peek = p.declare("peek", &[Class::Cell(CELLS)], &[Class::Word]);
    p.define(wrap, |b, params| {
        let outer = b.cell(CELLS, 0, holder, params);
        let tag = b.cell_tag(outer);
        b.ret(&[tag]);
    });
    p.define(peek, |b, params| {
        let field = b.cell_field(Class::Word, word, params[0], 0);
        b.ret(&[field]);
    });
    p.mark_inert(wrap);
    p.mark_inert(peek);
    p.define(main, |b, _| {
        let seven = b.constant(Class::Word, 7);
        let cell = b.cell(CELLS, 0, word, &[seven]);
        b.call(peek, &[cell]);
        b.call(wrap, &[cell]);
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    for bits in [16, 32, 64] {
        let config = fixed_heap(bits, 256);
        let pruned = prune(legalize(&p, config).unwrap());
        let calls = |callee| {
            let body = pruned.function(main).body().unwrap();
            pruned
                .every(body)
                .filter(|op| matches!(op, Op::Call { function, .. } if *function == callee))
                .count()
        };
        assert_eq!((calls(peek), calls(wrap)), (0, 1));
        let evaluation = run(&pruned, main, &[], bits);
        no_live_objects(&pruned, &evaluation, config);
    }
}

/// A cell's allocation becomes a call, which gets the line of the cell. The
/// call in the source keeps its own line, and no other call gets that one.
#[test]
fn keeps_the_line_of_a_call_and_writes_an_allocation_at_the_line_of_its_cell() {
    let (mut p, main) = test_support::program("main");
    let word = p.shape(&[Class::Word]);
    let peek = p.declare("peek", &[Class::Cell(CELLS)], &[Class::Word]);
    p.define(peek, |b, params| {
        let field = b.cell_field(Class::Word, word, params[0], 0);
        b.ret(&[field]);
    });
    p.define(main, |b, _| {
        let seven = b.constant(Class::Word, 7);
        let place = b.on_line("main.fn", 2);
        let outer = b.write_at(Some(place));
        let cell = b.cell(CELLS, 0, word, &[seven]);
        b.resume(outer);
        let place = b.on_line("main.fn", 3);
        let outer = b.write_at(Some(place));
        let field = b.call_one(peek, &[cell]);
        b.resume(outer);
        b.ret(&[field]);
    });
    let legalized = legalize(&p, fixed_heap(64, 256)).unwrap();
    let body = legalized.function(main).body().unwrap();
    let lines: Vec<_> = legalized
        .every(body)
        .filter_map(|op| match *op {
            Op::Call { function, .. } => {
                let line = legalized.line(*op, &[]);
                Some((function == peek, line.map(|at| at.line)))
            }
            _ => None,
        })
        .collect();
    assert!(lines.contains(&(true, Some(3))), "{lines:?}");
    assert!(lines.contains(&(false, Some(2))), "{lines:?}");
    assert!(!lines.contains(&(false, Some(3))), "{lines:?}");
}

/// A loop without results has no value to record its line, so the values it
/// carries record it. An instruction in the loop keeps its own line.
#[test]
fn keeps_the_line_of_a_loop() {
    for results in [&[][..], &[Class::Word]] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let seven = b.constant(Class::Word, 7);
            let place = b.on_line("main.fn", 2);
            let left = b.in_place_of(Some(place), |b| {
                b.loop_(&[seven], results, |b, state| {
                    b.break_(&state[..results.len()]);
                })
            });
            b.ret(&[left.first().copied().unwrap_or(seven)]);
        });
        let legalized = legalize(&p, fixed_heap(64, 256)).unwrap();
        let body = legalized.function(main).body().unwrap();
        let mut ops = legalized.walk(body);
        let (op, left) = ops.find(|(op, _)| matches!(op, Op::Loop { .. })).unwrap();
        let line = legalized.line(*op, left).map(|at| at.line);
        assert_eq!(line, Some(2), "{results:?}");
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FieldUse {
    Read,
    AfterRelease,
    AfterReuse,
    Return,
    StoreInList,
}

#[test]
fn counts_cell_fields_that_need_their_own_claim() {
    use FieldUse::{AfterRelease, AfterReuse, Read, Return, StoreInList};
    for usage in [Read, AfterRelease, AfterReuse, Return, StoreInList] {
        let (source, read) = read_natural_field(usage);
        let owned = test_support::owned_parameters(&source);
        assert_eq!(owned[read], [matches!(usage, AfterRelease | AfterReuse)]);
        for bits in [16, 32, 64] {
            let config = fixed_heap(bits, 512);
            let placed = insert_claims(&source, &config);
            check_field_claim(&placed, read, usage);
            let legalized = legalize(&source, config).unwrap();
            let number = BigUint::from((1u64 << (bits - 1)) + 23);
            let evaluation = run(
                &legalized,
                source.entry(),
                std::slice::from_ref(&number),
                bits,
            );
            let expected = number + u8::from(usage == AfterReuse);
            assert_eq!(evaluation.returned().unwrap(), &[expected], "{usage:?}");
            no_live_objects(&legalized, &evaluation, config);
        }
    }
}

fn check_field_claim(placed: &Program, read: FunctionId, usage: FieldUse) {
    let body = placed.function(read).body().unwrap();
    let (cell, field) = placed
        .walk(body)
        .find_map(|(op, results)| match *op {
            Op::CellField { cell, .. } => Some((cell, results[0])),
            _ => None,
        })
        .unwrap();
    let ops = placed.ops(body);
    let claim = ops
        .iter()
        .position(|op| matches!(*op, Op::Claim { value } if value == field));
    assert_eq!(claim.is_some(), usage != FieldUse::Read, "{usage:?}");
    if usage == FieldUse::Read {
        assert!(ops.iter().all(|op| !matches!(op, Op::Release { .. })));
    }
    if matches!(usage, FieldUse::AfterRelease | FieldUse::AfterReuse) {
        let release = ops
            .iter()
            .position(|op| matches!(*op, Op::Release { value } if value == cell));
        let last_use = ops.iter().rposition(|op| {
            placed
                .operands(op)
                .any(|v| v == field && !matches!(op, Op::Claim { .. } | Op::Release { .. }))
        });
        assert!(claim.unwrap() < release.unwrap() && release.unwrap() < last_use.unwrap());
    }
    let rules = reuse::Rules {
        fits: &|old, new| old == new,
        copies: &|_, _| false,
    };
    let reuse = reuse::Reuse::of(placed, &rules, &|_| false);
    assert_eq!(!reuse.built.is_empty(), usage == FieldUse::AfterReuse);
}

fn read_natural_field(usage: FieldUse) -> (Program, FunctionId) {
    let (mut source, main) = test_support::program_with_params("main", &[("number", Class::Word)]);
    let shape = source.shape(&[Class::Natural]);
    let returns: &[_] = match usage {
        FieldUse::Return => &[Class::Natural],
        FieldUse::StoreInList => &[Class::Buffer(BUFFERS), Class::Word],
        _ => &[Class::Word],
    };
    let param = if usage == FieldUse::AfterRelease {
        Class::Natural
    } else {
        Class::Cell(CELLS)
    };
    let read = source.declare("read", &[param], returns);
    source.define(read, |b, params| {
        let cell = if usage == FieldUse::AfterRelease {
            b.cell(CELLS, 0, shape, params)
        } else {
            params[0]
        };
        let field = b.cell_field(Class::Natural, shape, cell, 0);
        finish_field_read(b, usage, shape, field);
    });
    source.define(main, |b, params| {
        let natural = b.convert(Class::Natural, params[0]);
        let arg = if usage == FieldUse::AfterRelease {
            natural
        } else {
            b.cell(CELLS, 0, shape, &[natural])
        };
        let result = b.call(read, &[arg]);
        let value = match usage {
            FieldUse::StoreInList => {
                b.buffer_field(Class::Natural, shape, [result[0], result[1]].into(), 0)
            }
            _ => result[0],
        };
        let word = b.convert(Class::Word, value);
        b.ret(&[word]);
    });
    (source, read)
}

fn finish_field_read(b: &mut Builder<'_>, usage: FieldUse, shape: ShapeId, field: ValueId) {
    let word = match usage {
        FieldUse::Return => return b.ret(&[field]),
        FieldUse::StoreInList => {
            let empty = b.buffer_empty(BUFFERS, shape);
            let zero = b.constant(Class::Word, 0);
            let pair = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[field]);
            return b.ret(&pair);
        }
        FieldUse::AfterReuse => {
            let zero = b.constant(Class::Natural, 0);
            let replacement = b.cell(CELLS, 1, shape, &[zero]);
            let tag = b.cell_tag(replacement);
            let word = b.convert(Class::Word, field);
            b.binary(Binary::Add, word, tag)
        }
        _ => b.convert(Class::Word, field),
    };
    b.ret(&[word]);
}

/// A loop that only reads a buffer borrows it, so the buffer must not be made
/// unshared before the loop.
///
/// Doing so would use up a claim that the loop doesn't have. The copy would
/// stay claimed. The original, which a cell also holds, would have one claim
/// too few for the replacement after the loop.
#[test]
fn reads_a_borrowed_buffer_in_place() {
    let (mut p, main) = test_support::program("main");
    let word = p.shape(&[Class::Word]);
    let holder = p.shape(&[Class::Buffer(BUFFERS), Class::Word, Class::Word]);
    p.define(main, |b, _| {
        let [zero, one, five, six] = [0, 1, 5, 6].map(|n| b.constant(Class::Word, n));
        let empty = b.buffer_empty(BUFFERS, word);
        let [first, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), word, &[five]);
        let cell = b.cell(CELLS, 0, holder, &[first, start, one]);
        let read = b.loop_(&[first, start, one], &[Class::Word], |b, state| {
            let element = b.buffer_field(Class::Word, word, [state[0], state[1]].into(), 0);
            b.break_(&[element]);
        });
        let slice = BufferSlice::new(first, start, one);
        let replaced = b.buffer_replace(slice, zero, word, &[six]);
        let written = b.buffer_field(Class::Word, word, replaced.into(), 0);
        let held = b.cell_field(Class::Buffer(BUFFERS), holder, cell, 0);
        let held_start = b.cell_field(Class::Word, holder, cell, 1);
        let kept = b.buffer_field(Class::Word, word, [held, held_start].into(), 0);
        let sum = b.binary(Binary::Add, read[0], written);
        let sum = b.binary(Binary::Add, sum, kept);
        b.ret(&[sum]);
    });
    for bits in [16, 32, 64] {
        let config = fixed_heap(bits, 512);
        let legalized = legalize(&p, config).unwrap();
        let evaluation = run(&legalized, main, &[], bits);
        let returned = evaluation.returned();
        assert_eq!(returned, Some(&[BigUint::from(16u8)][..]));
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// A loop that appends to a buffer owns it, even if it only appends as it
/// leaves in the first round. The buffer is made unshared before the loop, and
/// the cell that also holds it keeps its claim.
#[test]
fn appends_to_a_held_buffer_as_it_leaves() {
    let (mut p, main) = test_support::program("main");
    let word = p.shape(&[Class::Word]);
    let holder = p.shape(&[Class::Buffer(BUFFERS), Class::Word, Class::Word]);
    p.define(main, |b, _| {
        let [zero, one, two, five, six] = [0, 1, 2, 5, 6].map(|n| b.constant(Class::Word, n));
        let empty = b.buffer_empty(BUFFERS, word);
        let [first, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), word, &[five]);
        let cell = b.cell(CELLS, 0, holder, &[first, start, one]);
        let read = b.loop_(&[first, start, one], &[Class::Word], |b, state| {
            let slice = BufferSlice::new(state[0], state[1], state[2]);
            let [grown, from] = b.buffer_append(slice, word, &[six]);
            let at = b.binary(Binary::Add, from, one);
            let added = b.buffer_field(Class::Word, word, [grown, at].into(), 0);
            b.break_(&[added]);
        });
        let held = b.cell_field(Class::Buffer(BUFFERS), holder, cell, 0);
        let held_start = b.cell_field(Class::Word, holder, cell, 1);
        let kept = b.buffer_field(Class::Word, word, [held, held_start].into(), 0);
        let first_again = b.buffer_field(Class::Word, word, [first, start].into(), 0);
        let sum = b.binary(Binary::Add, read[0], kept);
        let sum = b.binary(Binary::Add, sum, first_again);
        let sum = b.binary(Binary::Add, sum, two);
        b.ret(&[sum]);
    });
    for bits in [16, 32, 64] {
        let config = fixed_heap(bits, 512);
        let legalized = legalize(&p, config).unwrap();
        let evaluation = run(&legalized, main, &[], bits);
        assert_eq!(evaluation.returned(), Some(&[BigUint::from(18u8)][..]));
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// If a loop replaces an element of a shared buffer, the buffer is copied
/// before the loop. The copy must use the buffer's own start and length,
/// wherever they are in the loop's state.
///
/// The second order puts them before the buffer, with two other words after it,
/// as for a list in `Ok(l)`. The first field of the element is written back
/// unchanged, so it stays where the copy put it.
#[test]
fn copies_a_held_buffer_on_entry_from_its_own_start_and_length() {
    let orders: [[usize; 5]; 2] = [[0, 1, 2, 3, 4], [1, 2, 0, 3, 4]];
    for order in orders {
        let (mut p, main) = test_support::program("main");
        let pair = p.shape(&[Class::Word, Class::Word]);
        p.define(main, |b, _| {
            let [zero, one, five, six, thousand] =
                [0, 1, 5, 6, 1000].map(|n| b.constant(Class::Word, n));
            let empty = b.buffer_empty(BUFFERS, pair);
            let [first, start] =
                b.buffer_push(BufferSlice::new(empty, zero, zero), pair, &[five, six]);
            let state = [first, start, one, zero, thousand];
            let initial = order.map(|from| state[from]);
            let read = b.loop_(&initial, &[Class::Word], |b, params| {
                let at = |from: usize| params[order.iter().position(|&o| o == from).unwrap()];
                let element = b.binary(Binary::Add, at(1), at(3));
                let kept = b.buffer_field(Class::Word, pair, [at(0), element].into(), 0);
                let slice = BufferSlice::new(at(0), at(1), at(2));
                let [replaced, from] = b.buffer_replace(slice, at(3), pair, &[kept, at(4)]);
                let written = b.binary(Binary::Add, from, at(3));
                let fields = [0, 1].map(|field| {
                    b.buffer_field(Class::Word, pair, [replaced, written].into(), field)
                });
                let sum = b.binary(Binary::Add, fields[0], fields[1]);
                b.break_(&[sum]);
            });
            let kept = b.buffer_field(Class::Word, pair, [first, start].into(), 1);
            let sum = b.binary(Binary::Add, read[0], kept);
            b.ret(&[sum]);
        });
        let config = fixed_heap(64, 512);
        let legalized = legalize(&p, config).unwrap();
        let evaluation = run(&legalized, main, &[], 64);
        assert_eq!(
            evaluation.returned(),
            Some(&[BigUint::from(1011u16)][..]),
            "{order:?}"
        );
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// A remainder by zero is the dividend. Here the dividend is too large for a
/// word, and the divisor has two bits and may be zero. The result is then still
/// an object, and has to be released.
///
/// It is released after taking its remainder by three, which only reads it.
#[test]
fn gives_up_a_large_remainder_by_a_narrow_divisor_of_zero() {
    let (mut p, main) = test_support::program_with_params("main", &[("divisor", Class::fixed(2))]);
    p.define(main, |b, params| {
        let max = b.constant(Class::Natural, u64::MAX);
        let large = b.binary(Binary::Mul, max, max);
        let divisor = b.convert(Class::Natural, params[0]);
        let remainder = b.binary(Binary::Mod, large, divisor);
        let three = b.constant(Class::Natural, 3);
        let last = b.binary(Binary::Mod, remainder, three);
        let word = b.convert(Class::fixed(8), last);
        b.ret(&[word]);
    });
    let config = fixed_heap(64, 512);
    let legalized = legalize(&p, config).unwrap();
    for (divisor, expected) in [(0u8, 0u8), (2, 1)] {
        let evaluation = run(&legalized, main, &[divisor.into()], 64);
        assert_eq!(
            evaluation.returned(),
            Some(&[expected.into()][..]),
            "{divisor}"
        );
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// Returns a configuration with a heap of `heap_bytes` that can't grow.
const fn fixed_heap(word_bits: u16, heap_bytes: usize) -> Config {
    Config {
        word_bits,
        heap: Heap::Globals { bytes: heap_bytes },
        inline_small: true,
        reference_counts: ReferenceCounts::Calls,
        join_routines: false,
        digit_runs: false,
        size_classes: false,
        word_access: WordAccess::Anywhere,
        blocks: block::Native::Nothing,
    }
}

#[test]
fn rejects_unsupported_representations() {
    for (source, target) in [
        (Class::Address, Class::Natural),
        (Class::Natural, Class::Address),
    ] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let value = b.constant(source, 1);
            b.convert(target, value);
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });
        assert!(legalize(&p, fixed_heap(64, 256)).is_err());
    }
    let (mut p, main) = test_support::program("main");
    // This number is wider than the machine's word. It has to be split into
    // words first, because legalizing it directly would read only one of them.
    p.define(main, |b, _| {
        let one = b.constant(Class::fixed(17), 1);
        let two = b.binary(Binary::Add, one, one);
        b.convert(Class::Natural, two);
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    assert!(
        legalize(&p, fixed_heap(16, 256))
            .unwrap_err()
            .contains("by splitting")
    );
    assert!(legalize(&split(&p, 16, 16), fixed_heap(16, 256)).is_ok());
}

#[test]
fn rejects_natural_host_arguments_as_addresses() {
    let mut routines = crate::platform::Routines::builtin();
    routines.push(crate::platform::Routine {
        name: "foreign".into(),
        parameters: vec![crate::platform::Parameter::Scalar(Class::Natural)],
        returns: crate::platform::Returns::Value(Class::Natural),
    });
    let (mut p, main) = test_support::program("main");
    let foreign = routines.declare(&mut p, "foreign");
    p.define(main, |b, _| {
        let natural = b.constant(Class::Natural, 1);
        b.call(foreign, &[natural]);
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let error = legalize(
        &p,
        Config {
            word_bits: 64,
            heap: Heap::Globals { bytes: 256 },
            inline_small: true,
            reference_counts: ReferenceCounts::Calls,
            join_routines: false,
            digit_runs: false,
            size_classes: false,
            word_access: WordAccess::Anywhere,
            blocks: block::Native::Nothing,
        },
    )
    .unwrap_err();
    assert!(error.contains("bigint ABI"), "{error}");
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "host setup, allocation fixture and observed failure ordering"
)]
fn halts_on_exhaustion_after_prior_effects() {
    for bits in [16, 32, 64] {
        let mut routines = crate::platform::Routines::builtin();
        routines.push(crate::platform::Routine {
            name: "mark".into(),
            parameters: vec![],
            returns: crate::platform::Returns::Unit,
        });
        let (mut p, main) = test_support::program("main");
        let mark = routines.declare(&mut p, "mark");
        p.define(main, |b, _| {
            b.call(mark, &[]);
            // This number is too large for an immediate, so each conversion
            // makes an object. It is a sum, because a constant would be laid
            // out before the program runs.
            let half = b.constant(Class::Word, natural::half(bits));
            let more = b.constant(Class::Word, 100);
            let word = b.binary(Binary::Add, half, more);
            // Both objects are read after the second one is made. The first is
            // therefore still live when the second is allocated.
            let first = b.convert(Class::Natural, word);
            let second = b.convert(Class::Natural, word);
            b.compare(Relation::Equal, first, second);
            b.call(mark, &[]);
            b.ret(&[word]);
        });
        let scalar = legalize(
            &p,
            Config {
                word_bits: bits,
                heap: Heap::Globals {
                    bytes: usize::from(bits / 8) * 4,
                },
                inline_small: true,
                reference_counts: ReferenceCounts::Calls,
                join_routines: false,
                digit_runs: false,
                size_classes: false,
                word_access: WordAccess::Anywhere,
                blocks: block::Native::Nothing,
            },
        )
        .unwrap();
        let mut host = TestHost::default();
        let result = evaluate::evaluate(
            &scalar,
            main,
            &[],
            evaluate::Config {
                word_bits: bits,
                ..evaluate::Config::default()
            },
            &mut host,
        )
        .unwrap();
        assert_eq!(result.halted().unwrap(), [BigUint::from(2u8)]);
        assert_eq!(host.calls, ["mark", "exit!"]);
    }
}

#[test]
fn rejects_implicit_host_argument_truncation() {
    // The sum of two counts may not fit in a word, but an exit status has to.
    let routines = crate::platform::Routines::builtin().with_word(64);
    let mut library = barb::fixture::Library::new();
    let (nat, add) = (library.nat, library.add);
    let world = tests::host(&mut library.program, nat);
    let main = library.program.declare_named(
        "main!",
        &[parameter("host", world.host), parameter("argc", nat)],
        world.never,
    );
    // Lowering gives a parameter named `argc` the range of a word.
    library.program.define(main, |b, args| {
        let n = args[1];
        let doubled = b.call(add, &[n, n]);
        b.call(world.exit, &[args[0], doubled])
    });
    library.program.set_entry(main);
    let error = tests::machine(library.program, &routines).unwrap_err();
    assert!(
        error.contains("host arguments must be proven to fit"),
        "{error}"
    );
    assert!(
        error.contains("no bound was found for what `main!` passes it"),
        "{error}"
    );

    let routines = crate::platform::Routines::builtin().with_word(16);
    let mut library = barb::fixture::Library::new();
    let one = library.number(1);
    let world = tests::host(&mut library.program, library.nat);
    let main =
        library
            .program
            .declare_named("main!", &[parameter("host", world.host)], world.never);
    library.program.define(main, |b, args| {
        let one = b.known(one);
        b.call(world.exit, &[args[0], one])
    });
    library.program.set_entry(main);
    tests::machine(library.program, &routines).unwrap();
}

#[test]
fn omits_runtime_sections_for_scalar_code() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let result = b.constant(Class::Word, 42);
        b.ret(&[result]);
    });
    let scalar = legalize(
        &p,
        Config {
            word_bits: 64,
            heap: Heap::Globals { bytes: 0 },
            inline_small: true,
            reference_counts: ReferenceCounts::Calls,
            join_routines: false,
            digit_runs: false,
            size_classes: false,
            word_access: WordAccess::Anywhere,
            blocks: block::Native::Nothing,
        },
    )
    .unwrap();
    assert_eq!(format!("{p:?}"), format!("{scalar:?}"));
}

/// Replacing an element of an unshared buffer releases the old natural in
/// place, without the routine that copies shared buffers. The old natural is an
/// object here, so it has to be freed.
#[test]
fn releases_natural_on_in_place_overwrite() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let naturals = b.shape(&[Class::Natural]);
        let max = b.constant(Class::Natural, u64::MAX);
        let large = b.binary(Binary::Add, max, max);
        let empty = b.buffer_empty(BUFFERS, naturals);
        let zero = b.constant(Class::Word, 0);
        let [buffer, start] =
            b.buffer_push(BufferSlice::new(empty, zero, zero), naturals, &[large]);
        let one = b.constant(Class::Word, 1);
        let seven = b.constant(Class::Natural, 7);
        let [buffer, start] = b.buffer_replace(
            BufferSlice::new(buffer, start, one),
            zero,
            naturals,
            &[seven],
        );
        let read = b.buffer_field(Class::Natural, naturals, [buffer, start].into(), 0);
        let value = b.convert(Class::fixed(8), read);
        b.ret(&[value]);
    });
    let config = fixed_heap(64, 512);
    let legalized = legalize(&source, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(7u8)]);
    let own = legalized
        .functions()
        .iter()
        .position(|function| legalized.name(function.name).starts_with("seq.own"))
        .expect("a routine copying a shared buffer");
    assert_eq!(evaluation.counts.calls[own], 0);
    no_live_objects(&legalized, &evaluation, config);
}

/// Reverses the first two of three words and puts them before the third, all in
/// the same buffer. The buffer is unshared, so the words are swapped in place,
/// one at a time and without a call.
#[test]
fn reverses_unique_prefix_in_place() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(BUFFERS, word);
        let mut list = BufferSlice::new(empty, zero, zero);
        for (value, len) in [(3, 1), (2, 2), (1, 3)] {
            let value = b.constant(Class::Word, value);
            let [buffer, start] = b.buffer_push(list, word, &[value]);
            list = BufferSlice::new(buffer, start, b.constant(Class::Word, len));
        }
        let BufferSlice { buffer, start, .. } = list;
        let two = b.constant(Class::Word, 2);
        let one = b.constant(Class::Word, 1);
        let rest = b.binary(Binary::Add, start, two);
        let turned = b.buffer_prepend(
            BufferSlice::new(buffer, rest, one),
            BufferSlice::new(buffer, start, two),
            word,
        );
        let first = b.buffer_field(Class::Word, word, turned.into(), 0);
        let next = b.binary(Binary::Add, turned[1], one);
        let second = b.buffer_field(Class::Word, word, [turned[0], next].into(), 0);
        let both = b.binary(Binary::Mul, first, two);
        let both = b.binary(Binary::Add, both, second);
        b.ret(&[both]);
    });
    let config = fixed_heap(64, 512);
    let legalized = legalize(&source, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(5u8)]);
    for name in ["seq.reverse", "seq.copy_reversed", "seq.room"] {
        let called = calls_to(&legalized, &evaluation, name);
        assert_eq!(called, 0, "{name}");
    }
    no_live_objects(&legalized, &evaluation, config);
}

/// Returns the number of calls that a run made to routines whose names start
/// with `name`.
fn calls_to(legalized: &Program, evaluation: &Evaluation, name: &str) -> u64 {
    legalized
        .functions()
        .iter()
        .enumerate()
        .filter(|(_, function)| legalized.name(function.name).starts_with(name))
        .map(|(at, _)| evaluation.counts.calls[at])
        .sum()
}

/// Does the same with a list that is still used afterwards. The reversed front
/// and the rest are copied to a new buffer, one word at a time and without a
/// call, and the old list stays as it was.
#[test]
fn copies_aliased_prefix_before_reversing() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(BUFFERS, word);
        let mut list = BufferSlice::new(empty, zero, zero);
        for (value, len) in [(3, 1), (2, 2), (1, 3)] {
            let value = b.constant(Class::Word, value);
            let [buffer, start] = b.buffer_push(list, word, &[value]);
            list = BufferSlice::new(buffer, start, b.constant(Class::Word, len));
        }
        let BufferSlice { buffer, start, .. } = list;
        let two = b.constant(Class::Word, 2);
        let one = b.constant(Class::Word, 1);
        let rest = b.binary(Binary::Add, start, two);
        let turned = b.buffer_prepend(
            BufferSlice::new(buffer, rest, one),
            BufferSlice::new(buffer, start, two),
            word,
        );
        let mut result = b.buffer_field(Class::Word, word, [buffer, start].into(), 0);
        for at in 0..3 {
            let at = b.constant(Class::Word, at);
            let at = b.binary(Binary::Add, turned[1], at);
            let element = b.buffer_field(Class::Word, word, [turned[0], at].into(), 0);
            let ten = b.constant(Class::Word, 10);
            result = b.binary(Binary::Mul, result, ten);
            result = b.binary(Binary::Add, result, element);
        }
        b.ret(&[result]);
    });
    let config = fixed_heap(64, 4096);
    let legalized = legalize(&source, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    let returned = evaluation.returned();
    assert_eq!(returned, Some(&[BigUint::from(1213u16)][..]));
    for name in ["seq.copy_reversed", "seq.room"] {
        assert_eq!(calls_to(&legalized, &evaluation, name), 0, "{name}");
    }
    no_live_objects(&legalized, &evaluation, config);
}

/// Returns a program that moves the last three of the words 1, 2, 3, 4 one
/// place forward in an unshared list. It returns the list as decimal digits,
/// 2344.
fn moved_within() -> (Program, FunctionId) {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(BUFFERS, word);
        let mut list = BufferSlice::new(empty, zero, zero);
        for (value, len) in [(4, 1), (3, 2), (2, 3), (1, 4)] {
            let value = b.constant(Class::Word, value);
            let [buffer, start] = b.buffer_push(list, word, &[value]);
            list = BufferSlice::new(buffer, start, b.constant(Class::Word, len));
        }
        let (one, three) = (b.constant(Class::Word, 1), b.constant(Class::Word, 3));
        let moved = b.buffer_move(list, BufferMove::new(one, three, zero), word);
        let mut result = zero;
        for at in 0..4 {
            let at = b.constant(Class::Word, at);
            let at = b.binary(Binary::Add, moved[1], at);
            let element = b.buffer_field(Class::Word, word, [moved[0], at].into(), 0);
            let ten = b.constant(Class::Word, 10);
            result = b.binary(Binary::Mul, result, ten);
            result = b.binary(Binary::Add, result, element);
        }
        b.ret(&[result]);
    });
    (source, main)
}

/// If the target supports block copies, the move is one block copy downward,
/// without a call to `seq.move`. The interpreter checks that such a copy writes
/// at or below the address it reads from.
#[test]
fn moves_overlapping_words_by_a_block_copy() {
    let (source, main) = moved_within();
    let config = Config {
        blocks: block::Native::Moves(block::Placement::Inline),
        ..fixed_heap(64, 4096)
    };
    let legalized = legalize(&source, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    assert_eq!(evaluation.returned(), Some(&[BigUint::from(2344u16)][..]));
    assert_eq!(calls_to(&legalized, &evaluation, "seq.move"), 0);
    let wanted = block::Block::new(block::BlockKind::Copy(block::Overlap::Downward));
    let copies = |op: &Op| matches!(op, Op::Block { block, .. } if *block == wanted);
    assert!(legalized.ops.iter().any(copies));
}

/// Moves words forward in an unshared list. They are copied from front to back
/// without a call, so each is read before it is overwritten. A target with
/// little room for code calls the routine.
#[test]
fn moves_overlapping_words_within_buffer() {
    let (source, main) = moved_within();
    let mut moves = Vec::new();
    for inline_small in [true, false] {
        let config = Config {
            inline_small,
            ..fixed_heap(64, 4096)
        };
        let legalized = legalize(&source, config).unwrap();
        let evaluation = run(&legalized, main, &[], 64);
        let returned = evaluation.returned();
        assert_eq!(returned, Some(&[BigUint::from(2344u16)][..]));
        no_live_objects(&legalized, &evaluation, config);
        moves.push(calls_to(&legalized, &evaluation, "seq.move"));
    }
    assert_eq!(moves, [0, 1]);
}

/// These elements are two bytes wide, as in a list of naturals below 65536. The
/// first prepend reverses a list in front of another, and copies it two bytes
/// at a time.
///
/// The second reverses an unshared list in front of an empty one, which is done
/// in place. Neither calls a routine to copy or reverse elements.
#[test]
fn prepends_two_byte_elements_into_buffer() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let short = b.shape(&[Class::fixed(16)]);
        let zero = b.constant(Class::Word, 0);
        let mut lists = Vec::new();
        for values in [&[3u64][..], &[2, 1], &[5, 4]] {
            let mut list = BufferSlice::new(b.buffer_empty(BUFFERS, short), zero, zero);
            for (len, &value) in (1..).zip(values.iter().rev()) {
                let value = b.constant(Class::fixed(16), value);
                let [buffer, start] = b.buffer_push(list, short, &[value]);
                list = BufferSlice::new(buffer, start, b.constant(Class::Word, len));
            }
            lists.push(list);
        }
        let empty = BufferSlice::new(b.buffer_empty(BUFFERS, short), zero, zero);
        let turned = b.buffer_prepend(empty, lists[2], short);
        let joined = b.buffer_prepend(lists[0], lists[1], short);
        let mut result = zero;
        let ten = b.constant(Class::Word, 10);
        for (list, len) in [(turned, 2), (joined, 3)] {
            for at in 0..len {
                let at = b.constant(Class::Word, at);
                let at = b.binary(Binary::Add, list[1], at);
                let element = b.buffer_field(Class::fixed(16), short, [list[0], at].into(), 0);
                let element = b.convert(Class::Word, element);
                result = b.binary(Binary::Mul, result, ten);
                result = b.binary(Binary::Add, result, element);
            }
        }
        b.ret(&[result]);
    });
    let config = fixed_heap(64, 4096);
    let legalized = legalize(&source, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    let returned = evaluation.returned();
    assert_eq!(returned, Some(&[BigUint::from(45_123u32)][..]));
    for name in ["seq.copy_reversed", "seq.reverse"] {
        assert_eq!(calls_to(&legalized, &evaluation, name), 0, "{name}");
    }
    no_live_objects(&legalized, &evaluation, config);
}

/// On a 16-bit target, reversing an unshared list of bytes in front of an empty
/// list is done in place, without a call. Elements of three bytes need the
/// routine.
#[test]
fn turns_bytes_in_place_without_the_routine() {
    for (bits, calls) in [(8, 0), (24, 1)] {
        let (mut source, main) = test_support::program("main");
        source.define(main, |b, _| {
            let element = b.shape(&[Class::fixed(bits)]);
            let zero = b.constant(Class::Word, 0);
            let mut list = BufferSlice::new(b.buffer_empty(BUFFERS, element), zero, zero);
            for (len, value) in (1..).zip([3u64, 2, 1]) {
                let value = b.constant(Class::fixed(bits), value);
                let [buffer, start] = b.buffer_push(list, element, &[value]);
                list = BufferSlice::new(buffer, start, b.constant(Class::Word, len));
            }
            let empty = BufferSlice::new(b.buffer_empty(BUFFERS, element), zero, zero);
            let turned = b.buffer_prepend(empty, list, element);
            let mut result = zero;
            let ten = b.constant(Class::Word, 10);
            for at in 0..3 {
                let at = b.constant(Class::Word, at);
                let at = b.binary(Binary::Add, turned[1], at);
                let value = b.buffer_field(Class::fixed(bits), element, [turned[0], at].into(), 0);
                let value = b.convert(Class::Word, value);
                result = b.binary(Binary::Mul, result, ten);
                result = b.binary(Binary::Add, result, value);
            }
            b.ret(&[result]);
        });
        let config = fixed_heap(16, 512);
        let legalized = legalize(&source, config).unwrap();
        let evaluation = run(&legalized, main, &[], 16);
        let returned = evaluation.returned();
        assert_eq!(returned, Some(&[BigUint::from(321u16)][..]), "{bits}");
        assert_eq!(
            calls_to(&legalized, &evaluation, "seq.reverse"),
            calls,
            "{bits}"
        );
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// Defines `made(n)`, which builds a perfect tree of depth `n`. Every leaf is
/// the same object, which holds seven and is laid out before the program runs.
fn define_tree_builder(source: &mut Program, build_tree: FunctionId) {
    source.define(build_tree, |b, args| {
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, args[0], zero);
        let tree = b.if_(
            done,
            &[Class::Cell(CELLS)],
            |b| {
                let leaf = b.shape(&[Class::fixed(8)]);
                let seven = b.known(
                    Known {
                        tag: Some(0),
                        shape: leaf,
                        count: 1,
                        leaves: KnownLeaves::numbers(&[7]),
                    },
                    CELLS,
                );
                b.yield_(&[seven]);
            },
            |b| {
                let one = b.constant(Class::Word, 1);
                let less = b.binary(Binary::Sub, args[0], one);
                let left = b.call_one(build_tree, &[less]);
                let right = b.call_one(build_tree, &[less]);
                let node = b.shape(&[Class::Cell(CELLS), Class::Cell(CELLS)]);
                let tree = b.cell(CELLS, 1, node, &[left, right]);
                b.yield_(&[tree]);
            },
        )[0];
        b.ret(&[tree]);
    });
}

/// Defines `sum(tree)`, which adds up the leaves of a tree.
fn define_sum(source: &mut Program, sum: FunctionId) {
    source.define(sum, |b, args| {
        let tag = b.cell_tag(args[0]);
        let zero = b.constant(Class::Word, 0);
        let leaf = b.compare(Relation::Equal, tag, zero);
        let total = b.if_(
            leaf,
            &[Class::Word],
            |b| {
                let shape = b.shape(&[Class::fixed(8)]);
                let n = b.cell_field(Class::fixed(8), shape, args[0], 0);
                let n = b.convert(Class::Word, n);
                b.yield_(&[n]);
            },
            |b| {
                let node = b.shape(&[Class::Cell(CELLS), Class::Cell(CELLS)]);
                let left = b.cell_field(Class::Cell(CELLS), node, args[0], 0);
                let right = b.cell_field(Class::Cell(CELLS), node, args[0], 1);
                let left = b.call_one(sum, &[left]);
                let right = b.call_one(sum, &[right]);
                let total = b.binary(Binary::Add, left, right);
                b.yield_(&[total]);
            },
        )[0];
        b.ret(&[total]);
    });
}

/// Declares and defines `made` and `sum`, and returns them in that order.
fn define_tree(source: &mut Program) -> (FunctionId, FunctionId) {
    let build_tree = source.declare("made", &[Class::Word], &[Class::Cell(CELLS)]);
    let sum = source.declare("sum", &[Class::Cell(CELLS)], &[Class::Word]);
    define_tree_builder(source, build_tree);
    define_sum(source, sum);
    (build_tree, sum)
}

const GROWING_HEAP: Config = Config {
    word_bits: 64,
    heap: Heap::Requested { first_bytes: 4096 },
    inline_small: true,
    reference_counts: ReferenceCounts::Calls,
    join_routines: false,
    digit_runs: false,
    size_classes: false,
    word_access: WordAccess::Anywhere,
    blocks: block::Native::Nothing,
};

fn builds_in_a_region(legalized: &Program) -> bool {
    legalized
        .functions()
        .iter()
        .any(|function| legalized.name(function.name) == "region.bump")
}

/// The use that a loop makes of the two trees it carries.
#[derive(Clone, Copy)]
enum Carried {
    Unchanged,
    Swapped,
    Returned,
}

/// Returns a `main` that builds two trees and runs a loop for four rounds. Each
/// round adds the sum of the first tree carried. After the loop, the sum of the
/// second tree is added.
fn sums_trees_in_a_loop(carried: Carried) -> (Program, FunctionId) {
    let (mut source, main) = test_support::program("main");
    let (build_tree, sum) = define_tree(&mut source);
    source.define(main, |b, _| {
        let depth = b.constant(Class::Word, 3);
        let first = b.call_one(build_tree, &[depth]);
        let deeper = b.constant(Class::Word, 4);
        let second = b.call_one(build_tree, &[deeper]);
        let rounds = b.constant(Class::Word, 4);
        let zero = b.constant(Class::Word, 0);
        let results: &[Class] = match carried {
            Carried::Returned => &[Class::Word, Class::Cell(CELLS)],
            Carried::Unchanged | Carried::Swapped => &[Class::Word],
        };
        let left = b.loop_(&[rounds, first, second, zero], results, |b, state| {
            b.exit_unless(state[0], |b| match carried {
                Carried::Returned => b.break_(&[state[3], state[2]]),
                Carried::Unchanged | Carried::Swapped => b.break_(&[state[3]]),
            });
            let one = b.constant(Class::Word, 1);
            let fewer = b.binary(Binary::Sub, state[0], one);
            let leaves = b.call_one(sum, &[state[1]]);
            let total = b.binary(Binary::Add, state[3], leaves);
            match carried {
                Carried::Swapped => b.continue_(&[fewer, state[2], state[1], total]),
                Carried::Unchanged | Carried::Returned => {
                    b.continue_(&[fewer, state[1], state[2], total]);
                }
            }
        });
        let last = match carried {
            Carried::Returned => left[1],
            Carried::Unchanged | Carried::Swapped => second,
        };
        let leaves = b.call_one(sum, &[last]);
        let total = b.binary(Binary::Add, left[0], leaves);
        b.ret(&[total]);
    });
    (source, main)
}

/// If a loop passes on a tree unchanged, it only reads the tree. The tree is
/// then built in a region, which is freed after the loop.
///
/// If the loop passes the tree on in another parameter or returns it, the tree
/// might be used after the region is freed, so it is built in cells.
#[test]
fn builds_tree_carried_unchanged_by_a_loop_in_a_region() {
    let cases = [
        (Carried::Unchanged, true, 4 * 7 * 8 + 7 * 16_u32),
        (Carried::Swapped, false, 2 * 7 * 8 + 2 * 7 * 16 + 7 * 16),
        (Carried::Returned, false, 4 * 7 * 8 + 7 * 16),
    ];
    for (carried, in_a_region, total) in cases {
        let (source, main) = sums_trees_in_a_loop(carried);
        let legalized = legalize(&source, GROWING_HEAP).unwrap();
        assert_eq!(builds_in_a_region(&legalized), in_a_region);
        let evaluation = run(&legalized, main, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(total)]);
    }
}

/// Defines `made(n)`, which builds a perfect tree of depth `n`, and
/// `nodes(tree)`, which counts its cells including the leaves.
///
/// The leaves have no fields, so a region stores the nodes without a tag.
fn define_bare_tree(source: &mut Program) -> (FunctionId, FunctionId) {
    let made = source.declare("made", &[Class::Word], &[Class::Cell(CELLS)]);
    let nodes = source.declare("nodes", &[Class::Cell(CELLS)], &[Class::Word]);
    define_bare_builder(source, made);
    define_node_count(source, nodes);
    (made, nodes)
}

fn define_bare_builder(source: &mut Program, made: FunctionId) {
    source.define(made, |b, args| {
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, args[0], zero);
        let tree = b.if_(
            done,
            &[Class::Cell(CELLS)],
            |b| {
                let none = b.shape(&[]);
                let leaf = b.cell(CELLS, 0, none, &[]);
                b.yield_(&[leaf]);
            },
            |b| {
                let one = b.constant(Class::Word, 1);
                let less = b.binary(Binary::Sub, args[0], one);
                let left = b.call_one(made, &[less]);
                let right = b.call_one(made, &[less]);
                let node = b.shape(&[Class::Cell(CELLS), Class::Cell(CELLS)]);
                let tree = b.cell(CELLS, 1, node, &[left, right]);
                b.yield_(&[tree]);
            },
        )[0];
        b.ret(&[tree]);
    });
}

fn define_node_count(source: &mut Program, nodes: FunctionId) {
    source.define(nodes, |b, args| {
        let tag = b.cell_tag(args[0]);
        let zero = b.constant(Class::Word, 0);
        let leaf = b.compare(Relation::Equal, tag, zero);
        let count = b.if_(
            leaf,
            &[Class::Word],
            |b| {
                let one = b.constant(Class::Word, 1);
                b.yield_(&[one]);
            },
            |b| {
                let node = b.shape(&[Class::Cell(CELLS), Class::Cell(CELLS)]);
                let left = b.cell_field(Class::Cell(CELLS), node, args[0], 0);
                let right = b.cell_field(Class::Cell(CELLS), node, args[0], 1);
                let left = b.call_one(nodes, &[left]);
                let right = b.call_one(nodes, &[right]);
                let one = b.constant(Class::Word, 1);
                let below = b.binary(Binary::Add, left, right);
                let count = b.binary(Binary::Add, below, one);
                b.yield_(&[count]);
            },
        )[0];
        b.ret(&[count]);
    });
}

/// A tree of 511 nodes needs several chunks, on 32-bit and 64-bit words and
/// with or without a tag in each node. On a 16-bit word it is built in counted
/// cells.
#[test]
fn builds_tree_of_several_chunks_in_a_region_whatever_the_word() {
    for (word_bits, in_a_region) in [(16, false), (32, true), (64, true)] {
        for tagged in [true, false] {
            let (mut source, main) = test_support::program("main");
            let (made, read) = if tagged {
                define_tree(&mut source)
            } else {
                define_bare_tree(&mut source)
            };
            source.define(main, |b, _| {
                let depth = b.constant(Class::Word, 9);
                let tree = b.call_one(made, &[depth]);
                let total = b.call_one(read, &[tree]);
                b.ret(&[total]);
            });
            let config = Config {
                word_bits,
                ..GROWING_HEAP
            };
            let legalized = legalize(&source, config).unwrap();
            assert_eq!(builds_in_a_region(&legalized), in_a_region, "{word_bits}");
            let evaluation = run(&legalized, main, &[], word_bits);
            let total: u32 = if tagged { 7 * 512 } else { 1023 };
            assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(total)]);
        }
    }
}

/// A second claim to the root would release its chunks twice, so this tree is
/// built in cells.
#[test]
fn builds_claimed_tree_in_cells() {
    let (mut source, main) = test_support::program("main");
    let (build_tree, sum) = define_tree(&mut source);
    source.define(main, |b, _| {
        let depth = b.constant(Class::Word, 3);
        let root = b.call_one(build_tree, &[depth]);
        b.claim(root);
        let total = b.call_one(sum, &[root]);
        b.release(root);
        b.ret(&[total]);
    });
    let legalized = legalize(&source, GROWING_HEAP).unwrap();
    assert!(!builds_in_a_region(&legalized));
    let evaluation = run(&legalized, main, &[], 64);
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(56_u32)]);
}

#[test]
#[should_panic(expected = "a region node has no count, but `made` counts one")]
fn rejects_release_of_region_node_by_its_constructor() {
    let (mut source, main) = test_support::program("main");
    let build_tree = source.declare("made", &[Class::Word], &[Class::Cell(CELLS)]);
    let sum = source.declare("sum", &[Class::Cell(CELLS)], &[Class::Word]);
    source.define(build_tree, |b, args| {
        let one = b.constant(Class::Word, 1);
        let less = b.binary(Binary::Sub, args[0], one);
        let left = b.call_one(build_tree, &[less]);
        b.release(left);
        let node = b.shape(&[Class::Cell(CELLS)]);
        let tree = b.cell(CELLS, 1, node, &[left]);
        b.ret(&[tree]);
    });
    define_sum(&mut source, sum);
    source.define(main, |b, _| {
        let depth = b.constant(Class::Word, 3);
        let root = b.call_one(build_tree, &[depth]);
        let total = b.call_one(sum, &[root]);
        b.ret(&[total]);
    });
    let _ = legalize(&source, GROWING_HEAP);
}

/// A tree in a region may refer to objects laid out before the program runs.
/// They are read in place, with their fields where any other object has them,
/// and they aren't freed with the region.
#[test]
fn serializes_region_constructor_objects_statically() {
    let (mut source, main) = test_support::program("main");
    let (build_tree, sum) = define_tree(&mut source);
    source.define(main, |b, _| {
        let depth = b.constant(Class::Word, 6);
        let tree = b.call_one(build_tree, &[depth]);
        let total = b.call_one(sum, &[tree]);
        b.ret(&[total]);
    });
    let legalized = legalize(&source, GROWING_HEAP).unwrap();
    assert!(builds_in_a_region(&legalized), "made builds in a region");
    let evaluation = run(&legalized, main, &[], 64);
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(7u32 << 6)]);
}

/// The use that the arms of the constructor's last branch make of the two
/// children.
#[derive(Clone, Copy)]
enum Arms {
    StoreBoth,
    DropOne,
}

/// Defines `made(n)`, which builds a tree of depth `n`. Each call builds two
/// children, and then a branch chooses the node to make from them.
fn define_branching_builder(source: &mut Program, build_tree: FunctionId, arms: Arms) {
    source.define(build_tree, |b, args| {
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, args[0], zero);
        let tree = b.if_(
            done,
            &[Class::Cell(CELLS)],
            |b| {
                let leaf = b.shape(&[Class::fixed(8)]);
                let seven = b.constant(Class::fixed(8), 7);
                let tree = b.cell(CELLS, 0, leaf, &[seven]);
                b.yield_(&[tree]);
            },
            |b| {
                let one = b.constant(Class::Word, 1);
                let less = b.binary(Binary::Sub, args[0], one);
                let children = [
                    b.call_one(build_tree, &[less]),
                    b.call_one(build_tree, &[less]),
                ];
                let odd = b.binary(Binary::And, args[0], one);
                let tree = chosen_node(b, odd, children, arms);
                b.yield_(&[tree]);
            },
        )[0];
        b.ret(&[tree]);
    });
}

fn chosen_node(b: &mut Builder, odd: ValueId, [left, right]: [ValueId; 2], arms: Arms) -> ValueId {
    let node = b.shape(&[Class::Cell(CELLS), Class::Cell(CELLS)]);
    b.if_(
        odd,
        &[Class::Cell(CELLS)],
        |b| {
            let tree = b.cell(CELLS, 1, node, &[left, right]);
            b.yield_(&[tree]);
        },
        |b| match arms {
            Arms::StoreBoth => {
                let tree = b.cell(CELLS, 1, node, &[right, left]);
                b.yield_(&[tree]);
            }
            Arms::DropOne => b.yield_(&[left]),
        },
    )[0]
}

/// A constructor may build cells and then choose in a branch how to store them.
/// If an arm drops one, the region would keep it until the whole tree is freed.
/// Such a tree is built in counted cells.
#[test]
fn builds_tree_whose_branches_store_every_child_in_a_region() {
    for (arms, in_a_region, leaves) in [(Arms::StoreBoth, true, 16_u32), (Arms::DropOne, false, 4)]
    {
        let (mut source, main) = test_support::program("main");
        let build_tree = source.declare("made", &[Class::Word], &[Class::Cell(CELLS)]);
        let sum = source.declare("sum", &[Class::Cell(CELLS)], &[Class::Word]);
        define_branching_builder(&mut source, build_tree, arms);
        define_sum(&mut source, sum);
        source.define(main, |b, _| {
            let depth = b.constant(Class::Word, 4);
            let tree = b.call_one(build_tree, &[depth]);
            let total = b.call_one(sum, &[tree]);
            b.ret(&[total]);
        });
        let legalized = legalize(&source, GROWING_HEAP).unwrap();
        assert_eq!(builds_in_a_region(&legalized), in_a_region);
        let evaluation = run(&legalized, main, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(7 * leaves)]);
    }
}

/// The use that `grown` makes of the tree built so far. `grown` is one of a
/// group of functions that build a tree together.
#[derive(Clone, Copy)]
enum Grown {
    /// Stores it, or drops a node, depending on the arms of `chosen_node`.
    Chooses(Arms),
    /// Reads its tag to choose the arm, and stores it in both.
    ReadsTag,
}

/// Defines two functions that call each other, so neither builds the tree
/// alone.
///
/// `made(n)` returns a leaf of seven if `n` is zero, and otherwise
/// `grown(made(n - 1), n)`. `grown(tree, n)` returns a node of `tree` and
/// `made(n - 1)`.
fn define_group(source: &mut Program, grown: Grown) -> FunctionId {
    let made = source.declare("made", &[Class::Word], &[Class::Cell(CELLS)]);
    let grown_by = source.declare(
        "grown",
        &[Class::Cell(CELLS), Class::Word],
        &[Class::Cell(CELLS)],
    );
    source.define(made, |b, args| {
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, args[0], zero);
        let tree = b.if_(
            done,
            &[Class::Cell(CELLS)],
            |b| {
                let leaf = b.shape(&[Class::fixed(8)]);
                let seven = b.constant(Class::fixed(8), 7);
                let tree = b.cell(CELLS, 0, leaf, &[seven]);
                b.yield_(&[tree]);
            },
            |b| {
                let one = b.constant(Class::Word, 1);
                let less = b.binary(Binary::Sub, args[0], one);
                let so_far = b.call_one(made, &[less]);
                let tree = b.call_one(grown_by, &[so_far, args[0]]);
                b.yield_(&[tree]);
            },
        )[0];
        b.ret(&[tree]);
    });
    source.define(grown_by, |b, args| {
        let one = b.constant(Class::Word, 1);
        let less = b.binary(Binary::Sub, args[1], one);
        let right = b.call_one(made, &[less]);
        let tree = grown_node(b, grown, [args[0], right], args[1]);
        b.ret(&[tree]);
    });
    made
}

fn grown_node(b: &mut Builder, grown: Grown, [so_far, right]: [ValueId; 2], n: ValueId) -> ValueId {
    match grown {
        Grown::Chooses(arms) => {
            let one = b.constant(Class::Word, 1);
            let odd = b.binary(Binary::And, n, one);
            chosen_node(b, odd, [so_far, right], arms)
        }
        Grown::ReadsTag => {
            let tag = b.cell_tag(so_far);
            let zero = b.constant(Class::Word, 0);
            let leaf = b.compare(Relation::Equal, tag, zero);
            chosen_node(b, leaf, [so_far, right], Arms::StoreBoth)
        }
    }
}

/// Functions that call each other to build one tree share its region. If one of
/// them drops a node or reads a cell, the tree is built in counted cells.
#[test]
fn builds_tree_of_a_group_in_a_region() {
    let cases = [
        (Grown::Chooses(Arms::StoreBoth), true, 16_u32),
        (Grown::Chooses(Arms::DropOne), false, 4),
        (Grown::ReadsTag, false, 16),
    ];
    for (grown, in_a_region, leaves) in cases {
        let (mut source, main) = test_support::program("main");
        let made = define_group(&mut source, grown);
        let sum = source.declare("sum", &[Class::Cell(CELLS)], &[Class::Word]);
        define_sum(&mut source, sum);
        source.define(main, |b, _| {
            let depth = b.constant(Class::Word, 4);
            let tree = b.call_one(made, &[depth]);
            let total = b.call_one(sum, &[tree]);
            b.ret(&[total]);
        });
        let legalized = legalize(&source, GROWING_HEAP).unwrap();
        assert_eq!(builds_in_a_region(&legalized), in_a_region);
        let evaluation = run(&legalized, main, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(7 * leaves)]);
    }
}

/// A cell's tag and variant share the first word with its size if they fit
/// there. Otherwise they are stored after the count.
///
/// A tag of 300 is too large to share a word of 16 or 32 bits, and one of
/// 70,000 is too large for a word of 64 bits.
///
/// The cell must be readable in both forms, and must release its fields when it
/// is freed.
#[test]
fn reads_and_frees_cells_whatever_their_header() {
    let cases = [
        (16, 3_u32),
        (16, 300),
        (32, 3),
        (32, 300),
        (64, 300),
        (64, 70_000),
    ];
    for (word_bits, tag) in cases {
        let (mut source, main) = test_support::program("main");
        source.define(main, |b, _| {
            let boxed = b.shape(&[Class::Natural]);
            let pair = b.shape(&[Class::Cell(CELLS), Class::fixed(8)]);
            let max = b.constant(Class::Natural, u64::MAX);
            let large = b.binary(Binary::Add, max, max);
            let inner = b.cell(CELLS, tag, boxed, &[large]);
            let nine = b.constant(Class::fixed(8), 9);
            let outer = b.cell(CELLS, tag + 1, pair, &[inner, nine]);
            let read = b.cell_tag(outer);
            let field = b.cell_field(Class::fixed(8), pair, outer, 1);
            let field = b.convert(Class::Word, field);
            let sum = b.binary(Binary::Add, read, field);
            b.ret(&[sum]);
        });
        let config = fixed_heap(word_bits, 512);
        let legalized = legalize(&source, config).unwrap();
        let evaluation = run(&legalized, main, &[], word_bits);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(tag + 10)]);
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// The shapes of two types: `Number(U64)` or `Add(Expr, Expr)`, and `Leaf(Nat)`
/// or `Pair(Named, Named)`. Their inner nodes have the same shape, and both
/// leaves have tag 0.
#[derive(Clone, Copy)]
struct TwoTypes {
    ty: TypeId,
    number: ShapeId,
    leaf: ShapeId,
    node: ShapeId,
}

impl TwoTypes {
    fn of(b: &mut Builder<'_>, ty: TypeId) -> Self {
        Self {
            ty,
            number: b.shape(&[Class::Word]),
            leaf: b.shape(&[Class::Natural]),
            node: b.shape(&[Class::Cell(ty), Class::Cell(ty)]),
        }
    }

    fn number(self, b: &mut Builder<'_>) -> ValueId {
        let three = b.constant(Class::Word, 3);
        b.cell(self.ty, 0, self.number, &[three])
    }

    /// Builds a leaf with a natural that is too large to be an immediate.
    fn leaf(self, b: &mut Builder<'_>) -> ValueId {
        self.leaf_tagged(b, 0)
    }

    fn leaf_tagged(self, b: &mut Builder<'_>, tag: u32) -> ValueId {
        let max = b.constant(Class::Natural, u64::MAX);
        let large = b.binary(Binary::Add, max, max);
        b.cell(self.ty, tag, self.leaf, &[large])
    }
}

/// Defines `name(depth)`, which builds a perfect tree of one of the
/// [`TwoTypes`].
fn define_two_type_tree(
    source: &mut Program,
    name: &str,
    ty: TypeId,
    leaf: fn(TwoTypes, &mut Builder<'_>) -> ValueId,
) -> FunctionId {
    let tree = source.declare(name, &[Class::Word], &[Class::Cell(ty)]);
    source.define(tree, |b, args| {
        let types = TwoTypes::of(b, ty);
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, args[0], zero);
        let built = b.if_(
            done,
            &[Class::Cell(ty)],
            |b| {
                let leaf = leaf(types, b);
                b.yield_(&[leaf]);
            },
            |b| {
                let one = b.constant(Class::Word, 1);
                let less = b.binary(Binary::Sub, args[0], one);
                let left = b.call_one(tree, &[less]);
                let right = b.call_one(tree, &[less]);
                let node = b.cell(ty, 1, types.node, &[left, right]);
                b.yield_(&[node]);
            },
        )[0];
        b.ret(&[built]);
    });
    tree
}

/// Defines `name(tree)`, which counts the leaves of a tree of [`TwoTypes`].
fn define_leaf_count(source: &mut Program, name: &str, ty: TypeId) -> FunctionId {
    let count = source.declare(name, &[Class::Cell(ty)], &[Class::Word]);
    source.define(count, |b, args| {
        let types = TwoTypes::of(b, ty);
        let tag = b.cell_tag(args[0]);
        let zero = b.constant(Class::Word, 0);
        let leaf = b.compare(Relation::Equal, tag, zero);
        let total = b.if_(
            leaf,
            &[Class::Word],
            |b| {
                let one = b.constant(Class::Word, 1);
                b.yield_(&[one]);
            },
            |b| {
                let left = b.cell_field(Class::Cell(ty), types.node, args[0], 0);
                let right = b.cell_field(Class::Cell(ty), types.node, args[0], 1);
                let left = b.call_one(count, &[left]);
                let right = b.call_one(count, &[right]);
                let total = b.binary(Binary::Add, left, right);
                b.yield_(&[total]);
            },
        )[0];
        b.ret(&[total]);
    });
    count
}

fn releasing_configs() -> impl Iterator<Item = Config> {
    [
        (64, ReferenceCounts::Inline),
        (64, ReferenceCounts::Calls),
        (32, ReferenceCounts::Inline),
        (16, ReferenceCounts::Calls),
    ]
    .into_iter()
    .map(|(word_bits, reference_counts)| Config {
        reference_counts,
        ..fixed_heap(word_bits, 8192)
    })
}

/// Each tree is read twice, so it is shared during the first read. The last
/// read only needs the root, and then the whole tree is released.
///
/// Each type has its own release routine. One releases the natural in each
/// leaf, and the other releases nothing there.
#[test]
fn frees_shared_trees_of_two_types_alike_in_shape() {
    let (mut source, main) = test_support::program_with_params("main", &[("depth", Class::Word)]);
    let named_type = source.declare_type("Named", Holds::Cells);
    let expr = define_two_type_tree(&mut source, "expr", CELLS, TwoTypes::number);
    let named = define_two_type_tree(&mut source, "named", named_type, TwoTypes::leaf);
    let count_expr = define_leaf_count(&mut source, "count_expr", CELLS);
    let count_named = define_leaf_count(&mut source, "count_named", named_type);
    source.define(main, |b, args| {
        let expr = b.call_one(expr, &[args[0]]);
        let named = b.call_one(named, &[args[0]]);
        let leaves = b.call_one(count_expr, &[expr]);
        let more = b.call_one(count_named, &[named]);
        let leaves = b.binary(Binary::Add, leaves, more);
        let root = b.cell_tag(expr);
        let leaves = b.binary(Binary::Add, leaves, root);
        let root = b.cell_tag(named);
        let total = b.binary(Binary::Add, leaves, root);
        b.ret(&[total]);
    });
    for config in releasing_configs() {
        let legalized = legalize(&source, config).unwrap();
        let routines = legalized
            .functions()
            .iter()
            .filter(|function| legalized.name(function.name).starts_with("cell.release"))
            .count();
        assert_eq!(routines, 2, "{}", legalized.render());
        let evaluation = run(&legalized, main, &[BigUint::from(3u8)], config.word_bits);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(18u8)]);
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// This value is a `Number` on one path and a `Leaf` on the other, so one type
/// has two shapes with tag 0. The cell's variant tells them apart.
///
/// The word in the `Number` is odd, so it would be released as an object if it
/// were taken for a natural.
#[test]
fn frees_cells_whose_tag_is_built_of_two_shapes() {
    let (mut source, main) = test_support::program_with_params("main", &[("number", Class::Word)]);
    source.define(main, |b, args| {
        let types = TwoTypes::of(b, CELLS);
        let either = b.if_(
            args[0],
            &[Class::Cell(CELLS)],
            |b| {
                let number = types.number(b);
                b.yield_(&[number]);
            },
            |b| {
                let leaf = types.leaf(b);
                b.yield_(&[leaf]);
            },
        )[0];
        let tag = b.cell_tag(either);
        b.ret(&[tag]);
    });
    for config in releasing_configs() {
        let legalized = legalize(&source, config).unwrap();
        for number in [0u8, 1] {
            let evaluation = run(&legalized, main, &[BigUint::from(number)], config.word_bits);
            assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(0u8)]);
            no_live_objects(&legalized, &evaluation, config);
        }
    }
}

/// One list holds trees with leaves of two shapes. The trees have the same
/// type, and releasing the list has to read the variant of each leaf.
#[test]
fn frees_cells_a_buffer_holds() {
    let (mut source, main) = test_support::program_with_params("main", &[("depth", Class::Word)]);
    let expr = define_two_type_tree(&mut source, "expr", CELLS, TwoTypes::number);
    let named = define_two_type_tree(&mut source, "named", CELLS, TwoTypes::leaf);
    source.define(main, |b, args| {
        let element = b.shape(&[Class::Cell(CELLS)]);
        let expr = b.call_one(expr, &[args[0]]);
        let named = b.call_one(named, &[args[0]]);
        let empty = b.buffer_empty(BUFFERS, element);
        let zero = b.constant(Class::Word, 0);
        let [list, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), element, &[expr]);
        let one = b.constant(Class::Word, 1);
        let [list, start] = b.buffer_push(BufferSlice::new(list, start, one), element, &[named]);
        let first = b.buffer_field(
            Class::Cell(CELLS),
            element,
            BufferPosition::new(list, start),
            0,
        );
        let tag = b.cell_tag(first);
        b.ret(&[tag]);
    });
    for config in releasing_configs() {
        let legalized = legalize(&source, config).unwrap();
        let evaluation = run(&legalized, main, &[BigUint::from(2u8)], config.word_bits);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(1u8)]);
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// Counts the routines of `legalized` whose names start with `prefix`.
fn routines(legalized: &Program, prefix: &str) -> usize {
    legalized
        .functions()
        .iter()
        .filter(|function| legalized.name(function.name).starts_with(prefix))
        .count()
}

/// Trees of two types are held in two lists. Each list has its own release
/// routine, which calls the one for its type of tree.
#[test]
fn frees_lists_of_two_types_each_by_its_own_routine() {
    let (mut source, main) = test_support::program_with_params("main", &[("depth", Class::Word)]);
    let named_type = source.declare_type("Named", Holds::Cells);
    let named_list = source.declare_type("List(Named)", Holds::Elements(ListForm::Slice));
    let expr = define_two_type_tree(&mut source, "expr", CELLS, TwoTypes::number);
    let named = define_two_type_tree(&mut source, "named", named_type, TwoTypes::leaf);
    source.define(main, |b, args| {
        let zero = b.constant(Class::Word, 0);
        let mut tags = zero;
        for (tree, ty, list) in [(expr, CELLS, BUFFERS), (named, named_type, named_list)] {
            let element = b.shape(&[Class::Cell(ty)]);
            let tree = b.call_one(tree, &[args[0]]);
            let empty = b.buffer_empty(list, element);
            let list = b.buffer_push(BufferSlice::new(empty, zero, zero), element, &[tree]);
            let first = b.buffer_field(Class::Cell(ty), element, BufferPosition::from(list), 0);
            let tag = b.cell_tag(first);
            tags = b.binary(Binary::Add, tags, tag);
        }
        b.ret(&[tags]);
    });
    for config in releasing_configs() {
        let legalized = legalize(&source, config).unwrap();
        assert_eq!(
            routines(&legalized, "seq.release"),
            2,
            "{}",
            legalized.render()
        );
        assert_eq!(
            routines(&legalized, "cell.release"),
            2,
            "{}",
            legalized.render()
        );
        let evaluation = run(&legalized, main, &[BigUint::from(2u8)], config.word_bits);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(2u8)]);
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// Returns a buffer with one element: a byte if `which` is 0, a large natural
/// if it is 1, and otherwise two large naturals.
fn one_of_three_buffers(b: &mut Builder<'_>, which: ValueId) -> ValueId {
    let byte = b.shape(&[Class::fixed(8)]);
    let natural = b.shape(&[Class::Natural]);
    let pair = b.shape(&[Class::Natural, Class::Natural]);
    let zero = b.constant(Class::Word, 0);
    let one = b.constant(Class::Word, 1);
    let large = |b: &mut Builder<'_>| {
        let max = b.constant(Class::Natural, u64::MAX);
        b.binary(Binary::Add, max, max)
    };
    let pushed = |b: &mut Builder<'_>, shape, leaves: &[ValueId]| {
        let empty = b.buffer_empty(BUFFERS, shape);
        let [list, _] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, leaves);
        b.yield_(&[list]);
    };
    let is_bytes = b.compare(Relation::Equal, which, zero);
    b.if_(
        is_bytes,
        &[Class::Buffer(BUFFERS)],
        |b| {
            let seven = b.constant(Class::fixed(8), 7);
            pushed(b, byte, &[seven]);
        },
        |b| {
            let is_naturals = b.compare(Relation::Equal, which, one);
            let other = b.if_(
                is_naturals,
                &[Class::Buffer(BUFFERS)],
                |b| {
                    let leaf = large(b);
                    pushed(b, natural, &[leaf]);
                },
                |b| {
                    let leaves = [large(b), large(b)];
                    pushed(b, pair, &leaves);
                },
            )[0];
            b.yield_(&[other]);
        },
    )[0]
}

/// This buffer holds bytes, naturals or pairs of naturals, depending on the
/// path taken. Its release tests which, and then releases no naturals, one or
/// two for each element.
#[test]
fn frees_a_buffer_that_is_one_of_three_elements() {
    let (mut source, main) = test_support::program_with_params("main", &[("which", Class::Word)]);
    source.define(main, |b, args| {
        let either = one_of_three_buffers(b, args[0]);
        let byte = b.shape(&[Class::fixed(8)]);
        let zero = b.constant(Class::Word, 0);
        let at = b.buffer_at(BufferPosition::new(either, zero), byte);
        let read = b.load(Width::Byte, at, Offset::Words(0));
        b.keep(either);
        b.ret(&[read]);
    });
    for config in releasing_configs() {
        let legalized = legalize(&source, config).unwrap();
        assert_eq!(
            routines(&legalized, "seq.release"),
            1,
            "{}",
            legalized.render()
        );
        for which in [0u8, 1, 2] {
            let evaluation = run(&legalized, main, &[BigUint::from(which)], config.word_bits);
            evaluation.returned().unwrap();
            no_live_objects(&legalized, &evaluation, config);
        }
    }
}

/// A cell whose fields hold no claims needs no release routine. Its block is
/// freed directly when the last claim is released.
#[test]
fn frees_cells_holding_no_claim_without_a_routine() {
    let (mut source, main) = test_support::program_with_params("main", &[("value", Class::Word)]);
    let read = source.declare("read", &[Class::Cell(CELLS)], &[Class::Word]);
    source.define(read, |b, args| {
        let number = b.shape(&[Class::Word]);
        let value = b.cell_field(Class::Word, number, args[0], 0);
        b.ret(&[value]);
    });
    source.define(main, |b, args| {
        let number = b.shape(&[Class::Word]);
        let cell = b.cell(CELLS, 0, number, &[args[0]]);
        let first = b.call_one(read, &[cell]);
        let second = b.call_one(read, &[cell]);
        let total = b.binary(Binary::Add, first, second);
        b.ret(&[total]);
    });
    for config in releasing_configs() {
        let legalized = legalize(&source, config).unwrap();
        let routines = legalized
            .functions()
            .iter()
            .filter(|function| legalized.name(function.name).starts_with("cell.release"))
            .count();
        // If cells are kept in runs, a routine that knows the size of the cell
        // frees it.
        let in_runs = config.word_bits >= 32 && config.reference_counts == ReferenceCounts::Inline;
        assert_eq!(routines, usize::from(in_runs), "{}", legalized.render());
        let evaluation = run(&legalized, main, &[BigUint::from(4u8)], config.word_bits);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(8u8)]);
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// Two types have the same cells with claims, but only the second also has a
/// `Number`. They need separate release routines, because only the second one's
/// has to read the tag.
#[test]
fn frees_families_alike_but_for_a_case_holding_nothing() {
    let (mut source, main) = test_support::program_with_params("main", &[("number", Class::Word)]);
    let leaf = source.declare("leaf", &[], &[Class::Cell(CELLS)]);
    source.define(leaf, |b, _| {
        let cell = TwoTypes::of(b, CELLS).leaf_tagged(b, 1);
        b.ret(&[cell]);
    });
    let either = source.declare("either", &[Class::Word], &[Class::Cell(CELLS)]);
    source.define(either, |b, args| {
        let types = TwoTypes::of(b, CELLS);
        let either = b.if_(
            args[0],
            &[Class::Cell(CELLS)],
            |b| {
                let number = types.number(b);
                b.yield_(&[number]);
            },
            |b| {
                let cell = types.leaf_tagged(b, 1);
                b.yield_(&[cell]);
            },
        )[0];
        b.ret(&[either]);
    });
    source.define(main, |b, args| {
        let alone = b.call_one(leaf, &[]);
        let either = b.call_one(either, &[args[0]]);
        let first = b.cell_tag(alone);
        let second = b.cell_tag(either);
        let total = b.binary(Binary::Add, first, second);
        b.ret(&[total]);
    });
    for config in releasing_configs() {
        let legalized = legalize(&source, config).unwrap();
        for number in [0u8, 1] {
            let evaluation = run(&legalized, main, &[BigUint::from(number)], config.word_bits);
            assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(2 - number)]);
            no_live_objects(&legalized, &evaluation, config);
        }
    }
}

fn sums(count: usize) -> (Program, FunctionId) {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let test = p.declare("sums", &[Class::Word, Class::Word], &[Class::Natural]);
    p.define(test, |b, args| {
        let held = b.convert(Class::Natural, args[0]);
        let value = b.convert(Class::Natural, args[1]);
        let mut sum = b.binary(Binary::Add, held, value);
        for _ in 1..count {
            let next = b.convert(Class::Natural, args[1]);
            sum = b.binary(Binary::Add, sum, next);
        }
        let total = b.binary(Binary::Add, sum, held);
        b.ret(&[total]);
    });
    (p, test)
}

#[test]
fn share_sum_cleanup_only_when_both_claims_end() {
    let (p, test) = sums(4);
    for bits in [16, 32, 64] {
        let half = natural::half(bits);
        let config = Config {
            reference_counts: ReferenceCounts::Inline,
            ..fixed_heap(bits, 4096)
        };
        let scalar = legalize(&p, config).unwrap();
        assert_eq!(routines(&scalar, "nat.take_sum"), 1);
        for (x, y, slow) in [
            (1, 2, 0),
            (half, half, 4),
            (0, half - 1, 4),
            (half - 1, 1, 4),
            (half / 2, 0, 4),
            (half / 2 - 1, 0, 0),
            (0, half / 2 - 1, 3),
        ] {
            let args = [BigUint::from(x), BigUint::from(y)];
            let actual = run(&scalar, test, &args, bits);
            let value = decoded(&scalar, &actual, bits);
            assert_eq!(value, run(&p, test, &args, bits).returned().unwrap()[0]);
            assert_eq!(actual.counts.calls_to(&scalar, "nat.take_sum"), slow);
            assert_eq!(
                live_objects(&scalar, &actual, config),
                usize::from(value >= BigUint::from(half))
            );
        }
    }
}

#[test]
fn few_sums_or_compact_code_need_no_extra_routine() {
    for (count, inline_small) in [(3, true), (5, false)] {
        let (p, _) = sums(count);
        let config = Config {
            inline_small,
            ..fixed_heap(32, 4096)
        };
        let scalar = legalize(&p, config).unwrap();
        assert_eq!(routines(&scalar, "nat.take_sum"), 0);
    }
}

#[test]
fn a_buffer_keeps_only_observed_scalar_fields() {
    for expose in [false, true] {
        let (mut p, main) = test_support::program("main");
        let byte = Class::fixed(8);
        let shape = p.shape(&[byte, byte, byte]);
        p.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            let empty = b.buffer_empty(BUFFERS, shape);
            let fields = [11, 22, 33].map(|n| b.constant(byte, n));
            let pair = b.buffer_append(BufferSlice::new(empty, zero, zero), shape, &fields);
            if expose {
                b.buffer_at(pair.into(), shape);
            }
            let first = b.buffer_field(byte, shape, pair.into(), 0);
            let last = b.buffer_field(byte, shape, pair.into(), 2);
            let x = b.convert(Class::Word, first);
            let y = b.convert(Class::Word, last);
            let sum = b.binary(Binary::Add, x, y);
            b.ret(&[sum]);
        });
        for bits in [16, 32, 64] {
            let packed = data_layout::packed(&p, bits, &reuse::maps(&p));
            let layout = &packed[shape.index()];
            assert_eq!(layout.size, if expose { 3 } else { 2 });
            assert_eq!(layout.leaves[1].width.is_some(), expose);
            let config = fixed_heap(bits, 1024);
            let placed = legalize(&p, config).unwrap();
            let evaluation = run(&placed, main, &[], bits);
            assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(44u8)]);
            no_live_objects(&placed, &evaluation, config);
        }
    }
}

/// The original buffer stays in use, so the first append has to copy it. If an
/// intermediate buffer is read, the run of appends ends there. The appends
/// after it can still form a run.
#[test]
fn consecutive_appends_reserve_only_an_unobserved_run() {
    for interrupted in [false, true] {
        let (mut p, main) = test_support::program("main");
        let shape = p.shape(&[Class::Word]);
        p.define(main, |b, _| {
            let [zero, one, five, six] = [0, 1, 5, 6].map(|n| b.constant(Class::Word, n));
            let empty = b.buffer_empty(BUFFERS, shape);
            let [base, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[five]);
            let [first, from] = b.buffer_append(BufferSlice::new(base, start, one), shape, &[six]);
            let next = if interrupted {
                b.buffer_field(Class::Word, shape, [first, from].into(), 0)
            } else {
                six
            };
            let two = b.binary(Binary::Add, one, one);
            let [second, middle] =
                b.buffer_append(BufferSlice::new(first, from, two), shape, &[next]);
            let three = b.binary(Binary::Add, one, two);
            let [third, front] =
                b.buffer_append(BufferSlice::new(second, middle, three), shape, &[next]);
            let at = b.binary(Binary::Add, front, three);
            let last = b.buffer_field(Class::Word, shape, [third, at].into(), 0);
            let kept = b.buffer_field(Class::Word, shape, [base, start].into(), 0);
            let sum = b.binary(Binary::Add, last, kept);
            b.ret(&[sum]);
        });
        let found = reserved::reserved(&p, |_| true);
        let count = if interrupted { 2 } else { 3 };
        assert_eq!(found.batches.values().copied().collect::<Vec<_>>(), [count]);
        for bits in [16, 32, 64] {
            let config = fixed_heap(bits, 512);
            let legalized = legalize(&p, config).unwrap();
            let evaluation = run(&legalized, main, &[], bits);
            let answer = if interrupted { 10u8 } else { 11 };
            assert_eq!(evaluation.returned(), Some(&[BigUint::from(answer)][..]));
            no_live_objects(&legalized, &evaluation, config);
        }
    }
}

/// Swap two elements by appending to an empty list. Writing the first
/// element before the second read would clobber the original first element.
#[test]
fn rebuilding_a_dying_list_reads_before_overwriting() {
    for shared in [false, true] {
        let (mut p, main) = test_support::program("main");
        let buffer = Class::Buffer(BUFFERS);
        let alias = p.declare("alias", &[buffer], &[buffer]);
        p.define(alias, |b, args| b.ret(&[args[0]]));
        p.define(main, |b, _| {
            let w = Class::Word;
            let shape = b.shape(&[w]);
            let empty = b.buffer_empty(BUFFERS, shape);
            let [zero, one, seven, nine] = [0, 1, 7, 9].map(|n| b.constant(w, n));
            let blank = BufferSlice::new(empty, zero, zero);
            let [a, start] = b.buffer_append(blank, shape, &[seven]);
            let [old, from] = b.buffer_append(BufferSlice::new(a, start, one), shape, &[nine]);
            let kept_list = shared.then(|| b.call_one(alias, &[old]));
            let end = b.binary(Binary::Add, from, one);
            let last = b.buffer_field(w, shape, [old, end].into(), 0);
            let [a, at] = b.buffer_append(blank, shape, &[last]);
            let first = b.buffer_field(w, shape, [old, from].into(), 0);
            let [new, to] = b.buffer_append(BufferSlice::new(a, at, one), shape, &[first]);
            let second = b.binary(Binary::Add, to, one);
            let kept = b.buffer_field(w, shape, [new, second].into(), 0);
            let other = kept_list.map_or([new, to], |list| [list, from]);
            let head = b.buffer_field(w, shape, other.into(), 0);
            let sum = b.binary(Binary::Add, kept, head);
            b.ret(&[sum]);
        });
        let config = fixed_heap(64, 512);
        let program = legalize(&p, config).unwrap();
        validate(&program).unwrap();
        let evaluation = run(&program, main, &[], 64);
        let expected = if shared { 14u8 } else { 16 };
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(expected)]);
        assert_eq!(
            calls_to(&program, &evaluation, "nat.allocate"),
            if shared { 2 } else { 1 }
        );
        no_live_objects(&program, &evaluation, config);
    }
}

/// The work that a test does between two appends to a list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Between {
    /// Reads another list, in one arm of a branch.
    Reads,
    /// Releases another list.
    Releases,
    /// Calls a function.
    Calls,
}

impl Between {
    /// Returns the next number to append. `other` is another list, which starts
    /// with 2.
    fn number(
        self,
        b: &mut Builder<'_>,
        shape: ShapeId,
        other: [ValueId; 2],
        asked: FunctionId,
    ) -> ValueId {
        let word = Class::Word;
        let two = b.constant(word, 2);
        match self {
            Self::Reads => {
                let held = b.buffer_field(word, shape, other.into(), 0);
                let is_two = b.compare(Relation::Equal, held, two);
                let read = |b: &mut Builder<'_>| {
                    let again = b.buffer_field(word, shape, other.into(), 0);
                    b.yield_(&[again]);
                };
                b.if_(is_two, &[word], read, |b| b.yield_(&[held]))[0]
            }
            Self::Releases => {
                b.release(other[0]);
                two
            }
            Self::Calls => b.call_one(asked, &[]),
        }
    }
}

fn appending_around(between: Between) -> (Program, FunctionId) {
    let word = Class::Word;
    let (mut p, main) = test_support::program("main");
    let shape = p.shape(&[word]);
    let asked = p.declare("asked", &[], &[word]);
    p.define(asked, |b, _| {
        let answer = b.constant(word, 9);
        b.ret(&[answer]);
    });
    p.define(main, |b, _| {
        let [zero, one, two] = [0, 1, 2].map(|n| b.constant(word, n));
        let empty = b.buffer_empty(BUFFERS, shape);
        let empty = BufferSlice::new(empty, zero, zero);
        let other = b.buffer_push(empty, shape, &[two]);
        let [first, from] = b.buffer_append(empty, shape, &[one]);
        let number = between.number(b, shape, other, asked);
        let [second, start] = b.buffer_append(BufferSlice::new(first, from, one), shape, &[number]);
        let at = b.binary(Binary::Add, start, one);
        let read = b.buffer_field(word, shape, [second, at].into(), 0);
        b.ret(&[read]);
    });
    (p, main)
}

#[test]
fn a_run_of_appends_goes_on_past_what_leaves_its_list_alone() {
    for (between, batches, answer) in [
        (Between::Reads, vec![2], 2_u8),
        (Between::Releases, vec![2], 2),
        (Between::Calls, vec![], 9),
    ] {
        let (p, main) = appending_around(between);
        let found = reserved::reserved(&p, |_| true);
        let counts: Vec<_> = found.batches.values().copied().collect();
        assert_eq!(counts, batches, "{between:?}");
        if between == Between::Releases {
            // Legalization writes the releases itself, so this program isn't
            // legalized here.
            continue;
        }
        for bits in [16, 32, 64] {
            let config = fixed_heap(bits, 512);
            let legalized = legalize(&p, config).unwrap();
            let evaluation = run(&legalized, main, &[], bits);
            assert_eq!(evaluation.returned(), Some(&[BigUint::from(answer)][..]));
            no_live_objects(&legalized, &evaluation, config);
        }
    }
}

/// Consecutive pushes onto an empty list allocate one buffer with room for all
/// of them. If the list is read between two pushes, the run ends there, and
/// later pushes grow the list as usual.
#[test]
fn consecutive_pushes_onto_an_empty_list_ask_for_one_buffer() {
    for interrupted in [false, true] {
        let (mut p, main) = test_support::program("main");
        let shape = p.shape(&[Class::Word]);
        p.define(main, |b, _| {
            let [zero, one, two] = [0, 1, 2].map(|n| b.constant(Class::Word, n));
            let empty = b.buffer_empty(BUFFERS, shape);
            let [first, from] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[one]);
            let next = if interrupted {
                b.buffer_field(Class::Word, shape, [first, from].into(), 0)
            } else {
                two
            };
            let [second, middle] =
                b.buffer_push(BufferSlice::new(first, from, one), shape, &[next]);
            let [third, front] =
                b.buffer_push(BufferSlice::new(second, middle, two), shape, &[two]);
            let middle = b.binary(Binary::Add, front, one);
            let middle = b.buffer_field(Class::Word, shape, [third, middle].into(), 0);
            b.ret(&[middle]);
        });
        let found = reserved::reserved(&p, |_| true);
        let count = if interrupted { 2 } else { 3 };
        assert_eq!(found.batches.values().copied().collect::<Vec<_>>(), [count]);
        for bits in [16, 32, 64] {
            for inline_small in [true, false] {
                let config = Config {
                    inline_small,
                    ..fixed_heap(bits, 512)
                };
                let legalized = legalize(&p, config).unwrap();
                let evaluation = run(&legalized, main, &[], bits);
                let answer = if interrupted { 1u8 } else { 2 };
                assert_eq!(evaluation.returned(), Some(&[BigUint::from(answer)][..]));
                assert_eq!(calls_to(&legalized, &evaluation, "seq.grow"), 0);
                assert_eq!(calls_to(&legalized, &evaluation, "nat.allocate"), 1);
                no_live_objects(&legalized, &evaluation, config);
            }
        }
    }
}

/// Testing occupied slots should only read counts at fixed offsets from
/// the base. Only the successful arm needs the address of its slot.
fn check_workspace_probes(program: &Program) {
    let workspace = program
        .functions()
        .iter()
        .find(|f| program.name(f.name) == "seq.small")
        .unwrap()
        .body()
        .unwrap();
    let probes: Vec<_> = program
        .every(workspace)
        .filter_map(|op| match op {
            Op::Load { address, .. } => Some(*address),
            _ => None,
        })
        .collect();
    assert_eq!(probes.len(), 5);
    assert!(probes.iter().all(|&address| address == probes[0]));
}

/// A singleton in a workspace slot can grow in both directions.
/// Exhaust the workspace, then drop all lists and reuse a freed slot.
#[test]
fn a_single_push_leaves_room_on_both_sides_in_the_workspace() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let word = Class::Word;
        let shape = b.shape(&[word]);
        let empty = b.buffer_empty(BUFFERS, shape);
        let zero = b.constant(word, 0);
        let lists = [1, 2, 3, 4, 5, 6].map(|i| {
            let value = b.constant(word, i);
            b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[value])
        });
        let mut sum = zero;
        for [buffer, start] in lists {
            let first = b.buffer_field(word, shape, BufferPosition::new(buffer, start), 0);
            sum = b.binary(Binary::Add, sum, first);
        }
        let [again, at] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[sum]);
        let sum = b.buffer_field(word, shape, [again, at].into(), 0);
        let prefix = b.binary(Binary::Add, lists[0][1], lists[5][1]);
        let answer = b.binary(Binary::Add, prefix, sum);
        b.ret(&[answer]);
    });
    source.bind_layout(GROWING_HEAP.layout()).unwrap();
    let program = legalize(&source, GROWING_HEAP).unwrap();
    validate(&program).unwrap();
    check_workspace_probes(&program);
    let evaluation = run(&program, main, &[], 64);
    // The first start is 16, the sixth is 1, and the values sum to 21.
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(38u8)]);
    assert_eq!(calls_to(&program, &evaluation, "seq.small"), 7);
    assert_eq!(calls_to(&program, &evaluation, "nat.allocate"), 1);
}

/// Inline pushes grow shared buffers directly. Compact targets and
/// pushes of wide managed records leave the reuse check in a routine.
#[test]
fn pushing_onto_a_shared_buffer_preserves_the_old_slice() {
    for width in [1, 2, 4] {
        let (mut source, main) = test_support::program("main");
        source.define(main, |b, _| {
            let word = Class::Word;
            let item = b.shape(&[word]);
            let zero = b.constant(word, 0);
            let one = b.constant(word, 1);
            let two = b.constant(word, 2);
            let child = b.buffer_empty(BUFFERS, item);
            let shape = b.shape(&[word, Class::Buffer(BUFFERS), word, word][..width]);
            let empty = b.buffer_empty(BUFFERS, shape);
            let [list, at] = b.buffer_push(
                BufferSlice::new(empty, zero, zero),
                shape,
                &[one, child, one, one][..width],
            );
            let [new, from] = b.buffer_push(
                BufferSlice::new(list, at, one),
                shape,
                &[two, child, one, one][..width],
            );
            let old = b.buffer_field(word, shape, [list, at].into(), 0);
            let first = b.buffer_field(word, shape, [new, from].into(), 0);
            let answer = b.binary(Binary::Add, first, old);
            b.ret(&[answer]);
        });
        for inline_small in [true, false] {
            let config = Config {
                inline_small,
                ..fixed_heap(64, 4096)
            };
            let program = legalize(&source, config).unwrap();
            let evaluation = run(&program, main, &[], 64);
            assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(3u8)]);
            let reserved = width == 4 || (width == 2 && !inline_small);
            assert_eq!(calls_to(&program, &evaluation, "seq.reserve") > 0, reserved);
            no_live_objects(&program, &evaluation, config);
        }
    }
}

/// The two byte fields occupy separate units but still fit in the third
/// word. Both shapes must use the same calling convention for a push.
#[test]
fn pushes_with_the_same_stride_agree_on_the_growth_routine() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let word = Class::Word;
        let byte = Class::fixed(8);
        let buffer = Class::Buffer(BUFFERS);
        let inner = b.shape(&[word]);
        let child = b.buffer_empty(BUFFERS, inner);
        let zero = b.constant(word, 0);
        let one = b.constant(word, 1);
        let small = b.constant(byte, 1);
        let mut sum = zero;
        for bytes in [false, true] {
            let shape = if bytes {
                b.shape(&[buffer, word, byte, byte])
            } else {
                b.shape(&[buffer, word, word])
            };
            let row = if bytes {
                &[child, one, small, small][..]
            } else {
                &[child, one, one][..]
            };
            let empty = b.buffer_empty(BUFFERS, shape);
            let [list, at] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, row);
            let [new, from] = b.buffer_push(BufferSlice::new(list, at, one), shape, row);
            let head = b.buffer_field(word, shape, [new, from].into(), 1);
            sum = b.binary(Binary::Add, sum, head);
        }
        b.ret(&[sum]);
    });
    let config = fixed_heap(64, 4096);
    let program = legalize(&source, config).unwrap();
    validate(&program).unwrap();
    let evaluation = run(&program, main, &[], 64);
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(2u8)]);
    assert_eq!(calls_to(&program, &evaluation, "seq.reserve"), 0);
    no_live_objects(&program, &evaluation, config);
}

fn restarted_list(width: usize, pair: bool) -> (Program, FunctionId) {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let word = Class::Word;
        let mut fields = [word; 8];
        fields[0] = Class::Buffer(BUFFERS);
        if pair {
            fields[1] = Class::Buffer(BUFFERS);
        }
        let outer = b.shape(&fields[..width]);
        let inner = b.shape(&[word]);
        let zero = b.constant(word, 0);
        let one = b.constant(word, 1);
        let empty = b.buffer_empty(BUFFERS, inner);
        let [child, _] = b.buffer_push(BufferSlice::new(empty, zero, zero), inner, &[one]);
        let mut row = [one; 8];
        row[0] = child;
        if pair {
            row[1] = empty;
        }
        let base = b.buffer_empty(BUFFERS, outer);
        let [rows, start] = b.buffer_push(BufferSlice::new(base, zero, zero), outer, &row[..width]);
        let [new, at] = b.buffer_push(BufferSlice::new(rows, start, zero), outer, &row[..width]);
        let [more, from] = b.buffer_push(BufferSlice::new(new, at, one), outer, &row[..width]);
        let kept = b.buffer_field(word, outer, [rows, start].into(), 2);
        let last = b.buffer_field(word, outer, [more, from].into(), 2);
        let sum = b.binary(Binary::Add, kept, last);
        let answer = b.binary(Binary::Add, sum, from);
        b.ret(&[answer]);
    });
    (source, main)
}

/// Restarting a shared empty slice releases its claim, leaving room
/// for one more push. Three-slot buffers and pairs keep their usual room.
#[test]
fn restarting_a_wide_list_keeps_a_spare_slot() {
    for (width, pair) in [(4, false), (8, false), (4, true)] {
        let (source, main) = restarted_list(width, pair);
        for inline_small in [true, false] {
            let config = Config {
                inline_small,
                ..fixed_heap(64, 4096)
            };
            let program = legalize(&source, config).unwrap();
            validate(&program).unwrap();
            let evaluation = run(&program, main, &[], 64);
            let compact = width == 4 && !pair && inline_small;
            let capacity = if compact { 2 } else { 24 / width };
            assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(capacity)]);
            assert_eq!(
                calls_to(&program, &evaluation, "seq.grow"),
                u64::from(!compact)
            );
            no_live_objects(&program, &evaluation, config);
        }
    }
}

/// A dropped head still owns its child until the next push overwrites it.
#[test]
fn pushing_into_a_private_prefix_releases_only_a_stale_slot() {
    for shortened in [false, true] {
        let (mut source, main) = test_support::program("main");
        source.define(main, |b, _| {
            let word = Class::Word;
            let inner = b.shape(&[word]);
            let outer = b.shape(&[Class::Buffer(BUFFERS), word]);
            let [zero, one, two] = [0, 1, 2].map(|n| b.constant(word, n));
            let empty = b.buffer_empty(BUFFERS, inner);
            let [child, _] = b.buffer_push(BufferSlice::new(empty, zero, zero), inner, &[one]);
            let base = b.buffer_empty(BUFFERS, outer);
            let [rows, start] =
                b.buffer_push(BufferSlice::new(base, zero, zero), outer, &[child, one]);
            let slice = if shortened {
                BufferSlice::new(rows, b.binary(Binary::Add, start, one), zero)
            } else {
                BufferSlice::new(rows, start, one)
            };
            let [new, at] = b.buffer_push(slice, outer, &[empty, two]);
            let head = b.buffer_field(word, outer, [new, at].into(), 1);
            b.ret(&[head]);
        });
        for inline_small in [true, false] {
            let config = Config {
                inline_small,
                ..fixed_heap(64, 4096)
            };
            let program = legalize(&source, config).unwrap();
            validate(&program).unwrap();
            let evaluation = run(&program, main, &[], 64);
            assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(2u8)]);
            let reserves = calls_to(&program, &evaluation, "seq.reserve");
            assert_eq!(reserves, u64::from(!inline_small));
            assert_eq!(
                calls_to(&program, &evaluation, "seq.stale"),
                u64::from(shortened)
            );
            no_live_objects(&program, &evaluation, config);
        }
    }
}

/// Declares a function that appends seven to its list and reads it back.
fn appending(p: &mut Program, shape: ShapeId) -> FunctionId {
    let word = Class::Word;
    let grown = p.declare("grown", &[Class::Buffer(BUFFERS), word, word], &[word]);
    p.define(grown, |b, args| {
        let [buffer, start, len] = [args[0], args[1], args[2]];
        let seven = b.constant(word, 7);
        let [longer, from] = b.buffer_append(BufferSlice::new(buffer, start, len), shape, &[seven]);
        let last = b.binary(Binary::Add, from, len);
        let last = b.buffer_field(word, shape, [longer, last].into(), 0);
        b.ret(&[last]);
    });
    grown
}

/// When code space permits, growth from an empty constant skips both
/// the copy and the release. A shared slice needs a release even if empty.
#[test]
fn growing_an_unknown_empty_list_copies_nothing() {
    for (shared, filled) in [(false, false), (true, false), (true, true)] {
        let (mut p, main) = test_support::program("main");
        let word = Class::Word;
        let shape = p.shape(&[word]);
        let grown = appending(&mut p, shape);
        p.define(main, |b, _| {
            let zero = b.constant(word, 0);
            let one = b.constant(word, 1);
            let empty = b.buffer_empty(BUFFERS, shape);
            let [list, from] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[one]);
            let passed = if shared {
                [list, from, if filled { one } else { zero }]
            } else {
                [empty, zero, zero]
            };
            let answer = b.call_one(grown, &passed);
            let kept = b.buffer_field(word, shape, [list, from].into(), 0);
            let sum = b.binary(Binary::Add, answer, kept);
            b.ret(&[sum]);
        });
        for inline_small in [true, false] {
            let config = Config {
                inline_small,
                ..fixed_heap(64, 4096)
            };
            let legalized = legalize(&p, config).unwrap();
            let evaluation = run(&legalized, main, &[], 64);
            assert_eq!(evaluation.returned(), Some(&[BigUint::from(8u8)][..]));
            no_live_objects(&legalized, &evaluation, config);
            assert_eq!(calls_to(&legalized, &evaluation, "seq.after"), 0);
            let copy = u64::from(!inline_small || filled);
            assert_eq!(calls_to(&legalized, &evaluation, "seq.begin"), 1 - copy);
            assert_eq!(calls_to(&legalized, &evaluation, "seq.move"), copy);
            let release = u64::from(!inline_small || shared);
            assert_eq!(
                calls_to(&legalized, &evaluation, "nat.release"),
                2 + release
            );
        }
    }
}

/// Returns a program that replaces the 4 in a one-element list with 9. If
/// `shared`, the old list is read afterwards.
///
/// The digits of the result are: whether the old list starts at the beginning
/// of its buffer, whether the new one does, whether both start at the same
/// offset, the new element and the old one.
fn replacing(shared: bool) -> (Program, FunctionId) {
    let word = Class::Word;
    let (mut p, main) = test_support::program("main");
    let shape = p.shape(&[word]);
    let pair = [Class::Buffer(BUFFERS), word];
    let replace = p.declare("replace", &pair, &pair);
    p.define(replace, |b, args| {
        let [zero, one, nine] = [0, 1, 9].map(|number| b.constant(word, number));
        let list = BufferSlice::new(args[0], args[1], one);
        let written = b.buffer_replace(list, zero, shape, &[nine]);
        b.ret(&written);
    });
    p.define(main, |b, _| {
        let [zero, four, ten] = [0, 4, 10].map(|number| b.constant(word, number));
        let empty = b.buffer_empty(BUFFERS, shape);
        let list = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[four]);
        let written = b.call(replace, &list);
        let new = b.buffer_field(word, shape, [written[0], written[1]].into(), 0);
        let old = if shared {
            b.buffer_field(word, shape, list.into(), 0)
        } else {
            four
        };
        let begun = b.compare(Relation::Equal, list[1], zero);
        let begins = b.compare(Relation::Equal, written[1], zero);
        let stayed = b.compare(Relation::Equal, list[1], written[1]);
        let mut digits = begun;
        for next in [begins, stayed, new, old] {
            let shifted = b.binary(Binary::Mul, digits, ten);
            digits = b.binary(Binary::Add, shifted, next);
        }
        b.ret(&[digits]);
    });
    (p, main)
}

/// The heap fits the shared slice and its header, but not a second slice's
/// worth of spare slots. Replacing an element leaves the length unchanged.
#[test]
fn replacing_in_a_shared_byte_slice_needs_no_spare_room() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let shape = b.shape(&[byte]);
        let table = known_bytes(b, shape, &[7; 321]);
        let [zero, one, len] = [0, 1, 320].map(|n| b.constant(Class::Word, n));
        let nine = b.constant(byte, 9);
        let slice = BufferSlice::new(table, one, len);
        let written = b.buffer_replace(slice, zero, shape, &[nine]);
        let first = b.buffer_field(byte, shape, written.into(), 0);
        let answer = b.convert(Class::Word, first);
        b.ret(&[answer]);
    });
    for bits in [16, 32, 64] {
        let config = fixed_heap(bits, 512);
        let legalized = legalize(&p, config).unwrap();
        let evaluation = run(&legalized, main, &[], bits);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(9u8)]);
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// Builds sixteen rows sharing a child buffer, then replaces the first row
/// of a suffix. Read the old and new values and a child kept by the copy.
fn replace_in_shared_suffix(b: &mut Builder) {
    let word = Class::Word;
    let item = b.shape(&[word]);
    let rows = b.shape(&[Class::Buffer(BUFFERS), word]);
    let [zero, one, len, nine] = [0, 1, 15, 9].map(|n| b.constant(word, n));
    let empty = b.buffer_empty(BUFFERS, item);
    let [value, _] = b.buffer_append(BufferSlice::new(empty, zero, zero), item, &[one]);
    let mut buffer = b.buffer_empty(BUFFERS, rows);
    let mut start = zero;
    for i in 0..16 {
        let at = b.constant(word, i);
        [buffer, start] = b.buffer_append(BufferSlice::new(buffer, start, at), rows, &[value, at]);
    }
    let from = b.binary(Binary::Add, start, one);
    let slice = BufferSlice::new(buffer, from, len);
    let written = b.buffer_replace(slice, zero, rows, &[empty, nine]);
    let new = b.buffer_field(word, rows, written.into(), 1);
    let old = b.buffer_field(word, rows, BufferPosition::new(buffer, from), 1);
    let sum = b.binary(Binary::Add, new, old);
    let at = b.binary(Binary::Add, written[1], one);
    let child = b.buffer_field(
        Class::Buffer(BUFFERS),
        rows,
        BufferPosition::new(written[0], at),
        0,
    );
    let kept = b.buffer_field(word, item, BufferPosition::new(child, zero), 0);
    let result = b.binary(Binary::Add, sum, kept);
    b.ret(&[result]);
}

/// Replacing in a shared suffix copies just the visible elements. The original
/// keeps its claims, and the copy releases its claims when it goes away.
#[test]
fn replacing_in_a_shared_list_of_buffers() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| replace_in_shared_suffix(b));
    for inline_small in [true, false] {
        let config = Config {
            inline_small,
            ..fixed_heap(64, if inline_small { 1024 } else { 2048 })
        };
        let program = legalize(&source, config).unwrap();
        let evaluation = run(&program, main, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(11_u8)]);
        // Compact targets also call the growth routine for the first
        // managed append and the shared replacement.
        assert_eq!(calls_to(&program, &evaluation, "seq.own"), 1);
        assert_eq!(
            calls_to(&program, &evaluation, "seq.grow"),
            if inline_small { 2 } else { 4 }
        );
        no_live_objects(&program, &evaluation, config);
    }
}

/// On a 64-bit target the loop carries an address. The shorter
/// loop on a 32-bit target still multiplies the index by the stride.
#[test]
fn walks_claims_by_address_on_wide_targets() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| replace_in_shared_suffix(b));
    for bits in [32, 64] {
        let program = legalize(&source, fixed_heap(bits, 2048)).unwrap();
        validate(&program).unwrap();
        for prefix in ["seq.claim.", "seq.give."] {
            let (id, walker) = program
                .functions
                .iter_enumerated()
                .find(|(_, f)| program.name(f.name).starts_with(prefix))
                .unwrap();
            let body = program
                .every(walker.body().unwrap())
                .find_map(|op| match *op {
                    Op::Loop { body, .. } => Some(body),
                    _ => None,
                })
                .unwrap();
            let scales = program.every(body).any(|op| {
                matches!(
                    op,
                    Op::Binary {
                        op: Binary::Mul,
                        ..
                    }
                )
            });
            assert_eq!(scales, bits == 32);
            if prefix == "seq.give." {
                // An empty intersection with stale slots can have its ends reversed.
                for to in [1u8, 3] {
                    let args = [0, 3, to].map(BigUint::from);
                    let evaluation = run(&program, id, &args, bits);
                    assert_eq!(evaluation.returned().unwrap(), &[]);
                    assert_eq!(evaluation.counts.stores, 0);
                }
            }
        }
    }
}

/// A wide replacement goes through the shared routine. Two stores still
/// use the start returned by the inline ownership check.
#[test]
fn replacing_a_record_uses_the_number_of_stores() {
    for width in [2, 3] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let shape = b.shape(&vec![Class::Word; width]);
            let table = b.known(
                Known {
                    tag: None,
                    shape,
                    count: 16,
                    leaves: KnownLeaves::numbers(&vec![7; 16 * width]),
                },
                BUFFERS,
            );
            let [zero, len, nine] = [0, 16, 9].map(|n| b.constant(Class::Word, n));
            let slice = BufferSlice::new(table, zero, len);
            let written = b.buffer_replace(slice, zero, shape, &vec![nine; width]);
            let sum = (0..u32::try_from(width).unwrap()).fold(zero, |sum, index| {
                let field = b.buffer_field(Class::Word, shape, written.into(), index);
                b.binary(Binary::Add, sum, field)
            });
            b.ret(&[sum]);
        });
        let config = fixed_heap(64, 2048);
        let legalized = legalize(&p, config).unwrap();
        let evaluation = run(&legalized, main, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(9 * width)]);
        assert_eq!(
            calls_to(&legalized, &evaluation, "seq.own"),
            u64::from(width > 2)
        );
        no_live_objects(&legalized, &evaluation, config);
    }
}

/// A short copy still leaves room for an append.
#[test]
fn appending_after_a_short_replacement_reuses_the_copy() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let shape = b.shape(&[byte]);
        let table = known_bytes(b, shape, b"abcdefgh");
        let zero = b.constant(Class::Word, 0);
        let len = b.constant(Class::Word, 8);
        let nine = b.constant(byte, 9);
        let slice = BufferSlice::new(table, zero, len);
        let [copy, from] = b.buffer_replace(slice, zero, shape, &[nine]);
        let longer = b.buffer_append(BufferSlice::new(copy, from, len), shape, &[nine]);
        let first = b.buffer_field(byte, shape, longer.into(), 0);
        let answer = b.convert(Class::Word, first);
        b.ret(&[answer]);
    });
    let config = fixed_heap(64, 512);
    let legalized = legalize(&p, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(9u8)]);
    assert_eq!(calls_to(&legalized, &evaluation, "nat.allocate"), 1);
    no_live_objects(&legalized, &evaluation, config);
}

/// A list that is copied so that an element can be replaced starts at the
/// beginning of its new buffer. A list that is changed in place keeps its
/// start.
#[test]
fn a_list_copied_to_replace_in_begins_its_buffer() {
    for (shared, digits) in [(true, 1094_u16), (false, 194)] {
        let (p, main) = replacing(shared);
        let config = fixed_heap(64, 1024);
        let legalized = legalize(&p, config).unwrap();
        let evaluation = run(&legalized, main, &[], 64);
        no_live_objects(&legalized, &evaluation, config);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(digits)]);
    }
}

#[derive(Clone, Copy)]
enum Rows {
    Fixed,
    Varying,
    /// Every element after the first is a copy of the first.
    ReadsOutput,
    /// Every element after the first is read from a longer copy of the list.
    ForksOutput,
}

fn build_row(b: &mut Builder, row: &[ValueId], shape: ShapeId, rows: Rows) -> Vec<ValueId> {
    let w = Class::Word;
    let triple = [Class::Buffer(BUFFERS), w, w];
    b.loop_(&row[1..], &triple, |b, col| {
        let zero = b.constant(w, 0);
        let done = b.compare(Relation::Equal, col[0], zero);
        let answer = b.if_(
            done,
            &triple,
            |b| b.yield_(&col[1..]),
            |b| {
                let one = b.constant(w, 1);
                let left = b.binary(Binary::Sub, col[0], one);
                let slice = BufferSlice::new(col[1], col[2], col[3]);
                let value = match rows {
                    Rows::Fixed | Rows::Varying => col[0],
                    Rows::ReadsOutput | Rows::ForksOutput => b.if_(
                        col[3],
                        &[w],
                        |b| {
                            let list = if matches!(rows, Rows::ForksOutput) {
                                b.buffer_append(slice, shape, &[one])
                            } else {
                                [col[1], col[2]]
                            };
                            let first = b.buffer_field(w, shape, list.into(), 0);
                            b.yield_(&[first]);
                        },
                        |b| b.yield_(&[col[0]]),
                    )[0],
                };
                let [buf, start] = b.buffer_append(slice, shape, &[value]);
                let len = b.binary(Binary::Add, col[3], one);
                b.continue_(&[left, buf, start, len]);
            },
        );
        b.break_(&answer);
    })
}

/// Returns the last word of a list, or 0 if the list is empty.
fn last_word(b: &mut Builder, [buffer, start, len]: [ValueId; 3], shape: ShapeId) -> ValueId {
    let w = Class::Word;
    b.if_(
        len,
        &[w],
        |b| {
            let one = b.constant(w, 1);
            let end = b.binary(Binary::Add, start, len);
            let last = b.binary(Binary::Sub, end, one);
            let last = b.buffer_field(w, shape, [buffer, last].into(), 0);
            b.yield_(&[last]);
        },
        |b| {
            let none = b.constant(w, 0);
            b.yield_(&[none]);
        },
    )[0]
}

/// Returns a program that builds rows in nested loops. Its result is the number
/// of elements plus 256 times the last one.
fn nested_builder(rows: Rows) -> (Program, FunctionId) {
    let w = Class::Word;
    let (mut p, main) = test_support::program_with_params("main", &[("rows", w), ("cols", w)]);
    let shape = p.shape(&[w]);
    let triple = &[Class::Buffer(BUFFERS), w, w];
    p.define(main, |b, args| {
        let zero = b.constant(w, 0);
        let empty = b.buffer_empty(BUFFERS, shape);
        let initial = [args[0], args[1], empty, zero, zero];
        let result = b.loop_(&initial, triple, |b, row| {
            let zero = b.constant(w, 0);
            let done = b.compare(Relation::Equal, row[0], zero);
            let answer = b.if_(
                done,
                triple,
                |b| b.yield_(&row[2..]),
                |b| {
                    let one = b.constant(w, 1);
                    let left = b.binary(Binary::Sub, row[0], one);
                    let cols = if matches!(rows, Rows::Varying) {
                        left
                    } else {
                        row[1]
                    };
                    let next = build_row(b, row, shape, rows);
                    b.continue_(&[left, cols, next[0], next[1], next[2]]);
                },
            );
            b.break_(&answer);
        });
        let last = last_word(b, [result[0], result[1], result[2]], shape);
        let scale = b.constant(w, 256);
        let last = b.binary(Binary::Mul, last, scale);
        let answer = b.binary(Binary::Add, result[2], last);
        b.ret(&[answer]);
    });
    (p, main)
}

#[test]
fn nested_reservation_requires_a_stable_inner_count() {
    for rows in [Rows::Fixed, Rows::Varying, Rows::ReadsOutput] {
        let reads = matches!(rows, Rows::ReadsOutput);
        let varying = matches!(rows, Rows::Varying);
        // Either the outer loop reserves room for all rows, or each inner loop
        // reserves its own.
        let at_once = matches!(rows, Rows::Fixed);
        let (p, main) = nested_builder(rows);
        let plans = reserved::reserved(&p, |_| true);
        assert_eq!(plans.loops.len(), 1);
        assert_eq!(
            plans.loops.values().next().unwrap().width.is_some(),
            at_once
        );
        for bits in [16, 32, 64] {
            let config = fixed_heap(bits, 2048);
            let program = legalize(&p, config).unwrap();
            for (rows, cols) in [(0u32, 3u32), (3, 0), (3, 5)] {
                let args = [rows, cols].map(BigUint::from);
                let result = run(&program, main, &args, bits);
                let len = if varying && rows > 0 {
                    cols + rows * (rows - 1) / 2
                } else {
                    rows * cols
                };
                let last = if len == 0 {
                    0
                } else if reads {
                    cols
                } else {
                    1
                };
                let answer = BigUint::from(len + 256 * last);
                assert_eq!(result.returned().unwrap(), &[answer]);
                no_live_objects(&program, &result, config);
            }
            if at_once {
                let huge = BigUint::from(1u8) << (bits / 2);
                let result = run(&program, main, &[huge.clone(), huge], bits);
                assert!(result.returned().is_none());
            }
        }
    }
}

#[test]
fn nested_reservation_rejects_a_branch_extending_the_output() {
    let (p, _) = nested_builder(Rows::ForksOutput);
    let plans = reserved::reserved(&p, |_| true);
    assert!(plans.loops.is_empty());
    assert!(plans.written.is_empty());
}

/// The use that a loop with two counts makes of the second one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Second {
    /// Counts it down beside the first.
    CountsDown,
    /// Passes it on unchanged, so it doesn't limit the number of elements.
    Stays,
}

/// Appends the first count, and continues with one less.
fn append_paired(b: &mut Builder<'_>, state: &[ValueId], shape: ShapeId, second: Second) {
    let one = b.constant(Class::Word, 1);
    let left = b.binary(Binary::Sub, state[0], one);
    let right = match second {
        Second::CountsDown => b.binary(Binary::Sub, state[1], one),
        Second::Stays => state[1],
    };
    let list = BufferSlice::new(state[2], state[3], state[4]);
    let [list, start] = b.buffer_append(list, shape, &[state[0]]);
    let len = b.binary(Binary::Add, state[4], one);
    b.continue_(&[left, right, list, start, len]);
}

/// Returns a program whose loop appends until one of two counts is zero. Its
/// result is the number of elements plus 256 times the last one.
fn paired_builder(second: Second) -> (Program, FunctionId) {
    let w = Class::Word;
    let (mut p, main) = test_support::program_with_params("main", &[("left", w), ("right", w)]);
    let shape = p.shape(&[w]);
    let triple = &[Class::Buffer(BUFFERS), w, w];
    p.define(main, |b, args| {
        let zero = b.constant(w, 0);
        let empty = b.buffer_empty(BUFFERS, shape);
        let initial = [args[0], args[1], empty, zero, zero];
        let result = b.loop_(&initial, triple, |b, state| {
            let zero = b.constant(w, 0);
            let done = b.compare(Relation::Equal, state[0], zero);
            let answer = b.if_(
                done,
                triple,
                |b| b.yield_(&state[2..]),
                |b| {
                    let zero = b.constant(w, 0);
                    let done = b.compare(Relation::Equal, state[1], zero);
                    let answer = b.if_(
                        done,
                        triple,
                        |b| b.yield_(&state[2..]),
                        |b| append_paired(b, state, shape, second),
                    );
                    b.yield_(&answer);
                },
            );
            b.break_(&answer);
        });
        let last = last_word(b, [result[0], result[1], result[2]], shape);
        let scale = b.constant(w, 256);
        let last = b.binary(Binary::Mul, last, scale);
        let answer = b.binary(Binary::Add, result[2], last);
        b.ret(&[answer]);
    });
    (p, main)
}

/// A loop over two lists reserves room for the shorter one. If the loop doesn't
/// lower one of its counts in each round, no room is reserved.
#[test]
fn a_loop_counting_two_lists_down_reserves_the_least() {
    for second in [Second::CountsDown, Second::Stays] {
        let (p, main) = paired_builder(second);
        let reserves = second == Second::CountsDown;
        let plans = reserved::reserved(&p, |_| true);
        assert_eq!(plans.loops.len(), usize::from(reserves), "{second:?}");
        for bits in [16, 32, 64] {
            let config = fixed_heap(bits, 2048);
            let program = legalize(&p, config).unwrap();
            for (left, right) in [(0u32, 3u32), (3, 0), (5, 20), (20, 5), (20, 20)] {
                let args = [left, right].map(BigUint::from);
                let result = run(&program, main, &args, bits);
                let len = match second {
                    Second::CountsDown => left.min(right),
                    Second::Stays if right == 0 => 0,
                    Second::Stays => left,
                };
                let last = if len == 0 { 0 } else { left - len + 1 };
                let answer = BigUint::from(len + 256 * last);
                assert_eq!(result.returned().unwrap(), &[answer]);
                if reserves {
                    assert_eq!(calls_to(&program, &result, "seq.grow"), 0);
                }
                no_live_objects(&program, &result, config);
            }
        }
    }
}

/// The buffer that `bump` writes an element back to, and the reads after that.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WrittenBack {
    /// The buffer is unshared.
    InPlace,
    /// The buffer is shared.
    InACopy,
    /// The buffer is unshared, and two of the naturals are compared after they
    /// are written back.
    ReadAfter,
}

/// Runs `bump`, which reads an element of three large naturals and a word, and
/// writes it back with the word increased.
///
/// In an unshared buffer, the new element takes over the old one's claims to
/// the naturals. Nothing has to be claimed or released, and no routine is
/// called. A shared buffer is copied, and the copy claims the naturals again.
/// If a natural is read after the write, it holds its own claim until then. In
/// every case, no object is left at the end.
///
/// Returns the program's result, and the number of calls to `seq.own` and to
/// `seq.give`.
fn keeps_claims_of_fields_written_back(case: WrittenBack) -> (Vec<BigUint>, u64, u64) {
    let (mut source, main) = test_support::program("main");
    let answered = [Class::Buffer(BUFFERS), Class::Word, Class::Word];
    let bump = source.declare("bump", &answered[..2], &answered);
    source.define(bump, |b, args| {
        let shape = b.shape(&NATURALS_AND_WORD);
        let (zero, one) = (b.constant(Class::Word, 0), b.constant(Class::Word, 1));
        let at = BufferPosition::new(args[0], args[1]);
        let read: Vec<_> = (0..3)
            .map(|leaf| b.buffer_field(Class::Natural, shape, at, leaf))
            .collect();
        let word = b.buffer_field(Class::Word, shape, at, 3);
        let counted = b.binary(Binary::Add, word, one);
        let written = b.buffer_replace(
            BufferSlice::new(args[0], args[1], one),
            zero,
            shape,
            &[read[0], read[1], read[2], counted],
        );
        let ordered = if case == WrittenBack::ReadAfter {
            b.compare(Relation::Less, read[0], read[1])
        } else {
            zero
        };
        b.ret(&[written[0], written[1], ordered]);
    });
    source.define(main, |b, _| bumping(b, bump, case == WrittenBack::InACopy));
    let config = Config {
        reference_counts: ReferenceCounts::Inline,
        ..fixed_heap(64, 1024)
    };
    let legalized = legalize(&source, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    no_live_objects(&legalized, &evaluation, config);
    let returned = evaluation.returned().unwrap().to_vec();
    let own = calls_to(&legalized, &evaluation, "seq.own");
    let gives = calls_to(&legalized, &evaluation, "seq.give");
    (returned, own, gives)
}

const NATURALS_AND_WORD: [Class; 4] = [Class::Natural, Class::Natural, Class::Natural, Class::Word];

/// Calls `bump` on a list whose one element holds three large naturals and 5.
///
/// The result adds up several checks: ten times the new word, the third natural
/// minus twice the largest word, a hundred times the old word if `shared`, and
/// a thousand times the last result of `bump`.
fn bumping(b: &mut Builder, bump: FunctionId, shared: bool) {
    let shape = b.shape(&NATURALS_AND_WORD);
    let max = b.constant(Class::Natural, u64::MAX);
    let large: Vec<_> = (1..=3)
        .map(|n| {
            let n = b.constant(Class::Natural, n);
            let sum = b.binary(Binary::Add, max, max);
            b.binary(Binary::Add, sum, n)
        })
        .collect();
    let empty = b.buffer_empty(BUFFERS, shape);
    let zero = b.constant(Class::Word, 0);
    let five = b.constant(Class::Word, 5);
    let pushed = [large[0], large[1], large[2], five];
    let [buffer, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &pushed);
    let bumped = b.call(bump, &[buffer, start]);
    let after = BufferPosition::new(bumped[0], bumped[1]);
    let new = b.buffer_field(Class::Word, shape, after, 3);
    let third = b.buffer_field(Class::Natural, shape, after, 2);
    let third = b.binary(Binary::Sub, third, max);
    let third = b.binary(Binary::Sub, third, max);
    let third = b.convert(Class::Word, third);
    let ten = b.constant(Class::Word, 10);
    let total = b.binary(Binary::Mul, new, ten);
    let mut total = b.binary(Binary::Add, total, third);
    if shared {
        let old = b.buffer_field(Class::Word, shape, BufferPosition::new(buffer, start), 3);
        let hundred = b.constant(Class::Word, 100);
        let old = b.binary(Binary::Mul, old, hundred);
        total = b.binary(Binary::Add, total, old);
    }
    let thousand = b.constant(Class::Word, 1000);
    let ordered = b.binary(Binary::Mul, bumped[2], thousand);
    let total = b.binary(Binary::Add, total, ordered);
    let total = b.convert(Class::fixed(16), total);
    b.ret(&[total]);
}

#[test]
fn keeps_claims_of_fields_written_back_in_place() {
    let (returned, own, gives) = keeps_claims_of_fields_written_back(WrittenBack::InPlace);
    assert_eq!(returned, [BigUint::from(63u8)]);
    // This one release is of the whole buffer, at the end of the program.
    assert_eq!((own, gives), (0, 1));
}

#[test]
fn keeps_claims_of_fields_written_back_in_a_copy() {
    let (returned, own, _) = keeps_claims_of_fields_written_back(WrittenBack::InACopy);
    assert_eq!(returned, [BigUint::from(563u16)]);
    assert_eq!(own, 1);
}

/// A natural that is read after it is written back holds its own claim until
/// then. The new element still takes over the old one's claims.
#[test]
fn keeps_claims_of_fields_read_after_they_are_written_back() {
    let (returned, own, gives) = keeps_claims_of_fields_written_back(WrittenBack::ReadAfter);
    assert_eq!(returned, [BigUint::from(1063u16)]);
    assert_eq!((own, gives), (0, 1));
}

/// Returns twice the largest word plus `n`, which is too large to be an
/// immediate.
fn large(b: &mut Builder, n: u64) -> ValueId {
    let max = b.constant(Class::Natural, u64::MAX);
    let n = b.constant(Class::Natural, n);
    let sum = b.binary(Binary::Add, max, max);
    b.binary(Binary::Add, sum, n)
}

/// Declares a function that replaces the only element of a list. It writes the
/// first natural back as it was read, and new values for the others.
fn declare_renew(source: &mut Program, classes: &[Class]) -> FunctionId {
    let list = [Class::Buffer(BUFFERS), Class::Word];
    let renew = source.declare("renew", &list, &list);
    source.define(renew, |b, args| {
        let shape = b.shape(classes);
        let (zero, one) = (b.constant(Class::Word, 0), b.constant(Class::Word, 1));
        let at = BufferPosition::new(args[0], args[1]);
        let mut fields = vec![b.buffer_field(Class::Natural, shape, at, 0)];
        fields.extend((10..).take(classes.len() - 1).map(|n| large(b, n)));
        let sequence = BufferSlice::new(args[0], args[1], one);
        let written = b.buffer_replace(sequence, zero, shape, &fields);
        b.ret(&written);
    });
    renew
}

/// Counts the calls to a routine for releasing an element, in an unshared
/// buffer. One natural is written back as it was read, and `others` more are
/// replaced.
///
/// The program also has a call with a shared buffer, which never runs. It keeps
/// the compiler from leaving out the test of the count.
fn gives_up_beside_a_kept_claim(others: u64) -> u64 {
    let (mut source, main) = test_support::program("main");
    let classes: Vec<_> = (0..=others).map(|_| Class::Natural).collect();
    let renew = declare_renew(&mut source, &classes);
    source.define(main, |b, _| {
        let shape = b.shape(&classes);
        let fields: Vec<_> = (0..=others).map(|n| large(b, n)).collect();
        let empty = b.buffer_empty(BUFFERS, shape);
        let zero = b.constant(Class::Word, 0);
        let pushed = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &fields);
        let renewed = b.call(renew, &pushed);
        let at = BufferPosition::new(renewed[0], renewed[1]);
        let first = b.buffer_field(Class::Natural, shape, at, 0);
        let same = b.compare(Relation::Equal, first, fields[0]);
        b.if_(
            same,
            &[],
            |b| b.yield_(&[]),
            |b| {
                b.call(renew, &renewed);
                b.buffer_field(Class::Natural, shape, at, 0);
                b.yield_(&[]);
            },
        );
        b.ret(&[same]);
    });
    let config = Config {
        reference_counts: ReferenceCounts::Inline,
        ..fixed_heap(64, 2048)
    };
    let legalized = legalize(&source, config).unwrap();
    let evaluation = run(&legalized, main, &[], 64);
    no_live_objects(&legalized, &evaluation, config);
    assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(1u8)]);
    calls_to(&legalized, &evaluation, "seq.own")
}

/// If one claim is kept, a replacement releases up to three others in place.
/// With four, it calls a routine.
#[test]
fn gives_up_three_claims_in_line_beside_one_kept() {
    assert_eq!(gives_up_beside_a_kept_claim(3), 0);
    assert_eq!(gives_up_beside_a_kept_claim(4), 1);
}

/// Takes an inner list out of an outer one, appends to it and puts it back.
/// This must not change a shared outer list, and a read in between must see the
/// temporary value in the slot.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one nested list fixture for all combinations of sharing and observation"
)]
fn refills_a_cleared_slot_only_when_unobserved() {
    for shared in [false, true] {
        for observed in [false, true] {
            let (mut source, main) = test_support::program("main");
            source.define(main, |b, _| {
                let word = Class::Word;
                let buffer = Class::Buffer(BUFFERS);
                let inner = b.shape(&[word]);
                let outer = b.shape(&[buffer, word, word, buffer, buffer]);
                let zero = b.constant(word, 0);
                let one = b.constant(word, 1);
                let two = b.constant(word, 2);
                let empty = b.buffer_empty(BUFFERS, inner);
                let [a, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), inner, &[one]);
                let rows = b.buffer_empty(BUFFERS, outer);
                let [rows, front] = b.buffer_push(
                    BufferSlice::new(rows, zero, zero),
                    outer,
                    &[a, start, one, empty, empty],
                );
                let at = BufferPosition::new(rows, front);
                let held = b.buffer_field(buffer, outer, at, 0);
                let first = b.buffer_field(word, outer, at, 1);
                let [hole, offset] = b.buffer_replace(
                    BufferSlice::new(rows, front, one),
                    zero,
                    outer,
                    &[empty, zero, zero, empty, empty],
                );
                let seen = if observed {
                    b.buffer_field(word, outer, BufferPosition::new(hole, offset), 2)
                } else {
                    zero
                };
                let [longer, from] =
                    b.buffer_append(BufferSlice::new(held, first, one), inner, &[two]);
                let [filled, pos] = b.buffer_replace(
                    BufferSlice::new(hole, offset, one),
                    zero,
                    outer,
                    &[longer, from, two, empty, empty],
                );
                let old = if shared {
                    b.buffer_field(word, outer, at, 2)
                } else {
                    one
                };
                let at = BufferPosition::new(filled, pos);
                let updated = b.buffer_field(buffer, outer, at, 0);
                let first = b.buffer_field(word, outer, at, 1);
                let second = b.binary(Binary::Add, first, one);
                let value = b.buffer_field(word, inner, BufferPosition::new(updated, second), 0);
                let sum = b.binary(Binary::Add, value, old);
                let answer = b.binary(Binary::Add, sum, seen);
                b.ret(&[answer]);
            });
            let config = Config {
                reference_counts: ReferenceCounts::Inline,
                ..fixed_heap(64, 4096)
            };
            let program = legalize(&source, config).unwrap();
            let evaluation = run(&program, main, &[], 64);
            assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(3u8)]);
            no_live_objects(&program, &evaluation, config);
            // Growing an empty outer list has no elements to carry over. Only
            // copying a shared list that has some needs `seq.carry`.
            assert_eq!(
                calls_to(&program, &evaluation, "seq.carry"),
                u64::from(shared)
            );
            if !shared {
                assert_eq!(calls_to(&program, &evaluation, "seq.own"), 0);
            }
        }
    }
}

/// Takes one list out of an element, appends to it and puts it back beside
/// another list. The element holds that other list all the time, unless the
/// write replaces it.
///
/// Each list must be released once, whether or not the outer list is shared.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one nested list fixture for all combinations of sharing and replacing"
)]
fn refills_a_cleared_slot_around_what_it_keeps() {
    for (shared, other) in [(false, false), (false, true), (true, false), (true, true)] {
        let (mut source, main) = test_support::program("main");
        source.define(main, |b, _| {
            let word = Class::Word;
            let buffer = Class::Buffer(BUFFERS);
            let inner = b.shape(&[word]);
            let outer = b.shape(&[buffer, word, word, buffer, word]);
            let [zero, one, two, five] = [0, 1, 2, 5].map(|n| b.constant(word, n));
            let empty = b.buffer_empty(BUFFERS, inner);
            let list = |b: &mut Builder, n| {
                b.buffer_push(BufferSlice::new(empty, zero, zero), inner, &[n])
            };
            let [grown, start] = list(b, one);
            let [beside, place] = list(b, five);
            let [instead, _] = list(b, two);
            let rows = b.buffer_empty(BUFFERS, outer);
            let [rows, front] = b.buffer_push(
                BufferSlice::new(rows, zero, zero),
                outer,
                &[grown, start, one, beside, place],
            );
            let at = BufferPosition::new(rows, front);
            let held = b.buffer_field(buffer, outer, at, 0);
            let first = b.buffer_field(word, outer, at, 1);
            let left = b.buffer_field(buffer, outer, at, 3);
            let place = b.buffer_field(word, outer, at, 4);
            let [hole, offset] = b.buffer_replace(
                BufferSlice::new(rows, front, one),
                zero,
                outer,
                &[empty, zero, zero, left, place],
            );
            let [longer, from] = b.buffer_append(BufferSlice::new(held, first, one), inner, &[two]);
            let [filled, pos] = b.buffer_replace(
                BufferSlice::new(hole, offset, one),
                zero,
                outer,
                &[longer, from, two, if other { instead } else { left }, place],
            );
            let old = if shared {
                b.buffer_field(word, outer, at, 2)
            } else {
                one
            };
            let at = BufferPosition::new(filled, pos);
            let updated = b.buffer_field(buffer, outer, at, 0);
            let first = b.buffer_field(word, outer, at, 1);
            let second = b.binary(Binary::Add, first, one);
            let value = b.buffer_field(word, inner, BufferPosition::new(updated, second), 0);
            let beside = b.buffer_field(buffer, outer, at, 3);
            let place = b.buffer_field(word, outer, at, 4);
            let kept = b.buffer_field(word, inner, BufferPosition::new(beside, place), 0);
            let sum = b.binary(Binary::Add, value, old);
            let answer = b.binary(Binary::Add, sum, kept);
            b.ret(&[answer]);
        });
        let config = Config {
            reference_counts: ReferenceCounts::Inline,
            ..fixed_heap(64, 4096)
        };
        let program = legalize(&source, config).unwrap();
        let evaluation = run(&program, main, &[], 64);
        let expected: u8 = if other { 5 } else { 8 };
        assert_eq!(
            evaluation.returned().unwrap(),
            &[BigUint::from(expected)],
            "{shared} {other}"
        );
        no_live_objects(&program, &evaluation, config);
    }
}

/// Keeps only the end of a full queue and appends to it. A short remainder of
/// an unshared queue is moved to the front of its buffer.
///
/// A shared queue, or a remainder that would overlap its new place, still
/// grows.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one queue fixture for overlapping, disjoint and shared suffixes"
)]
fn reuses_a_discarded_prefix_for_a_private_queue() {
    for shared in [false, true] {
        for remaining in [0, 1, 4, 5] {
            let (mut source, main) = test_support::program("main");
            source.define(main, |b, _| {
                let word = Class::Word;
                let item = b.shape(&[word]);
                let queue = b.shape(&[Class::Buffer(BUFFERS), word]);
                let zero = b.constant(word, 0);
                let mut buffer = b.buffer_empty(BUFFERS, queue);
                let mut start = zero;
                for i in 0..8 {
                    let at = b.constant(word, i);
                    let empty = b.buffer_empty(BUFFERS, item);
                    let [value, _] =
                        b.buffer_push(BufferSlice::new(empty, zero, zero), item, &[at]);
                    [buffer, start] =
                        b.buffer_append(BufferSlice::new(buffer, start, at), queue, &[value, at]);
                }
                let from = b.constant(word, 8 - remaining);
                let len = b.constant(word, remaining);
                let empty = b.buffer_empty(BUFFERS, item);
                let eight = b.constant(word, 8);
                let [new, front] =
                    b.buffer_append(BufferSlice::new(buffer, from, len), queue, &[empty, eight]);
                let first = b.buffer_field(word, queue, BufferPosition::new(new, front), 1);
                let last = b.binary(Binary::Add, front, len);
                let end = b.buffer_field(word, queue, BufferPosition::new(new, last), 1);
                let sum = b.binary(Binary::Add, first, end);
                let old = if shared {
                    b.buffer_field(word, queue, BufferPosition::new(buffer, start), 1)
                } else {
                    zero
                };
                let answer = b.binary(Binary::Add, sum, old);
                b.ret(&[answer]);
            });
            for inline_small in [false, true] {
                let config = Config {
                    inline_small,
                    ..fixed_heap(64, 4096)
                };
                let program = legalize(&source, config).unwrap();
                let evaluation = run(&program, main, &[], 64);
                assert_eq!(
                    evaluation.returned().unwrap(),
                    &[BigUint::from(16 - remaining)]
                );
                no_live_objects(&program, &evaluation, config);
                assert_eq!(
                    calls_to(&program, &evaluation, "seq.grow"),
                    u64::from(!inline_small) + u64::from(!inline_small || shared || remaining > 4)
                );
            }
        }
    }
}

#[test]
fn skips_empty_list_copies_when_code_space_permits() {
    let (mut source, main) = test_support::program("main");
    source.define(main, |b, _| {
        let word = Class::Word;
        let shape = b.shape(&[word]);
        let [zero, one, two] = [0, 1, 2].map(|n| b.constant(word, n));
        let empty = b.buffer_empty(BUFFERS, shape);
        let [list, start] = b.buffer_append(BufferSlice::new(empty, zero, zero), shape, &[one]);
        let [new, front] = b.buffer_append(BufferSlice::new(list, start, one), shape, &[two]);
        let kept = b.buffer_field(word, shape, [list, start].into(), 0);
        let copied = b.buffer_field(word, shape, [new, front].into(), 0);
        let both = b.binary(Binary::Add, kept, copied);
        b.ret(&[both]);
    });
    for inline_small in [true, false] {
        let config = Config {
            inline_small,
            ..fixed_heap(64, 4096)
        };
        let program = legalize(&source, config).unwrap();
        let evaluation = run(&program, main, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(2u8)]);
        no_live_objects(&program, &evaluation, config);
        assert_eq!(calls_to(&program, &evaluation, "seq.grow"), 2);
        assert_eq!(
            calls_to(&program, &evaluation, "seq.move"),
            if inline_small { 1 } else { 2 }
        );
    }
}

#[test]
fn extends_managed_lists_inline_only_at_a_private_claim_boundary() {
    for (shortened, shared) in [(false, false), (true, false), (false, true), (true, true)] {
        let (mut source, main) = test_support::program("main");
        source.define(main, |b, _| {
            let word = Class::Word;
            let inner = b.shape(&[word]);
            let outer = b.shape(&[Class::Buffer(BUFFERS), word]);
            let [zero, one, two] = [0, 1, 2].map(|n| b.constant(word, n));
            let empty = b.buffer_empty(BUFFERS, inner);
            let [child, _] = b.buffer_push(BufferSlice::new(empty, zero, zero), inner, &[one]);
            let base = b.buffer_empty(BUFFERS, outer);
            let [rows, start] =
                b.buffer_append(BufferSlice::new(base, zero, zero), outer, &[child, one]);
            let len = if shortened { zero } else { one };
            let [new, at] =
                b.buffer_append(BufferSlice::new(rows, start, len), outer, &[empty, two]);
            let end = b.binary(Binary::Add, at, len);
            let last = b.buffer_field(word, outer, [new, end].into(), 1);
            let before = if shared {
                b.buffer_field(word, outer, [rows, start].into(), 1)
            } else {
                one
            };
            let sum = b.binary(Binary::Add, last, before);
            b.ret(&[sum]);
        });
        let config = fixed_heap(64, 4096);
        let program = legalize(&source, config).unwrap();
        let evaluation = run(&program, main, &[], 64);
        assert_eq!(evaluation.returned().unwrap(), &[BigUint::from(3u8)]);
        no_live_objects(&program, &evaluation, config);
        assert_eq!(
            calls_to(&program, &evaluation, "seq.grow"),
            u64::from(shared)
        );
        assert_eq!(
            calls_to(&program, &evaluation, "seq.after"),
            1 + u64::from(shortened || shared)
        );
    }
}
