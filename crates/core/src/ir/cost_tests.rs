//! What programs cost at run time, counted by the reference interpreter:
//! which parameters are owned, where claims are given up, and what counting
//! claims in place calls out for. That lists cost linear work is checked
//! end to end, by the fuel the cli tests' programs spend; one round trip's
//! counts are recorded exactly: lower them when ownership or representation
//! improves, and explain any rise.
use barb::constructor;
use num_bigint::BigUint;

use super::evaluate::{Counts, RejectHost};
use super::test_support::no_live_objects;
use super::*;
use crate::ir::test_support::{BUFFERS, CELLS};
use crate::platform::Routines;

const HEAP_BYTES: usize = 1 << 20;

/// What one run cost, as the runtime helpers and stores count it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Cost {
    pub(super) allocations: u64,
    retains: u64,
    releases: u64,
    stored_bytes: u64,
}

impl Cost {
    fn of(program: &Program, counts: &Counts) -> Self {
        Self {
            // A run of cells is a block, but not one a cell asks for.
            allocations: counts.calls_to(program, "nat.allocate")
                + counts.calls_to(program, "cell.take")
                - counts.calls_to(program, "cell.run"),
            retains: counts.calls_to(program, "nat.retain"),
            releases: counts.calls_to(program, "cell.release")
                + counts.calls_to(program, "nat.release"),
            stored_bytes: counts.stored_bytes,
        }
    }
}

/// Lower, legalize and run a Barb program's entry, checking that it frees
/// everything it built.
fn cost(source: &barb::Program) -> Cost {
    let machine = lower_built(&source.clone(), &Routines::builtin().with_word(64)).unwrap();
    let config = natural::Config {
        word_bits: 64,
        heap: natural::Heap::Globals { bytes: HEAP_BYTES },
        inline_small: true,
        reference_counts: natural::ReferenceCounts::Calls,
        join_routines: false,
        digit_runs: false,
        size_classes: false,
        word_access: natural::WordAccess::Anywhere,
        tail_calls: natural::TailCalls::Called,
        blocks: block::Native::Nothing,
    };
    let scalar = legalize(&machine, config).unwrap();
    let result = evaluate::evaluate(
        &scalar,
        scalar.entry(),
        &[],
        evaluate::Config {
            fuel: 100_000_000,
            ..evaluate::Config::default()
        },
        &mut RejectHost,
    )
    .unwrap();
    assert_eq!(result.returned().unwrap(), [BigUint::from(0u8)]);
    no_live_objects(&scalar, &result, config);
    Cost::of(&scalar, &result.counts)
}

/// Build a list of `n` counts, reverse it, and take its length.
#[expect(
    clippy::too_many_lines,
    reason = "the fixture declares its list and each of the three walks over it"
)]
fn round_trip(n: u64) -> barb::Program {
    let mut source = barb::Program::default();
    let nat = source.declare_type("Nat");
    source.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let (zero, succ) = (source.ctor_at(nat, 0), source.ctor_at(nat, 1));
    let list = source.declare_type("List");
    source.define_type(
        list,
        &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
    );
    let (nil, cons) = (source.ctor_at(list, 0), source.ctor_at(list, 1));
    let count = source.intern_number(nat, n).unwrap();
    let zero_value = source.intern_number(nat, 0).unwrap();

    let build = source.declare("build", &[nat, list], list);
    source.define(build, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                args[1]
            } else {
                let grown = b.con(cons, &[fields[0], args[1]]);
                b.call(build, &[fields[0], grown])
            }
        })
    });
    let reverse = source.declare("reverse", &[list, list], list);
    source.define(reverse, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                args[1]
            } else {
                let grown = b.con(cons, &[fields[0], args[1]]);
                b.call(reverse, &[fields[1], grown])
            }
        })
    });
    let length = source.declare("length", &[list], nat);
    source.define(length, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                b.con(zero, &[])
            } else {
                let rest = b.call(length, &[fields[1]]);
                b.con(succ, &[rest])
            }
        })
    });
    let run_it = source.declare("run", &[], nat);
    source.define(run_it, |b, _| {
        let count = b.known(count);
        let empty = b.con(nil, &[]);
        let listed = b.call(build, &[count, empty]);
        let empty = b.con(nil, &[]);
        let turned = b.call(reverse, &[listed, empty]);
        b.call(length, &[turned])
    });
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        b.call(run_it, &[]);
        b.known(zero_value)
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();
    source
}

/// The exact counts at one size. Lower these when the compiler improves.
#[test]
fn matches_list_round_trip_cost() {
    assert_eq!(
        cost(&round_trip(100)),
        Cost {
            allocations: 1,
            retains: 0,
            releases: 3,
            stored_bytes: 264,
        }
    );
}

/// A parameter is owned where its function takes a claim to it: the list
/// an accumulator grows is consumed into each new step, while the list a
/// walk only takes apart is borrowed, and so is a count.
#[test]
fn owns_only_consumed_parameters() {
    // Called from one place, `build` would be the loop that place goes
    // round; called from two, it is a function of its own.
    let mut source = round_trip(3);
    let named = |source: &barb::Program, name: &str| {
        source
            .function_ids()
            .find(|&id| source.name(source.function(id).name) == name)
            .expect("a definition by that name")
    };
    let (build, main) = (named(&source, "build"), named(&source, "main"));
    let [nat, list] = source.params(build) else {
        unreachable!("build takes a count and a list");
    };
    let (nat, list) = (*nat, *list);
    let nil = source.ctor_at(list, 0);
    let zero = source.intern_number(nat, 0).unwrap();
    let twice = source.declare("twice", &[], nat);
    source.define(twice, |b, _| {
        b.call(main, &[]);
        let none = b.known(zero);
        let empty = b.con(nil, &[]);
        let listed = b.call(build, &[none, empty]);
        b.call(build, &[none, listed]);
        b.known(zero)
    });
    source.set_entry(twice);
    let machine = lower_built(&source, &Routines::builtin().with_word(64)).unwrap();
    let owned = ownership::owned_parameters(&machine);
    let lowered = |name: &str| {
        machine
            .functions
            .iter_enumerated()
            .find(|(_, function)| machine.name(function.name) == name)
            .map(|(id, _)| id)
    };
    let of = |name: &str| {
        let id = lowered(name).unwrap_or_else(|| panic!("`{name}` is lowered"));
        owned[id.index()].clone()
    };
    // A list is three parameters, its buffer, start and length; only a
    // buffer carries a claim. `build` grows the list it is passed, so it
    // owns it.
    assert_eq!(of("build"), [false, true, false, false]);
    // A reversal onto another list is answered by copying one buffer's
    // elements in front of the other's, and is not lowered.
    assert_eq!(lowered("reverse"), None);
    // A count of a list reads the length it holds, and is not lowered.
    assert_eq!(lowered("length"), None);
}

/// A value read last by an `if` is released inside each arm, where that arm
/// is done with it, rather than after the `if` has run both ways.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture builds the branch, legalizes it, and finds each arm"
)]
fn releases_last_use_in_each_branch() {
    let (mut p, main) = test_support::program_with_params("main", &[("argc", Class::Word)]);
    p.define(main, |b, params| {
        let count = params[0];
        let value = b.convert(Class::Natural, count);
        let one = b.constant(Class::Word, 1);
        let test = b.compare(Relation::Equal, count, one);
        b.if_(
            test,
            &[Class::Word],
            |b| {
                let two = b.natural(&BigUint::from(2u8));
                let below = b.compare(Relation::Less, value, two);
                b.yield_(&[below]);
            },
            |b| {
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
        );
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let config = natural::Config {
        word_bits: 64,
        heap: natural::Heap::Globals { bytes: 256 },
        inline_small: true,
        reference_counts: natural::ReferenceCounts::Calls,
        join_routines: false,
        digit_runs: false,
        size_classes: false,
        word_access: natural::WordAccess::Anywhere,
        tail_calls: natural::TailCalls::Called,
        blocks: block::Native::Nothing,
    };
    let scalar = legalize(&p, config).unwrap();
    let release = scalar
        .functions
        .iter_enumerated()
        // A natural is given up through the routine that looks first.
        .find(|(_, function)| scalar.name(function.name) == "nat.drop")
        .map(|(id, _)| id)
        .unwrap();
    let body = scalar.function(main).body().unwrap();
    // The branch the program wrote is the one answering a word; any other
    // is legalization asking whether a natural is an immediate.
    let (then_region, else_region) = scalar
        .walk(body)
        .find_map(|(op, results)| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } if results.len() == 1 && scalar.class(results[0]) == Class::Word => {
                Some((then_region, else_region))
            }
            _ => None,
        })
        .unwrap();
    let branch = [then_region, else_region];
    let releases = |region| releases_in(&scalar, region, release, branch);
    assert_eq!(releases(body), 0, "{}", scalar.render());
    assert_eq!(releases(then_region), 1, "{}", scalar.render());
    assert_eq!(releases(else_region), 1, "{}", scalar.render());
}

/// Calls of `release` in a region, looking into every branch and loop in it
/// but `skip`.
fn releases_in(
    scalar: &Program,
    region: RegionId,
    release: FunctionId,
    skip: [RegionId; 2],
) -> usize {
    scalar
        .walk(region)
        .map(|(op, _)| match *op {
            Op::Call { function, .. } if function == release => 1,
            Op::If {
                then_region,
                else_region,
                ..
            } if [then_region, else_region] != skip => {
                releases_in(scalar, then_region, release, skip)
                    + releases_in(scalar, else_region, release, skip)
            }
            Op::Loop { body, .. } => releases_in(scalar, body, release, skip),
            _ => 0,
        })
        .sum()
}

/// A machine program pushing `n` elements onto one sequence, each element a
/// count and a cell holding it, then forking the result: two sequences
/// sharing its tail, each one element longer. It answers the sum of both
/// forks' first counts (seven each), the count in the last element's cell
/// (zero) and the count first in the unforked sequence (`n - 1`): `n + 13`.
#[expect(
    clippy::too_many_lines,
    reason = "one program built, forked, and read back from each fork"
)]
fn pushes(n: u64) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let pairs = b.shape(&[Class::Word, Class::Cell(CELLS)]);
        let empty = b.buffer_empty(BUFFERS, pairs);
        let zero = b.constant(Class::Word, 0);
        let limit = b.constant(Class::Word, n);
        let sequence = [Class::Buffer(BUFFERS), Class::Word, Class::Word];
        let built = b.loop_(&[empty, zero, zero], &sequence, |b, state| {
            let (buffer, start, len) = (state[0], state[1], state[2]);
            let done = b.compare(Relation::Equal, len, limit);
            b.if_(
                done,
                &[],
                |b| b.break_(&[buffer, start, len]),
                |b| b.yield_(&[]),
            );
            let word = b.shape(&[Class::Word]);
            let boxed = b.cell(CELLS, 0, word, &[len]);
            let [grown, earlier] =
                b.buffer_push(BufferSlice::new(buffer, start, len), pairs, &[len, boxed]);
            let one = b.constant(Class::Word, 1);
            let longer = b.binary(Binary::Add, len, one);
            b.continue_(&[grown, earlier, longer]);
        });
        let (buffer, start, len) = (built[0], built[1], built[2]);
        let seven = b.constant(Class::Word, 7);
        let (none, word) = (b.shape(&[]), b.shape(&[Class::Word]));
        let mark = b.cell(CELLS, 1, none, &[]);
        let [left, left_start] =
            b.buffer_push(BufferSlice::new(buffer, start, len), pairs, &[seven, mark]);
        let mark = b.cell(CELLS, 1, none, &[]);
        let right = b.buffer_push(BufferSlice::new(buffer, start, len), pairs, &[seven, mark]);
        let a = b.buffer_field(Class::Word, pairs, BufferPosition::new(left, left_start), 0);
        let c = b.buffer_field(Class::Word, pairs, right.into(), 0);
        let past = b.binary(Binary::Add, left_start, len);
        let last = b.buffer_field(
            Class::Cell(CELLS),
            pairs,
            BufferPosition::new(left, past),
            1,
        );
        let last = b.cell_field(Class::Word, word, last, 0);
        let first = b.buffer_field(Class::Word, pairs, BufferPosition::new(buffer, start), 0);
        let sum = b.binary(Binary::Add, a, c);
        let sum = b.binary(Binary::Add, sum, last);
        let sum = b.binary(Binary::Add, sum, first);
        b.ret(&[sum]);
    });
    p
}

/// Legalize and run a machine program's entry at 64 bits.
fn run_machine(machine: &Program) -> (Vec<BigUint>, Cost) {
    run_machine_counting(machine, natural::ReferenceCounts::Calls)
}

/// [`run_machine`], counting claims where they are taken and given up, or
/// by calls.
pub(super) fn run_machine_counting(
    machine: &Program,
    reference_counts: natural::ReferenceCounts,
) -> (Vec<BigUint>, Cost) {
    validate(machine).unwrap();
    let fuel = evaluate::Config {
        fuel: 100_000_000,
        ..evaluate::Config::default()
    };
    let expected = evaluate::evaluate(machine, machine.entry(), &[], fuel, &mut RejectHost)
        .unwrap()
        .returned()
        .unwrap()
        .to_vec();
    let config = natural::Config {
        word_bits: 64,
        heap: natural::Heap::Globals { bytes: HEAP_BYTES },
        inline_small: true,
        reference_counts,
        join_routines: false,
        digit_runs: false,
        size_classes: false,
        word_access: natural::WordAccess::Anywhere,
        tail_calls: natural::TailCalls::Called,
        blocks: block::Native::Nothing,
    };
    let scalar = legalize(machine, config).unwrap();
    let result = evaluate::evaluate(&scalar, scalar.entry(), &[], fuel, &mut RejectHost).unwrap();
    assert_eq!(result.returned().unwrap(), expected);
    no_live_objects(&scalar, &result, config);
    (expected, Cost::of(&scalar, &result.counts))
}

/// Claims counted where they are taken and given up call nothing to take
/// one, and call out to give one up only where it may be the last; what
/// is allocated and answered is the same, and all of it is freed.
#[test]
fn calls_runtime_only_to_free_inline_claims() {
    let program = pushes(100);
    let (result, called) = run_machine(&program);
    let (evaluated_result, counted) =
        run_machine_counting(&program, natural::ReferenceCounts::Inline);
    assert_eq!(evaluated_result, result);
    assert!(called.retains > 0, "{called:?}");
    assert_eq!(counted.retains, 0, "{counted:?} {called:?}");
    assert!(counted.releases < called.releases, "{counted:?} {called:?}");
    assert_eq!(counted.allocations, called.allocations);
}

/// A machine program destructuring two cells of a pair of cells and a
/// count: one held once, whose block is freed with its second field, and
/// one held twice, whose fields are claimed. It answers three, four and
/// three, read out of what each left: 10.
fn destructured() -> Program {
    let (mut p, main) = test_support::program("main");
    let wrap = p.declare("wrap", &[Class::Cell(CELLS)], &[Class::Cell(CELLS)]);
    p.define(wrap, |b, args| {
        let one = b.shape(&[Class::Cell(CELLS)]);
        let wrapped = b.cell(CELLS, 0, one, &[args[0]]);
        b.ret(&[wrapped]);
    });
    p.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let pair = b.shape(&[Class::Cell(CELLS), Class::Cell(CELLS), Class::Word]);
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let built = |b: &mut Builder<'_>, first: ValueId| {
            let y = b.cell(CELLS, 0, word, &[first]);
            let z = b.cell(CELLS, 0, word, &[four]);
            b.cell(CELLS, 0, pair, &[y, z, three])
        };
        let once = built(b, three);
        let first = b.cell_field(Class::Cell(CELLS), pair, once, 0);
        let a = b.cell_field(Class::Word, word, first, 0);
        let twice = built(b, a);
        let wrapped = b.call_one(wrap, &[twice]);
        let second = b.cell_field(Class::Cell(CELLS), pair, twice, 1);
        let c = b.cell_field(Class::Word, word, second, 0);
        let boxed = b.shape(&[Class::Cell(CELLS)]);
        let inner = b.cell_field(Class::Cell(CELLS), boxed, wrapped, 0);
        let d = b.cell_field(Class::Word, pair, inner, 2);
        let sum = b.binary(Binary::Add, a, c);
        let sum = b.binary(Binary::Add, sum, d);
        b.ret(&[sum]);
    });
    p
}

/// A cell given up right after its fields are read out and claimed is
/// freed without counting them where nothing else holds it, and has them
/// claimed where something does: either way the result is the same and
/// everything is freed.
#[test]
fn transfers_field_claims_from_unique_cell() {
    let program = destructured();
    let (result, called) = run_machine(&program);
    let (evaluated_result, counted) =
        run_machine_counting(&program, natural::ReferenceCounts::Inline);
    assert_eq!(result, [BigUint::from(10u8)]);
    assert_eq!(evaluated_result, result);
    // Two cells are built in the blocks of ones taken apart.
    assert_eq!(counted.allocations + 2, called.allocations);
}
