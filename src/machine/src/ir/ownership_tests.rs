//! Tests ownership on programs that the interpreter runs here and native
//! targets run in the integration tests.
use num_bigint::BigUint;

use super::evaluate::{Evaluation, Host, HostResult, Memory};
use super::ownership::owned_parameters;
use super::test_support::{CELLS, no_live_objects, program, settled, word};
use super::*;
use crate::{ir, targets};

#[path = "../../tests/support/runtime_lifetimes.rs"]
#[expect(
    dead_code,
    reason = "the native runner is used by target integration tests"
)]
mod fixture;

struct Observer {
    arguments: u64,
    bytes: Vec<u8>,
    calls: Vec<String>,
}

impl Host for Observer {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        memory: &mut Memory<'_>,
    ) -> Result<HostResult, evaluate::Error> {
        self.calls.push(name.to_owned());
        match name {
            "write!" => {
                let address = u64::try_from(word(&args[1].to_bytes_le())).unwrap();
                let len = word(&args[2].to_bytes_le());
                self.bytes.extend_from_slice(memory.read(address, len)?);
                Ok(HostResult::Return(vec![args[2].clone()]))
            }
            "exit!" => Ok(HostResult::Halt(args.to_vec())),
            "argument_count!" => Ok(HostResult::Return(vec![self.arguments.into()])),
            _ => Err(evaluate::Error::Host(name.to_owned())),
        }
    }
}

fn run(p: &Program, bits: u16, arguments: u64) -> (Evaluation, Observer) {
    validate(p).expect("valid fixture");
    let mut host = Observer {
        arguments,
        bytes: Vec::new(),
        calls: Vec::new(),
    };
    let result = evaluate::evaluate(
        p,
        p.entry(),
        &[],
        evaluate::Config {
            word_bits: bits,
            fuel: 100_000_000,
            ..evaluate::Config::default()
        },
        &mut host,
    )
    .expect("ownership fixture execution");
    assert!(
        result.returned().is_some(),
        "unexpected runtime exhaustion: {result:?}"
    );
    (result, host)
}

fn widened_loop(initial_bits: u16) -> Program {
    let (mut p, main) = Program::new("main");
    let mut parameter = None;
    p.define(main, |b, _| {
        let one = b.constant(Class::Word, 1);
        b.convert(Class::Natural, one); // Force representation rebuilding.
        let initial = b.constant(Class::fixed(initial_bits), 0);
        let limit = b.constant(Class::Word, 260);
        let result = b.loop_(&[initial], &[Class::Word], |b, state| {
            parameter = Some(state[0]);
            let next = b.binary_at(Class::Word, Binary::Add, state[0], one);
            let done = b.compare(Relation::Equal, next, limit);
            b.if_(done, &[], |b| b.break_(&[next]), |b| b.continue_(&[next]));
        });
        b.ret(&result);
    });
    // The builder gives a parameter the class of its initial value. A valid
    // pass can widen the parameter and leave the initial value as it is.
    p.classes[parameter.unwrap()] = Class::Word;
    p
}

fn loop_body(p: &Program) -> RegionId {
    p.ops(p.function(p.entry()).body().unwrap())
        .iter()
        .find_map(|op| {
            if let Op::Loop { body, .. } = *op {
                Some(body)
            } else {
                None
            }
        })
        .expect("entry's loop")
}

#[test]
fn preserves_loop_parameter_classes_during_rebuild() {
    for initial_bits in [1, 8] {
        let original = widened_loop(initial_bits);
        validate(&original).expect("narrow initial values may feed a wider loop parameter");
        for bits in [16, 32, 64] {
            let config = natural::Config {
                word_bits: bits,
                heap: natural::Heap::Globals { bytes: 64 },
                inline_small: true,
                reference_counts: natural::ReferenceCounts::Calls,
                join_routines: false,
                digit_runs: false,
                size_classes: false,
                word_access: natural::WordAccess::Anywhere,
                blocks: block::Native::Nothing,
            };
            let scalar = legalize(&original, config).unwrap();
            let params = scalar.values(scalar.region(loop_body(&scalar)).params);
            assert_eq!(params.len(), 1);
            assert_eq!(
                scalar.class(params[0]),
                Class::Word,
                "preserve declared loop width"
            );
            let (before, _) = run(&original, bits, 1);
            let (after, _) = run(&scalar, bits, 1);
            assert_eq!(before.returned().unwrap(), [BigUint::from(260u16)]);
            assert_eq!(
                after.outcome, before.outcome,
                "{initial_bits}-bit initial, {bits}-bit word"
            );
            no_live_objects(&scalar, &after, config);
        }
    }
}

#[test]
fn balances_claims_across_packed_boundaries() {
    // Every function, `if` and loop in the fixture that passes two or more
    // values now passes a cell, and some of these cells hold naturals.
    let budget = Budget::new(1, 1, 1);
    // The cells are extra objects, so this needs more memory at once than the
    // original fixture. The limit is still constant, so a claim leaked in each
    // iteration would exceed it.
    let heap = 2 * fixture::HEAP_BYTES;
    assert!(fixture::ITERATIONS * 8 > u64::try_from(heap).unwrap());
    for bits in [16, 32, 64] {
        for exit in [fixture::NestedExit::Break, fixture::NestedExit::EarlyReturn] {
            let fitted = fit(&fixture::program(exit), budget);
            validate(&fitted).expect("a fitted program is valid");
            assert!(fitted.ops.iter().any(|op| matches!(op, Op::Cell { .. })));
            let config = natural::Config {
                word_bits: bits,
                heap: natural::Heap::Globals { bytes: 8192 },
                inline_small: true,
                reference_counts: natural::ReferenceCounts::Calls,
                join_routines: false,
                digit_runs: false,
                size_classes: false,
                word_access: natural::WordAccess::Anywhere,
                blocks: block::Native::Nothing,
            };
            let scalar = legalize(&fitted, config).unwrap();
            for argc in [1, 3] {
                let (before, before_host) = run(&fitted, bits, argc);
                let (after, after_host) = run(&scalar, bits, argc);
                assert_eq!(before.returned().unwrap(), [BigUint::from(0u8)]);
                assert_eq!(after.outcome, before.outcome);
                assert_eq!(before_host.bytes, fixture::expected(argc));
                assert_eq!(after_host.bytes, before_host.bytes);
                no_live_objects(&scalar, &after, config);
            }
        }
    }
}

/// Returns the tag of a new cell that stores `cell`, and so consumes `cell`.
fn store(b: &mut Builder, cell: ValueId) {
    let holding = b.shape(&[Class::Cell(CELLS)]);
    let stored = b.cell(CELLS, 1, holding, &[cell]);
    let tag = b.cell_tag(stored);
    b.ret(&[tag]);
}

/// Returns the tag of `cell`, and so borrows it.
fn read(b: &mut Builder, cell: ValueId) {
    let tag = b.cell_tag(cell);
    b.ret(&[tag]);
}

/// Each function is declared before the one it calls. A pass that went through
/// them in this order would find only one owned parameter in each round.
#[test]
fn ownership_reaches_the_first_caller_of_a_deep_chain() {
    let cell = Class::Cell(CELLS);
    for owns in [false, true] {
        let (mut p, main) = program("main");
        let chain: Vec<_> = (0..64)
            .map(|at| p.declare(&format!("link{at}"), &[cell], &[Class::Word]))
            .collect();
        p.define(main, |b, _| {
            let nothing = b.shape(&[]);
            let cell = b.cell(CELLS, 0, nothing, &[]);
            let result = b.call(chain[0], &[cell]);
            b.ret(&result);
        });
        for callers in chain.windows(2) {
            p.define(callers[0], |b, args| {
                let result = b.call(callers[1], args);
                b.ret(&result);
            });
        }
        p.define(chain[63], |b, args| {
            if owns {
                store(b, args[0]);
            } else {
                read(b, args[0]);
            }
        });
        let owned = owned_parameters(&p);
        assert!(chain.iter().all(|link| owned[link.index()] == [owns]));
        assert_eq!(settled(&p, |_| {}), [u8::from(owns).into()]);
    }
}

/// Defines a `function` that passes its cells to `next` with a count that is
/// one lower, and adds one to the result. When the count is zero, it returns
/// `end` of the cells.
fn count_down(
    p: &mut Program,
    function: FunctionId,
    next: FunctionId,
    end: impl FnOnce(&mut Builder, &[ValueId]) -> ValueId,
) {
    p.define(function, |b, args| {
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, args[2], zero);
        b.exit_if(done, |b| {
            let result = end(b, &args[..2]);
            b.ret(&[result]);
        });
        let one = b.constant(Class::Word, 1);
        let less = b.binary(Binary::Sub, args[2], one);
        let result = b.call_one(next, &[args[0], args[1], less]);
        let result = b.binary(Binary::Add, result, one);
        b.ret(&[result]);
    });
}

/// `first`, `second` and `third` call each other in turn, without tail calls.
/// Only `third` passes its first cell on to be stored, so all three own that
/// cell.
///
/// They only read the second cell, so none of them owns it.
#[test]
fn ownership_goes_round_functions_calling_each_other() {
    let cell = Class::Cell(CELLS);
    let (mut p, main) = program("main");
    let [first, second, third] = ["first", "second", "third"]
        .map(|name| p.declare(name, &[cell, cell, Class::Word], &[Class::Word]));
    let storing = p.declare("storing", &[cell], &[Class::Word]);
    p.define(storing, |b, args| store(b, args[0]));
    count_down(&mut p, first, second, |b, cells| b.cell_tag(cells[1]));
    count_down(&mut p, second, third, |b, cells| b.cell_tag(cells[1]));
    count_down(&mut p, third, first, |b, cells| {
        b.call_one(storing, &cells[..1])
    });
    p.define(main, |b, _| {
        let nothing = b.shape(&[]);
        let cells = [0, 1].map(|tag| b.cell(CELLS, tag, nothing, &[]));
        let steps = b.constant(Class::Word, 5);
        let result = b.call(first, &[cells[0], cells[1], steps]);
        b.ret(&result);
    });
    let owned = owned_parameters(&p);
    for function in [first, second, third] {
        assert_eq!(owned[function.index()], [true, false, false]);
    }
    assert_eq!(settled(&p, |_| {}), [6u8.into()]);
}
