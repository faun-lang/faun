//! The same ownership graph is interpreted here and executed by native targets.
use num_bigint::BigUint;

use super::evaluate::{Evaluation, Host, HostResult, Memory};
use super::test_support::{no_live_objects, word};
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
            "argument_count" => Ok(HostResult::Return(vec![self.arguments.into()])),
            _ => Err(evaluate::Error::Host(name.to_owned())),
        }
    }
}

/// Run `p` with this many arguments.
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
    // Builder derives parameter widths from initial values. A valid arena
    // transform can instead widen the carried slot while retaining that input.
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
                tail_calls: natural::TailCalls::Called,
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
    // Every function, `if` and loop in the fixture carrying two values or
    // more now carries a cell, and naturals ride in some of them.
    let budget = Budget::new(1, 1, 1);
    // A pack is an object of its own, live beside what it carries, so this
    // takes more room at once than the fixture does unpacked. It is still a
    // constant: a claim leaked per iteration would not fit.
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
                tail_calls: natural::TailCalls::Called,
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
