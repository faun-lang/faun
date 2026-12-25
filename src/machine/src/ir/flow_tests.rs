use super::evaluate::{Config, Error, Host, HostResult, Memory, RejectHost};
use super::test_support::{BUFFERS, program};
use super::*;
use barb::constructor;
use barb::parameter;
use num_bigint::BigUint;

fn rejects(p: &Program, message: &str) {
    let error = validate(p).unwrap_err();
    assert!(error.contains(message), "{error}");
}

#[test]
fn distinguishes_missing_and_incomplete_bodies() {
    let (mut p, main) = Program::new("main");
    assert!(p.function(p.entry()).body().is_none());
    assert_eq!(
        evaluate::evaluate(&p, main, &[], Config::default(), &mut RejectHost),
        Err(Error::InvalidProgram("function has not been defined"))
    );
    rejects(&p, "has not been defined");
    p.define(main, |_, _| {});
    assert!(p.function(p.entry()).body().is_some());
    rejects(&p, "can fall through but has no terminator");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    p.declare("unused", &[], &[]);
    rejects(&p, "`unused` has not been defined");
}

#[test]
fn continues_after_unit_call() {
    let (mut p, main) = Program::new("main");
    let call = p.external("unit", &[], Returns::Values(&[]));
    p.define(main, |b, _| {
        b.call(call, &[]);
    });
    rejects(&p, "can fall through");
}

#[test]
fn rejects_code_after_never_call() {
    for following in 0..3 {
        let (mut p, main) = Program::new("main");
        let stop = p.external("stop", &[], Returns::Never);
        p.define(main, |b, _| {
            let word = b.constant(Class::Word, 0);
            b.call(stop, &[]);
            match following {
                0 => {}
                1 => b.ret(&[word]),
                _ => {
                    b.constant(Class::Word, 1);
                }
            }
        });
        if following == 0 {
            validate(&p).unwrap();
            assert!(
                p.region(p.function(p.entry()).body().unwrap())
                    .terminator
                    .is_none()
            );
        } else {
            rejects(&p, "does not come back");
        }
    }
}

#[test]
fn rejects_code_after_terminal_branches() {
    for following in 0..3 {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let word = b.constant(Class::Word, 7);
            b.if_(word, &[], |b| b.ret(&[word]), |b| b.ret(&[word]));
            match following {
                0 => {}
                1 => b.ret(&[word]),
                _ => {
                    b.constant(Class::Word, 1);
                }
            }
        });
        if following == 0 {
            validate(&p).unwrap();
        } else {
            rejects(&p, "does not come back");
        }
    }
}

#[test]
fn requires_continuation_after_yield_or_break() {
    for case in 0..4 {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let word = b.constant(Class::Word, 7);
            match case {
                0 => {
                    b.if_(word, &[], |b| b.ret(&[word]), |b| b.yield_(&[]));
                }
                1 => {
                    b.if_(word, &[], |b| b.yield_(&[]), |b| b.yield_(&[]));
                }
                2 => {
                    b.loop_(&[], &[], |b, _| b.break_(&[]));
                }
                _ => {
                    b.if_(word, &[], |_| {}, |b| b.ret(&[word]));
                }
            }
        });
        rejects(&p, "can fall through");
    }
}

#[test]
fn keeps_enclosing_region_open_after_yield_or_break() {
    for inside_loop in [false, true] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let word = b.constant(Class::Word, 1);
            if inside_loop {
                b.loop_(&[], &[], |b, _| {
                    b.if_(word, &[], |b| b.yield_(&[]), |b| b.yield_(&[]));
                });
            } else {
                b.if_(
                    word,
                    &[],
                    |b| {
                        b.loop_(&[], &[], |b, _| b.break_(&[]));
                    },
                    |b| b.ret(&[word]),
                );
            }
        });
        rejects(&p, "can fall through");
    }
}

#[test]
fn keeps_outer_loop_divergent_after_inner_break() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        b.loop_(&[], &[], |b, _| {
            b.loop_(&[], &[], |b, _| b.break_(&[]));
            b.continue_(&[]);
        });
    });
    validate(&p).unwrap();
    assert_eq!(
        evaluate::evaluate(
            &p,
            main,
            &[],
            Config {
                fuel: 50,
                ..Config::default()
            },
            &mut RejectHost
        ),
        Err(Error::FuelExhausted)
    );
    p.regions[RegionId(0)].terminator = Some(Terminator {
        exit: Exit::Return,
        values: Range::EMPTY,
        at: At::default(),
    });
    rejects(&p, "does not come back");
}

struct Stop;
impl Host for Stop {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        _: &mut Memory<'_>,
    ) -> Result<HostResult, Error> {
        assert_eq!(name, "stop");
        Ok(HostResult::Halt(args.to_vec()))
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "build, legalize and run both paths at every word width"
)]
fn preserves_branch_break_before_terminal_tail() {
    for condition in [0, 1] {
        let (mut p, main) = Program::new("main");
        let stop = p.external("stop", &[Class::Word], Returns::Never);
        p.define(main, |b, _| {
            let condition = b.constant(Class::Word, condition);
            let value = b.natural(&(BigUint::from(1u8) << 128usize));
            let result = b.loop_(&[], &[Class::Natural], |b, _| {
                b.if_(condition, &[], |b| b.break_(&[value]), |b| b.yield_(&[]));
                b.call(stop, &[condition]);
            });
            let equal = b.compare(Relation::Equal, result[0], value);
            b.ret(&[equal]);
        });
        validate(&p).unwrap();
        for word_bits in [16, 32, 64] {
            let rebuilt = legalize(
                &p,
                natural::Config {
                    word_bits,
                    heap: natural::Heap::Globals { bytes: 512 },
                    inline_small: true,
                    reference_counts: natural::ReferenceCounts::Calls,
                    join_routines: false,
                    digit_runs: false,
                    size_classes: false,
                    word_access: natural::WordAccess::Anywhere,
                    blocks: block::Native::Nothing,
                },
            )
            .unwrap();
            validate(&rebuilt).unwrap();
            for program in [&p, &rebuilt] {
                let result = evaluate::evaluate(
                    program,
                    main,
                    &[],
                    Config {
                        word_bits,
                        ..Config::default()
                    },
                    &mut Stop,
                )
                .unwrap();
                if condition == 0 {
                    assert_eq!(result.halted().unwrap(), &[BigUint::from(0u8)]);
                } else {
                    assert_eq!(result.returned().unwrap(), &[BigUint::from(1u8)]);
                }
            }
        }
    }
}

#[test]
fn propagates_never_and_rejects_unit_return() {
    let (mut p, main) = Program::new("main");
    let forever = p.declare_never("forever", &[]);
    p.define(main, |b, _| {
        b.call(forever, &[]);
    });
    p.define(forever, |b, _| {
        b.loop_(&[], &[], |b, _| b.continue_(&[]));
    });
    validate(&p).unwrap();
    p.define(forever, |b, _| b.ret(&[]));
    rejects(&p, "Return has no enclosing receiver");
}

#[test]
fn preserves_never_signature_without_inlining() {
    let routines = crate::platform::Routines::builtin().with_word(64);
    let mut source = barb::Program::default();
    let nat = source.declare_type("Nat");
    source.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let zero = source.ctor_at(nat, 0);
    let world = tests::host(&mut source, nat);
    let finish = source.declare_named("finish!", &[parameter("host", world.host)], world.never);
    source.define(finish, |b, args| {
        let status = b.con(zero, &[]);
        b.call(world.exit, &[args[0], status])
    });
    let main = source.declare_named("main!", &[parameter("host", world.host)], world.never);
    source.define(main, |b, args| b.call(finish, &[args[0]]));
    source.set_entry(main);
    let p = lower_built(&source, &routines).unwrap();
    validate(&p).unwrap();
    assert_eq!(
        p.functions().iter().filter(|f| f.body().is_some()).count(),
        2
    );
    assert_eq!(
        p.functions()
            .iter()
            .filter(|f| f.body().is_some() && f.returns == Returns::Never)
            .count(),
        1
    );
}

#[test]
#[should_panic(expected = "a terminated region cannot be extended")]
fn rejects_second_explicit_transfer() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let word = b.constant(Class::Word, 0);
        b.ret(&[word]);
        b.ret(&[word]);
    });
}

#[test]
#[should_panic(expected = "a terminated region cannot be extended")]
fn rejects_instruction_after_explicit_transfer() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let word = b.constant(Class::Word, 0);
        b.ret(&[word]);
        b.constant(Class::Word, 1);
    });
}

#[test]
#[expect(clippy::too_many_lines, reason = "table of immediate operand shapes")]
fn lists_operands_in_order_with_repeats() {
    let (mut p, main) = Program::new("main");
    let a = p.mint_one(Class::Word).value;
    let b = p.mint_one(Class::Word).value;
    let args = p.store_operands(&[b, a, b]);
    let cases: &[(Op, &[ValueId])] = &[
        (Op::Constant { value: 7 }, &[]),
        (Op::Convert { value: a }, &[a]),
        (Op::Keep { value: b }, &[b]),
        (
            Op::Binary {
                op: Binary::Add,
                left: b,
                right: a,
            },
            &[b, a],
        ),
        (
            Op::Binary {
                op: Binary::Add,
                left: a,
                right: a,
            },
            &[a, a],
        ),
        (
            Op::Store {
                width: Width::Word,
                address: a,
                offset: Offset::Bytes(0),
                value: b,
            },
            &[a, b],
        ),
        (
            Op::Call {
                function: main,
                args,
                at: At::default(),
            },
            &[b, a, b],
        ),
        (
            Op::Call {
                function: main,
                args: Range::EMPTY,
                at: At::default(),
            },
            &[],
        ),
    ];
    for (op, expected) in cases {
        assert_eq!(p.operands(op).collect::<Vec<_>>(), *expected, "{op:?}");
    }
}

/// A branch and a loop that read a zero and a one, inside and out.
fn nested_reads() -> (Program, RegionId) {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        b.if_(
            one,
            &[Class::Word],
            |b| {
                b.keep(zero);
                b.yield_(&[zero]);
            },
            |b| b.yield_(&[zero]),
        );
        b.loop_(&[zero, one, zero], &[Class::Word], |b, _| {
            b.keep(one);
            b.break_(&[zero]);
        });
        b.ret(&[zero]);
    });
    validate(&p).unwrap();
    let body = p.function(main).body().unwrap();
    (p, body)
}

#[test]
fn excludes_nested_region_operands() {
    let (p, body) = nested_reads();
    let zero = p.outgoing(body)[0];
    let one = p.walk(body).nth(1).unwrap().1[0];
    let branch = &p.ops(body)[2];
    assert_eq!(p.operands(branch).collect::<Vec<_>>(), [one]);
    let mut uses = Vec::new();
    ownership::deep_uses(&p, branch, &mut uses);
    assert_eq!(uses, [one, zero, zero, zero]);
    let loop_ = &p.ops(body)[3];
    assert_eq!(p.operands(loop_).collect::<Vec<_>>(), [zero, one, zero]);
    uses.clear();
    ownership::deep_uses(&p, loop_, &mut uses);
    assert_eq!(uses, [zero, one, zero, one, zero]);
}

/// A region reads what the regions in it read, and its exit reads last.
#[test]
fn finds_the_last_reading_in_each_region() {
    let (p, body) = nested_reads();
    let zero = p.outgoing(body)[0];
    let one = p.walk(body).nth(1).unwrap().1[0];
    let readings = liveness::Readings::of(&p, &ownership::Addresses::of(&p));
    let live = readings.liveness(&p, body);
    assert!(!live.last_times(one, 3, 1), "the loop reads one twice");
    assert_eq!(live.last(zero), Some(4), "the exit is after them all");
    assert_eq!(live.last_single_use(zero), None);

    let Op::If {
        then_region,
        else_region,
        ..
    } = p.ops(body)[2]
    else {
        panic!("the third instruction is a branch");
    };
    let then = readings.liveness(&p, then_region);
    assert_eq!(then.last(zero), Some(1), "its own exit, not the body's");
    assert_eq!(then.last(one), None, "only the region around reads it");
    let otherwise = readings.liveness(&p, else_region);
    assert_eq!(otherwise.last(zero), Some(0), "a region of an exit alone");
}

/// Reading an address taken in a buffer reads the buffer, but a region that
/// leaves with the address gives the buffer up.
#[test]
fn reads_a_buffer_through_its_address() {
    let (mut p, main) = program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let count = b.constant(Class::Word, 4);
        let buffer = b.buffer_room(BUFFERS, count, shape);
        let start = b.constant(Class::Word, 0);
        let address = b.buffer_at(BufferPosition { buffer, start }, shape);
        b.keep(address);
        b.ret(&[address]);
    });
    let body = p.function(main).body().unwrap();
    let results: Vec<_> = p.walk(body).map(|(_, results)| results).collect();
    let (buffer, address) = (results[1][0], results[3][0]);
    let readings = liveness::Readings::of(&p, &ownership::Addresses::of(&p));
    let live = readings.liveness(&p, body);
    assert_eq!(live.last(address), Some(5));
    assert_eq!(live.last(buffer), Some(4));
}

#[test]
fn nested_walk_resumes_after_empty_regions_and_keeps_results_paired() {
    let (mut p, main) = Program::new("main");
    let mut first_id = None;
    let mut then_id = None;
    let mut else_id = None;
    let mut last_id = None;
    p.define(main, |b, _| {
        let first = b.constant(Class::Word, 1);
        first_id = Some(first);
        b.if_(
            first,
            &[],
            |b| {
                then_id = Some(b.constant(Class::Word, 2));
                b.yield_(&[]);
            },
            |b| {
                b.loop_(&[], &[], |b, _| b.break_(&[]));
                else_id = Some(b.constant(Class::Word, 3));
                b.yield_(&[]);
            },
        );
        let last = b.constant(Class::Word, 4);
        last_id = Some(last);
        b.ret(&[last]);
    });
    let body = p.function(main).body().unwrap();
    let constants = p.every(body).filter_map(|op| match *op {
        Op::Constant { value } => Some(value),
        _ => None,
    });
    assert!(constants.eq([1, 3, 2, 4]));
    let results = p
        .walk_within(body)
        .flat_map(|(_, results)| results.iter().copied());
    assert!(results.map(Some).eq([first_id, else_id, then_id, last_id]));
}
