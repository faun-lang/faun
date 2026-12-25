use super::*;
use crate::ir::{Op, evaluate};
use barb::constructor;
use barb::parameter;
use num_bigint::BigUint;

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one case table comparing suffix joins against the old fold and counting body visits"
)]
fn plans_tag_suffix_joins_in_one_visit() {
    use ReturnValue::{Never, Nothing, Value};
    for expected in [
        vec![],
        vec![Never],
        vec![Never, Never, Never],
        vec![Nothing, Never, Nothing],
        vec![
            Value(Carried::One(Class::fixed(17))),
            Never,
            Value(Carried::One(Class::fixed(9))),
            Value(Carried::One(Class::fixed(1))),
            Value(Carried::One(Class::fixed(0))),
        ],
        (0..128)
            .map(|at| match at % 3 {
                0 => Never,
                1 => Value(Carried::One(Class::Natural)),
                _ => Value(Carried::One(Class::fixed(8))),
            })
            .collect(),
    ] {
        let arms = (0..expected.len()).map(|at| barb::Arm {
            ctor: barb::CtorId::at(at),
            body: barb::Body {
                bindings: barb::Range::EMPTY,
                tail: barb::ExprId::at(at),
            },
        });
        let mut visits = 0;
        let word = crate::ir::WordWidth::new(64);
        let plan = tag_plan(word, arms, |arm| {
            visits += 1;
            expected[arm.body.tail.index()]
        });
        assert_eq!(visits, expected.len());
        assert_eq!(plan.len(), expected.len());
        for (at, planned) in plan.iter().enumerate() {
            assert_eq!(planned.arm.ctor, barb::CtorId::at(at));
            // The old emission recomputed this left fold at every suffix.
            assert_eq!(
                planned.suffix,
                expected[at..]
                    .iter()
                    .copied()
                    .fold(Never, |joined, each| widest(word, joined, each))
            );
        }
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture covers product construction, sum tags, projection, calls, and evaluation"
)]
fn flattens_products_inside_tagged_unions() {
    for reaching in [false, true] {
        let mut source = barb::Program::default();
        let nat = source.declare_type("Nat");
        source.define_type(
            nat,
            &[constructor("Zero", &[]), constructor("Succ", &[nat])],
        );
        let pair = source.declare_type("Pair");
        source.define_type(pair, &[constructor("Pair", &[nat, nat])]);
        let pair_ctor = source.ctor_at(pair, 0);
        // One reaching itself through its fields has no bound on its size,
        // so it is a cell; one that does not is a tagged union. Reaching
        // itself twice keeps it from being a sequence.
        let maybe = source.declare_type("MaybePair");
        if reaching {
            source.define_type(
                maybe,
                &[
                    constructor("None", &[]),
                    constructor("Some", &[pair, maybe, maybe]),
                ],
            );
        } else {
            source.define_type(
                maybe,
                &[constructor("None", &[]), constructor("Some", &[pair])],
            );
        }
        let (none, some) = (source.ctor_at(maybe, 0), source.ctor_at(maybe, 1));
        let zero = source.intern_number(nat, 0).unwrap();
        let forty = source.intern_number(nat, 40).unwrap();
        let two = source.intern_number(nat, 2).unwrap();

        let second = source.declare("second", &[pair], nat);
        source.define(second, |b, args| {
            b.match_(args[0], pair, |_, _, fields| fields[1])
        });
        let value = source.declare("value", &[maybe], nat);
        source.define(value, |b, args| {
            b.match_(args[0], maybe, |b, ctor, fields| {
                if ctor == some {
                    b.call(second, &[fields[0]])
                } else {
                    b.known(zero)
                }
            })
        });
        let run = source.declare("run", &[], nat);
        source.define(run, |b, _| {
            let first = b.known(forty);
            let second = b.known(two);
            let pair = b.con(pair_ctor, &[first, second]);
            let some = if reaching {
                let rest = b.con(none, &[]);
                b.con(some, &[pair, rest, rest])
            } else {
                b.con(some, &[pair])
            };
            b.call(value, &[some])
        });
        let main = source.declare("main", &[], nat);
        source.define(main, |b, _| {
            b.call(run, &[]);
            // `value` is passed both, so which one it is is asked.
            let none = b.con(none, &[]);
            b.call(value, &[none]);
            b.known(zero)
        });
        source.set_entry(main);

        let machine = lower_built(&source, &Routines::builtin().with_word(64)).unwrap();
        // `Some`'s pair is laid inline as two leaves, and nothing projects a
        // pair back out as a cell of its own.
        let built: Vec<_> = machine
            .ops
            .iter()
            .filter_map(|op| match *op {
                Op::Cell { fields, .. } => Some(fields.len()),
                _ => None,
            })
            .collect();
        let (tag, field) = (
            machine
                .ops
                .iter()
                .any(|op| matches!(op, Op::CellTag { .. })),
            machine
                .ops
                .iter()
                .any(|op| matches!(op, Op::CellField { .. })),
        );
        if reaching {
            // `run`'s value is known whole, so it is laid out in the image
            // rather than built: its pair two leaves inline, then the rest
            // twice, a cell holding nothing. `main`'s `None` is built.
            assert_eq!(built, [0], "{}", machine.render());
            let laid: Vec<_> = machine
                .ops
                .iter()
                .filter_map(|op| match *op {
                    Op::Known(id) => Some(machine.known(id).leaves.len()),
                    _ => None,
                })
                .collect();
            assert_eq!(laid, [4], "{}", machine.render());
            assert!(tag && field, "{}", machine.render());
        } else {
            // The tag and the pair's two leaves, and no object at all.
            assert!(built.is_empty(), "{}", machine.render());
            assert!(!tag && !field, "{}", machine.render());
            let value = machine
                .functions()
                .iter()
                .find(|function| machine.name(function.name) == "value")
                .unwrap();
            assert_eq!(machine.signature(value.params).len(), 3);
        }
        let run = FunctionId::at(
            machine
                .functions()
                .iter()
                .position(|function| machine.name(function.name) == "run")
                .unwrap(),
        );
        let result = evaluate::evaluate(
            &machine,
            run,
            &[],
            evaluate::Config::default(),
            &mut evaluate::RejectHost,
        )
        .unwrap();
        assert_eq!(result.returned().unwrap(), &[BigUint::from(2u8)]);
    }
}

fn declare_natural(source: &mut barb::Program) -> barb::TypeId {
    let nat = source.declare_type("Nat");
    source.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    nat
}

fn declare_tag_choice(source: &mut barb::Program) -> barb::TypeId {
    let choice = source.declare_type("Choice");
    source.define_type(
        choice,
        &[
            constructor("A", &[]),
            constructor("B", &[]),
            constructor("C", &[]),
            constructor("D", &[]),
        ],
    );
    choice
}

fn selection() -> Program {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let unit = source.declare_type("Unit");
    source.define_type(unit, &[constructor("Unit", &[])]);
    let unit_ctor = source.ctor_at(unit, 0);
    let choice = declare_tag_choice(&mut source);
    let first = source.ctor_at(choice, 0).index();
    let values = [65536, 256, 1, 0].map(|n| source.intern_number(nat, n).unwrap());
    // Asked with authority, which carries nothing here.
    let read = source.declare("read_byte!", &[unit], choice);
    let select = source.declare("select", &[choice, choice, unit], nat);
    source.define(select, |b, args| {
        b.match_(args[0], choice, |b, ctor, _| {
            let value = values[ctor.index() - first];
            let result = b.match_(args[1], choice, |b, ctor, _| {
                // Different sibling scopes leave different scratch-stack lengths.
                for _ in 0..=ctor.index() - first {
                    b.con(unit_ctor, &[]);
                }
                b.known(value)
            });
            b.con(unit_ctor, &[]);
            result // Read a local after the nested match, not merely its tail.
        })
    });
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        let authority = b.con(unit_ctor, &[]);
        let outer = b.call(read, &[authority]);
        let inner = b.call(read, &[authority]);
        let unit = b.con(unit_ctor, &[]);
        b.call(select, &[outer, inner, unit])
    });
    source.set_entry(main);
    lower_built(&source, &Routines::builtin().with_word(64)).unwrap()
}

#[test]
fn preserves_suffix_widths_and_match_scopes() {
    let machine = selection();
    let select = FunctionId::at(
        machine
            .functions()
            .iter()
            .position(|f| machine.name(f.name) == "select")
            .unwrap(),
    );
    assert_eq!(
        machine.signature(machine.function(select).params).len(),
        2,
        "the unit parameter is erased"
    );
    let mut region = machine.function(select).body().unwrap();
    for bits in [17, 9, 1] {
        let (otherwise, result) = machine
            .walk(region)
            .find_map(|(op, results)| match op {
                Op::If { else_region, .. } => Some((*else_region, results[0])),
                _ => None,
            })
            .unwrap();
        assert_eq!(machine.class(result).width(), Some(bits));
        region = otherwise;
    }
    for (outer, expected) in [65536u32, 256, 1, 0].into_iter().enumerate() {
        for inner in 0u8..4 {
            let result = evaluate::evaluate(
                &machine,
                select,
                &[BigUint::from(outer), BigUint::from(inner)],
                evaluate::Config::default(),
                &mut evaluate::RejectHost,
            )
            .unwrap();
            assert_eq!(result.returned().unwrap(), &[BigUint::from(expected)]);
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exercise scratch restoration after both a returning and a nonreturning arm"
)]
#[test]
fn restores_local_scope_after_nonreturning_binding() {
    let mut source = barb::Program::default();
    let unit = source.declare_type("Unit");
    source.define_type(unit, &[constructor("Unit", &[])]);
    let ctor = source.ctor_at(unit, 0);
    let choice = source.declare_type("Choice");
    source.define_type(
        choice,
        &[constructor("Stop", &[]), constructor("Return", &[])],
    );
    let never = source.declare_type("Never");
    source.define_type(never, &[]);
    let stop = source.declare("stop", &[], never);
    let first = source.ctor_at(choice, 0);
    let entry = source.declare("entry", &[choice, unit], unit);
    source.define(entry, |b, args| {
        b.match_(args[0], choice, |b, arm, _| {
            b.con(ctor, &[]);
            b.con(ctor, &[]);
            if arm == first {
                b.call(stop, &[]);
            }
            args[1]
        })
    });
    source.set_entry(entry);
    barb::test_support::validate(&source).unwrap();
    let facts = barb::test_support::analyze(&source);
    let routines = Routines::default();
    let demand = Demand::discover(&source, &facts, &routines, entry, false).unwrap();
    let stored = super::super::data_layout::StoredLists::default();
    let splits = barb::FloatRanges::default();
    let lowering = Lowering {
        floats: false,
        wide_not_above: None,
        barb: &source,
        facts: &facts,
        splits: &splits,
        carries: demand.carries,
        leaves: demand.leaves,
        sequences: demand.sequences.into_values().collect(),
        takes: demand.takes,
        callees: vec![],
        error: std::cell::RefCell::default(),
        formed_calls: std::cell::RefCell::default(),
        byte_equalities: std::cell::RefCell::default(),
        byte_tables: std::cell::RefCell::default(),
        stored: &stored,
        emptied: emptied::Emptied::default(),
        dense_tags: demand.dense_tags,
        byte_views: std::cell::RefCell::default(),
        byte_owners: std::cell::RefCell::default(),
        looping: std::cell::RefCell::default(),
        round: std::cell::RefCell::default(),
        onward: std::cell::RefCell::default(),
        word_bytes: 8,
    };
    let body = source.function(entry).body().unwrap();
    let word = Some(Carried::One(Class::Word));
    let mut carried = vec![word, None];
    assert_eq!(
        lowering.body_result(body, &mut carried),
        ReturnValue::Nothing
    );
    assert_eq!(carried, [word, None]);
    let barb::Expr::Match(_, arms) = source.expr(body.tail) else {
        panic!("a match");
    };
    for (arm, expected) in source
        .arms(arms)
        .iter()
        .zip([ReturnValue::Never, ReturnValue::Nothing])
    {
        assert_eq!(lowering.body_result(arm.body, &mut carried), expected);
        assert_eq!(carried, [word, None]);
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture covers nested construction, projection, bounds, and evaluation"
)]
fn lowers_single_field_products_transparently() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let record = source.declare_inline_type("{count: Nat}");
    source.define_fields(
        record,
        &[constructor(
            "Record",
            &[barb::Field::of(nat).named("count")],
        )],
    );
    let record_ctor = source.ctor_at(record, 0);
    let host = source.declare_type("Host");
    source.define_type(host, &[constructor("Host", &[record])]);
    let host_ctor = source.ctor_at(host, 0);
    let rebuild = source.declare_named("rebuild", &[parameter("host", host)], nat);
    source.define(rebuild, |b, args| {
        let input = b.match_(args[0], host, |b, _, fields| {
            b.match_(fields[0], record, |_, _, fields| fields[0])
        });
        let startup = b.con(record_ctor, &[input]);
        let again = b.con(host_ctor, &[startup]);
        b.match_(again, host, |b, _, fields| {
            b.match_(fields[0], record, |_, _, fields| fields[0])
        })
    });
    let input = (0..42).fold(barb::Value(source.ctor_at(nat, 0), vec![]), |tail, _| {
        barb::Value(source.ctor_at(nat, 1), vec![tail])
    });
    let held = barb::Value(host_ctor, vec![barb::Value(record_ctor, vec![input])]);
    let known = source.intern(host, &held).unwrap();
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        let held = b.known(known);
        b.call(rebuild, &[held])
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    let machine = lower_built(&source, &Routines::builtin()).unwrap();
    assert!(machine.functions().iter().all(|function| {
        let held = machine.signature(function.params);
        held.iter().all(|class| matches!(class, Class::Bounded(_)))
    }));
    assert_eq!(
        evaluate::evaluate(
            &machine,
            machine.entry(),
            &[],
            evaluate::Config::default(),
            &mut evaluate::RejectHost,
        )
        .unwrap()
        .returned()
        .unwrap(),
        &[BigUint::from(42u8)]
    );
}

#[test]
fn lowers_known_single_field_product_to_field() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let record = source.declare_type("Record");
    source.define_type(record, &[constructor("Record", &[nat])]);
    let host = source.declare_type("Host");
    source.define_type(host, &[constructor("Host", &[record])]);
    let input = (0..42).fold(barb::Value(source.ctor_at(nat, 0), vec![]), |tail, _| {
        barb::Value(source.ctor_at(nat, 1), vec![tail])
    });
    let startup = barb::Value(source.ctor_at(record, 0), vec![input]);
    let known = source
        .intern(host, &barb::Value(source.ctor_at(host, 0), vec![startup]))
        .unwrap();
    let main = source.declare("main", &[], host);
    source.define(main, |b, _| b.known(known));
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    let machine = lower_built(&source, &Routines::default()).unwrap();
    let result = evaluate::evaluate(
        &machine,
        machine.entry(),
        &[],
        evaluate::Config::default(),
        &mut evaluate::RejectHost,
    )
    .unwrap();
    assert_eq!(result.returned().unwrap(), &[BigUint::from(42u8)]);
}

#[test]
fn skips_representing_unused_parameters() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let pair = source.declare_type("Pair");
    source.define_type(pair, &[constructor("Pair", &[nat, nat])]);
    let zero = source.ctor_at(nat, 0);
    let main = source.declare_named("main", &[parameter("unused", pair)], nat);
    source.define(main, |b, _| b.con(zero, &[]));
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    let machine = lower_built(&source, &Routines::default()).unwrap();
    assert!(
        machine
            .signature(machine.function(machine.entry()).params)
            .is_empty()
    );
}

#[test]
fn ignores_parameter_reads_in_impossible_arms() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let zero = source.ctor_at(nat, 0);
    let choice = source.declare_type("Choice");
    source.define_type(
        choice,
        &[constructor("Chosen", &[]), constructor("Impossible", &[])],
    );
    let chosen = source.ctor_at(choice, 0);
    let main = source.declare_named("main", &[parameter("impossible", nat)], nat);
    source.define(main, |b, args| {
        let scrutinee = b.con(chosen, &[]);
        b.match_(scrutinee, choice, |b, ctor, _| {
            if ctor == chosen {
                b.con(zero, &[])
            } else {
                args[0]
            }
        })
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    let machine = lower_built(&source, &Routines::default()).unwrap();
    assert!(
        machine
            .signature(machine.function(machine.entry()).params)
            .is_empty()
    );
}

#[test]
fn ignores_parameter_reads_after_nonreturning_call() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let never = source.declare_type("Never");
    source.define_type(never, &[]);
    let stop = source.declare("leave", &[], never);
    let main = source.declare_named("main", &[parameter("after", nat)], nat);
    source.define(main, |b, args| {
        b.call(stop, &[]);
        args[0]
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();
    let mut routines = Routines::default();
    routines.push(Routine {
        name: "leave".to_owned(),
        parameters: vec![],
        returns: Returns::Never,
    });

    let machine = lower_built(&source, &routines).unwrap();
    assert!(
        machine
            .signature(machine.function(machine.entry()).params)
            .is_empty()
    );
}

/// A match each of whose arms stops the program for a list too long to
/// build, answering a number: the match answers nowhere, and nothing after
/// it is written.
#[test]
fn answers_nowhere_where_every_arm_is_too_long() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let choice = declare_tag_choice(&mut source);
    let too_long = source.declare(barb::TOO_LONG, &[], nat);
    let main = source.declare_named("main", &[parameter("choice", choice)], nat);
    source.define(main, |b, args| {
        b.match_(args[0], choice, |b, _, _| b.call(too_long, &[]))
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();
    let machine = lower_built(&source, &Routines::default()).unwrap();
    crate::ir::validate(&machine).unwrap();
}

#[test]
fn preserves_external_parameter_names() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let zero = source.ctor_at(nat, 0);
    let never = source.declare_type("Never");
    source.define_type(never, &[]);
    let stop = source.declare_named("leave", &[parameter("status", nat)], never);
    let main = source.declare("main", &[], never);
    source.define(main, |b, _| {
        let status = b.con(zero, &[]);
        b.call(stop, &[status])
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();
    let mut routines = Routines::default();
    routines.push(Routine {
        name: "leave".to_owned(),
        parameters: vec![Parameter::Scalar(Class::fixed(0))],
        returns: Returns::Never,
    });

    let machine = lower_built(&source, &routines).unwrap();
    let stop = machine
        .functions()
        .iter()
        .position(|function| machine.name(function.name) == "leave")
        .map(FunctionId::at)
        .unwrap();
    assert_eq!(
        machine.parameter_names(stop).collect::<Vec<_>>(),
        ["status"]
    );
}

#[test]
fn drops_unused_parameters_and_arguments() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let zero = source.ctor_at(nat, 0);
    let keep = source.declare_named(
        "keep",
        &[parameter("kept", nat), parameter("ignored", nat)],
        nat,
    );
    source.define(keep, |_, args| args[0]);
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        let a = b.con(zero, &[]);
        let ignored = b.con(zero, &[]);
        b.call(keep, &[a, ignored])
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    let machine = lower_built(&source, &Routines::default()).unwrap();
    let keep = machine
        .functions()
        .iter()
        .find(|function| machine.name(function.name) == "keep")
        .unwrap();
    assert_eq!(machine.signature(keep.params), [Class::fixed(0)]);
    assert_eq!(
        machine
            .parameter_names(FunctionId::at(1))
            .collect::<Vec<_>>(),
        ["kept"]
    );
}

/// The functions in a lowered program named `name`.
fn named(machine: &Program, name: &str) -> FunctionId {
    FunctionId::at(
        machine
            .functions()
            .iter()
            .position(|function| machine.name(function.name) == name)
            .unwrap_or_else(|| panic!("`{name}` is lowered")),
    )
}

use crate::ir::test_support::returned as run;

/// A product is its fields' values: a call takes and answers one machine
/// value per leaf, nested products included, and nothing is built.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture covers nested construction, matching, calls, and evaluation"
)]
fn keeps_nested_products_flat_across_calls() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let flag = source.declare_type("Flag");
    source.define_type(flag, &[constructor("Off", &[]), constructor("On", &[])]);
    let pair = source.declare_type("Pair");
    source.define_type(pair, &[constructor("Pair", &[nat, flag])]);
    let pair_ctor = source.ctor_at(pair, 0);
    let triple = source.declare_type("Triple");
    source.define_type(triple, &[constructor("Triple", &[pair, nat])]);
    let triple_ctor = source.ctor_at(triple, 0);
    let on = source.ctor_at(flag, 1);
    let seven = source.intern_number(nat, 7).unwrap();
    let five = source.intern_number(nat, 5).unwrap();

    // rotate(Triple(Pair(a, f), b)) -> Triple(Pair(b, f), a)
    let rotate = source.declare("rotate", &[triple], triple);
    source.define(rotate, |b, args| {
        b.match_(args[0], triple, |b, _, fields| {
            let (inner, last) = (fields[0], fields[1]);
            b.match_(inner, pair, |b, _, fields| {
                let pair = b.con(pair_ctor, &[last, fields[1]]);
                b.con(triple_ctor, &[pair, fields[0]])
            })
        })
    });
    let first = source.declare("first", &[triple], nat);
    source.define(first, |b, args| {
        b.match_(args[0], triple, |b, _, fields| {
            b.match_(fields[0], pair, |_, _, fields| fields[0])
        })
    });
    let run_it = source.declare("run", &[], nat);
    source.define(run_it, |b, _| {
        let (seven, five) = (b.known(seven), b.known(five));
        let on = b.con(on, &[]);
        let pair = b.con(pair_ctor, &[seven, on]);
        let value = b.con(triple_ctor, &[pair, five]);
        let turned = b.call(rotate, &[value]);
        b.call(first, &[turned])
    });
    let zero_constant = source.intern_number(nat, 0).unwrap();
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        b.call(run_it, &[]);
        b.known(zero_constant)
    });
    source.set_entry(main);

    let machine = lower_built(&source, &Routines::builtin().with_word(64)).unwrap();
    assert!(
        !machine
            .ops
            .iter()
            .any(|op| matches!(op, Op::Cell { .. } | Op::CellField { .. })),
        "{}",
        machine.render()
    );
    let rotate = named(&machine, "rotate");
    // Both counts are only ever five or seven, and the flag is only `On`.
    let count = Class::Bounded(barb::Bounds {
        low: 5,
        high: Some(7),
    });
    let leaves = [count, Class::Bounded(barb::Bounds::at(1)), count];
    assert_eq!(machine.signature(machine.function(rotate).params), leaves);
    assert_eq!(
        machine.signature(machine.function(rotate).returns.classes()),
        leaves
    );
    assert_eq!(run(&machine, named(&machine, "run")), [BigUint::from(5u8)]);
}

/// A product with more leaves than a flat one may have is a cell, and so is
/// one that holds itself through products alone.
#[test]
fn boxes_wide_and_recursive_products() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let wide = source.declare_type("Wide");
    let fields = vec![nat; FLAT_LEAVES + 1];
    source.define_type(wide, &[constructor("Wide", &fields)]);
    let fits = source.declare_type("Fits");
    source.define_type(fits, &[constructor("Fits", &fields[1..])]);
    let knot = source.declare_type("Knot");
    source.define_type(knot, &[constructor("Knot", &[knot, nat])]);
    let zero = source.ctor_at(nat, 0);
    let zero_constant = source.intern_number(nat, 0).unwrap();
    let params = [
        parameter("wide", wide),
        parameter("fits", fits),
        parameter("knot", knot),
    ];
    let main = source.declare_named("main", &params, nat);
    source.define(main, |b, args| {
        let a = b.match_(args[0], wide, |_, _, fields| fields[0]);
        let c = b.match_(args[1], fits, |_, _, fields| fields[0]);
        let d = b.match_(args[2], knot, |_, _, fields| fields[1]);
        b.match_(a, nat, |_, ctor, _| if ctor == zero { c } else { d });
        b.known(zero_constant)
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    let machine = lower_built(&source, &Routines::default()).unwrap();
    let params = machine.signature(machine.function(machine.entry()).params);
    assert_eq!(params.len(), FLAT_LEAVES + 2);
    assert!(params[0].is_cell() && params[FLAT_LEAVES + 1].is_cell());
    assert!(
        params[1..=FLAT_LEAVES]
            .iter()
            .all(|&class| class == Class::Natural)
    );
    assert_eq!(
        machine.parameter_names(machine.entry()).nth(1),
        Some("fits.0")
    );
}

/// A product built into a known value counts as built: its fields are as
/// wide as the constant's, not only as the ones the program evaluates.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture declares its types, builds its values, and checks facts and evaluation"
)]
fn includes_constant_products_in_field_bounds() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let (zero, succ) = (source.ctor_at(nat, 0), source.ctor_at(nat, 1));
    let pair = source.declare_type("Pair");
    source.define_type(pair, &[constructor("Pair", &[nat, nat])]);
    let pair_ctor = source.ctor_at(pair, 0);
    let maybe = source.declare_type("Maybe");
    source.define_type(
        maybe,
        &[constructor("None", &[]), constructor("Some", &[pair])],
    );
    let some = source.ctor_at(maybe, 1);
    let number = |n: u64| {
        (0..n).fold(barb::Value(zero, vec![]), |tail, _| {
            barb::Value(succ, vec![tail])
        })
    };
    let known = source
        .intern(
            maybe,
            &barb::Value(
                some,
                vec![barb::Value(pair_ctor, vec![number(200), number(1)])],
            ),
        )
        .unwrap();
    let zero_constant = source.intern_number(nat, 0).unwrap();

    let first = source.declare("first", &[maybe], nat);
    source.define(first, |b, args| {
        b.match_(args[0], maybe, |b, ctor, fields| {
            if ctor == some {
                b.match_(fields[0], pair, |_, _, fields| fields[0])
            } else {
                b.known(zero_constant)
            }
        })
    });
    let run_it = source.declare("run", &[], nat);
    source.define(run_it, |b, _| {
        let zero = b.known(zero_constant);
        let optional_pair = b.con(pair_ctor, &[zero, zero]);
        let optional_pair = b.con(some, &[optional_pair]);
        b.call(first, &[optional_pair]);
        let known = b.known(known);
        b.call(first, &[known])
    });
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        b.call(run_it, &[]);
        b.known(zero_constant)
    });
    source.set_entry(main);

    let facts = barb::test_support::analyze(&source);
    assert_eq!(
        facts.field_bounds(&source, pair_ctor, 0),
        barb::Bounds {
            low: 0,
            high: Some(200)
        }
    );
    let machine = lower_built(&source, &Routines::builtin().with_word(64)).unwrap();
    assert_eq!(
        run(&machine, named(&machine, "run")),
        [BigUint::from(200u8)]
    );
}

/// A field carried round a recursion grows each time round, so what it can
/// hold is only known once the walk stops iterating: reading it back is
/// never narrower than the last value put there.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture declares its types, builds its values, and checks facts and evaluation"
)]
fn keeps_recursively_growing_product_field_wide() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let (zero, succ) = (source.ctor_at(nat, 0), source.ctor_at(nat, 1));
    let state = source.declare_type("State");
    source.define_type(state, &[constructor("S", &[nat, nat])]);
    let s = source.ctor_at(state, 0);
    let steps = source.intern_number(nat, 20).unwrap();
    let zero_constant = source.intern_number(nat, 0).unwrap();

    let bump = source.declare("bump", &[state], state);
    source.define(bump, |b, args| {
        b.match_(args[0], state, |b, _, fields| {
            let once = b.con(succ, &[fields[1]]);
            let twice = b.con(succ, &[once]);
            b.con(s, &[fields[0], twice])
        })
    });
    let go = source.declare("go", &[nat, state], nat);
    source.define(go, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                b.match_(args[1], state, |_, _, fields| fields[1])
            } else {
                let bumped = b.call(bump, &[args[1]]);
                b.call(go, &[fields[0], bumped])
            }
        })
    });
    let run_it = source.declare("run", &[], nat);
    source.define(run_it, |b, _| {
        let (steps, zero) = (b.known(steps), b.known(zero_constant));
        let start = b.con(s, &[zero, zero]);
        b.call(go, &[steps, start])
    });
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        b.call(run_it, &[]);
        b.known(zero_constant)
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    let facts = barb::test_support::analyze(&source);
    // The walk settles, and the total's field widened to anything on the
    // way; the count beside it stays zero.
    assert_eq!(facts.result_bounds(main), barb::Bounds::at(0));
    assert_eq!(facts.field_bounds(&source, s, 1).width(), None);
    assert_eq!(facts.field_bounds(&source, s, 0), barb::Bounds::at(0));
    let machine = lower_built(&source, &Routines::builtin().with_word(64)).unwrap();
    assert_eq!(run(&machine, named(&machine, "run")), [BigUint::from(40u8)]);
}

/// A nominal string wraps its bytes, as Faun's `Str` wraps `List(U8)`, and
fn wrapped_bytes(
    source: &mut barb::Program,
    nat: barb::TypeId,
    list: barb::TypeId,
    text: barb::TypeId,
) -> barb::ConstId {
    let bytes = source.intern_byte_spine(list, b"hi\n").unwrap();
    let barb::ConstantView::Spine(spine) = source.constant(bytes).view() else {
        panic!("a spine");
    };
    let elements: Vec<_> = spine.to_bytes().unwrap();
    let number = |n: u8| {
        (0..n).fold(barb::Value(source.ctor_at(nat, 0), vec![]), |tail, _| {
            barb::Value(source.ctor_at(nat, 1), vec![tail])
        })
    };
    let listed = elements.iter().rev().fold(
        barb::Value(source.ctor_at(list, 0), vec![]),
        |rest, &byte| barb::Value(source.ctor_at(list, 1), vec![number(byte), rest]),
    );
    source
        .intern(text, &barb::Value(source.ctor_at(text, 0), vec![listed]))
        .unwrap()
}

#[test]
fn passes_wrapped_string_as_bytes() {
    let mut source = barb::Program::default();
    let host = source.declare_type("Host");
    source.define_type(host, &[constructor("Host", &[])]);
    let unit = source.declare_type("Unit");
    source.define_type(unit, &[constructor("Unit", &[])]);
    let nat = declare_natural(&mut source);
    let list = source.declare_type("List");
    source.define_type(
        list,
        &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
    );
    let text = source.declare_type("Str");
    source.define_type(text, &[constructor("Str", &[list])]);
    let greeting = wrapped_bytes(&mut source, nat, list, text);
    let write = source.declare("log!", &[host, text], unit);
    let zero_constant = source.intern_number(nat, 0).unwrap();
    let main = source.declare_named("main!", &[parameter("host", host)], nat);
    source.define(main, |b, args| {
        let greeting = b.known(greeting);
        b.call(write, &[args[0], greeting]);
        b.known(zero_constant)
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    // The string is lowered as a value too, which nothing reads once the
    // call is passed its bytes, so only those are left.
    let machine = crate::ir::optimize(&lower_built(&source, &Routines::builtin()).unwrap());
    assert_eq!(machine.data(), b"hi\n");
}

/// A target's routine is called as its Faun signature says.
#[test]
#[expect(clippy::too_many_lines, reason = "each kind of type in a signature")]
fn reads_contract_off_signature() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let word = source.declare_type("U64");
    source.define_type(word, &[constructor("U64", &[nat])]);
    let byte = source.declare_type("U8");
    source.define_type(byte, &[constructor("U8", &[nat])]);
    let handle = source.declare_type("Handle");
    source.define_type(handle, &[constructor("Handle", &[byte])]);
    let unit = source.declare_type("Unit");
    source.define_type(unit, &[constructor("Unit", &[])]);
    let never = source.declare_type("Never");
    source.define_type(never, &[]);
    let bytes = source.declare_type("List");
    source.define_type(
        bytes,
        &[constructor("Nil", &[]), constructor("Cons", &[byte, bytes])],
    );
    let read = source.declare_type("Read");
    source.define_type(read, &[constructor("Read", &[bytes, nat])]);

    let routines = Routines::builtin().with_word(16);
    let (a_word, wide) = (Parameter::Scalar(Class::Word), Class::fixed(64));
    let count = Class::fixed(16);
    let cases = [
        (
            &[handle, nat][..],
            read,
            &[a_word, a_word][..],
            Returns::Filled(count),
        ),
        (
            &[nat, bytes],
            nat,
            &[a_word, Parameter::Bytes],
            Returns::Value(count),
        ),
        (
            &[unit, word],
            unit,
            &[Parameter::Scalar(wide)],
            Returns::Unit,
        ),
        (&[], word, &[], Returns::Value(wide)),
        (&[nat], byte, &[a_word], Returns::Value(Class::fixed(8))),
        (&[byte], never, &[a_word], Returns::Never),
    ];
    for (at, (takes, gives, parameters, returns)) in cases.into_iter().enumerate() {
        let id = source.declare(&format!("routine{at}!"), takes, gives);
        let contract = contract(&source, &routines, id).unwrap();
        assert_eq!(contract.parameters, parameters, "{at}");
        assert_eq!(contract.returns, returns, "{at}");
    }
    for (takes, gives, expected) in [
        (&[read][..], nat, "takes a `Read`"),
        (&[nat], bytes, "returns a `List`"),
        (&[bytes], read, "how many there is room for"),
    ] {
        let id = source.declare("wrong!", takes, gives);
        let error = contract(&source, &routines, id).unwrap_err();
        assert!(error.contains(expected), "{error}");
    }
}

/// A program passing a routine a list of one `name`, a type around a number,
/// made of a number nothing bounds.
fn logs_list_of_unbounded(name: &str) -> barb::Program {
    logs_list_of(name, None)
}

/// A program passing a routine a list of one `name`, a type around a number,
/// made of `known` where it is given, and otherwise of a number nothing
/// bounds.
fn logs_list_of(name: &str, known: Option<u64>) -> barb::Program {
    let mut source = barb::Program::default();
    let host = source.declare_type("Host");
    source.define_type(host, &[constructor("Host", &[])]);
    let unit = source.declare_type("Unit");
    source.define_type(unit, &[constructor("Unit", &[])]);
    let nat = declare_natural(&mut source);
    let element = source.declare_type(name);
    source.define_type(element, &[constructor(name, &[nat])]);
    let list = source.declare_type("List");
    source.define_type(
        list,
        &[
            constructor("Nil", &[]),
            constructor("Cons", &[element, list]),
        ],
    );
    let count = source.declare("count!", &[host], nat);
    let log = source.declare("log!", &[host, list], unit);
    let zero = source.intern_number(nat, 0).unwrap();
    let main = source.declare_named("main!", &[parameter("host", host)], nat);
    let (wrap, nil, cons) = (
        source.ctor_at(element, 0),
        source.ctor_at(list, 0),
        source.ctor_at(list, 1),
    );
    let known = known.map(|value| source.intern_number(nat, value).unwrap());
    source.define(main, |b, args| {
        let counted = match known {
            Some(value) => b.known(value),
            None => b.call(count, &[args[0]]),
        };
        let wrapped = b.con(wrap, &[counted]);
        let rest = b.con(nil, &[]);
        let listed = b.con(cons, &[wrapped, rest]);
        b.call(log, &[args[0], listed]);
        b.known(zero)
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();
    source
}

/// A list of `U8` is passed to a routine as bytes, held a byte to an element,
/// even where the ranges bound its elements wider, as they do a rotation's. A
/// list of a type that only wraps a number is held as wide as its ranges say.
#[test]
fn holds_list_of_standard_bytes_a_byte_to_an_element() {
    let routines = Routines::builtin().with_word(64);
    let machine = lower_built(&logs_list_of_unbounded("U8"), &routines).unwrap();
    let byte = Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(255),
    });
    assert!(
        machine
            .shape_ids()
            .any(|shape| machine.shaped(shape) == [byte])
    );
    let error = lower_built(&logs_list_of_unbounded("Byte"), &routines).unwrap_err();
    assert!(error.contains("`log!` reads a byte string"), "{error}");
}

/// A list of `U32` that a routine reads is held four bytes to an element,
/// even where its elements are known to be small, since the routine reads
/// that width. The same list that no routine reads is held as narrow as its
/// elements.
#[test]
fn holds_list_a_routine_reads_at_its_elements_width() {
    let routines = Routines::builtin().with_word(64);
    let word = Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(u64::from(u32::MAX)),
    });
    let holds = |machine: &Program, class| {
        machine
            .shape_ids()
            .any(|shape| machine.shaped(shape) == [class])
    };
    for known in [None, Some(5)] {
        let machine = lower_built(&logs_list_of("U32", known), &routines).unwrap();
        assert!(holds(&machine, word), "{known:?}");
    }
}

/// A known value of a type whose step holds two fields beside its rest is
/// a chain of cells, each step holding the one after it; a step of one
/// field is still a sequence, held in a buffer.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture declares both spines, their known values and readers, and checks evaluation"
)]
fn lays_out_known_spine_of_wide_steps_as_cells() {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let (zero, succ) = (source.ctor_at(nat, 0), source.ctor_at(nat, 1));
    let number = |n: u64| {
        (0..n).fold(barb::Value(zero, vec![]), |tail, _| {
            barb::Value(succ, vec![tail])
        })
    };
    let wide = source.declare_type("Wide");
    source.define_type(
        wide,
        &[
            constructor("End", &[]),
            constructor("Step", &[nat, wide, nat]),
        ],
    );
    let (end, step) = (source.ctor_at(wide, 0), source.ctor_at(wide, 1));
    let narrow = source.declare_type("Narrow");
    source.define_type(
        narrow,
        &[
            constructor("Empty", &[]),
            constructor("Push", &[nat, narrow]),
        ],
    );
    let (empty, push) = (source.ctor_at(narrow, 0), source.ctor_at(narrow, 1));
    let steps = barb::Value(
        step,
        vec![
            number(3),
            barb::Value(step, vec![number(5), barb::Value(end, vec![]), number(6)]),
            number(4),
        ],
    );
    let steps = source.intern(wide, &steps).unwrap();
    let ended = source.intern(wide, &barb::Value(end, vec![])).unwrap();
    let pushed = barb::Value(push, vec![number(9), barb::Value(empty, vec![])]);
    let pushed = source.intern(narrow, &pushed).unwrap();
    let nothing = source.intern_number(nat, 0).unwrap();

    let last = source.declare_named("last", &[parameter("steps", wide)], nat);
    source.define(last, |b, args| {
        b.match_(args[0], wide, |b, ctor, fields| {
            if ctor == end {
                return b.known(nothing);
            }
            let after = b.call(last, &[fields[1]]);
            b.match_(
                after,
                nat,
                |_, ctor, _| {
                    if ctor == zero { fields[2] } else { after }
                },
            )
        })
    });
    let first = source.declare_named("first", &[parameter("pushed", narrow)], nat);
    source.define(first, |b, args| {
        b.match_(args[0], narrow, |b, ctor, fields| {
            if ctor == empty {
                b.known(nothing)
            } else {
                fields[0]
            }
        })
    });
    let of_steps = source.declare("of_steps", &[], nat);
    source.define(of_steps, |b, _| {
        let steps = b.known(steps);
        b.call(last, &[steps])
    });
    let of_end = source.declare("of_end", &[], nat);
    source.define(of_end, |b, _| {
        let ended = b.known(ended);
        b.call(last, &[ended])
    });
    let of_pushed = source.declare("of_pushed", &[], nat);
    source.define(of_pushed, |b, _| {
        let pushed = b.known(pushed);
        b.call(first, &[pushed])
    });
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        b.call(of_steps, &[]);
        b.call(of_end, &[]);
        b.call(of_pushed, &[])
    });
    source.set_entry(main);
    barb::test_support::validate(&source).unwrap();

    let machine = lower_built(&source, &Routines::builtin().with_word(64)).unwrap();
    let held = |name| {
        let function = machine.function(named(&machine, name));
        machine.signature(function.params).to_vec()
    };
    assert!(matches!(held("last")[..], [class] if class.is_cell()));
    assert!(held("first")[0].is_buffer());
    assert_eq!(
        run(&machine, named(&machine, "of_steps")),
        [BigUint::from(6u8)]
    );
    assert_eq!(
        run(&machine, named(&machine, "of_end")),
        [BigUint::from(0u8)]
    );
    assert_eq!(
        run(&machine, named(&machine, "of_pushed")),
        [BigUint::from(9u8)]
    );
}

/// A program whose "run0" builds a sum's first constructor of 3 and whose
/// "run1" builds its second of `largest`, and hands each to "below", which
/// answers the second's number or zero.
fn two_numbers(largest: u64) -> barb::Program {
    let mut source = barb::Program::default();
    let nat = declare_natural(&mut source);
    let integer = source.declare_type("Integer");
    source.define_type(
        integer,
        &[constructor("Pos", &[nat]), constructor("NegSucc", &[nat])],
    );
    let ctors = [0, 1].map(|at| source.ctor_at(integer, at));
    let numbers = [3, largest].map(|number| source.intern_number(nat, number).unwrap());
    let known_zero = source.intern_number(nat, 0).unwrap();
    let below = source.declare("below", &[integer], nat);
    source.define(below, |b, args| {
        b.match_(args[0], integer, |b, ctor, fields| {
            if ctor == ctors[1] {
                fields[0]
            } else {
                b.known(known_zero)
            }
        })
    });
    let runs = ctors.map(|ctor| {
        let run = source.declare(&format!("run{}", source.tag(ctor)), &[], nat);
        source.define(run, |b, _| {
            let number = b.known(numbers[usize::from(ctor == ctors[1])]);
            let built = b.con(ctor, &[number]);
            b.call(below, &[built])
        });
        run
    });
    let main = source.declare("main", &[], nat);
    source.define(main, |b, _| {
        for run in runs {
            b.call(run, &[]);
        }
        b.known(known_zero)
    });
    source.set_entry(main);
    source
}

/// A sum of two numbers is a signed word where both leave its top bit clear,
/// and a tag beside a number where one may not or the word is narrow.
#[test]
fn holds_two_small_numbers_as_a_signed_word() {
    for (word, largest, leaves) in [
        (64, 1 << 40, 1),
        (32, 1 << 30, 1),
        (32, 1 << 31, 2),
        (16, 1 << 8, 2),
        (64, u64::MAX, 2),
    ] {
        let source = two_numbers(largest);
        let machine = lower_built(&source, &Routines::builtin().with_word(word)).unwrap();
        let below = machine.function(named(&machine, "below"));
        assert_eq!(
            machine.signature(below.params).len(),
            leaves,
            "{word} {largest}"
        );
        for (name, expected) in [("run0", 0), ("run1", largest)] {
            assert_eq!(
                run(&machine, named(&machine, name)),
                [BigUint::from(expected)]
            );
        }
    }
}
