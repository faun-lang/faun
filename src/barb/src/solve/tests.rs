use super::super::CtorId;
use super::super::numeric::{Function, Site, Statement};
use super::{NotSettled, Scratch, Solution, WIDEN, solve, solve_fields, solve_within};
use crate::Bounds;
use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{
    ArithmeticRecognition, Arm, Block, Built, Call, CallExit, CallRecognition, ComparisonTags,
    Evaluation, Field, FieldBinding, Kind, MatchImplications, Numeric, Term, Test, Var,
};

/// Whether `tight` proves at least what `loose` does: every bound it
/// gives within the other's, nothing reached counting as no bound.
pub(in super::super) fn proves_at_least(tight: &Solution, loose: &Solution) -> bool {
    let within = |tight: Bounds, loose: Bounds| {
        let known = |stored: Bounds| {
            if stored.is_nothing() {
                Bounds::ANY
            } else {
                stored
            }
        };
        known(tight).within(known(loose))
    };
    let each = |tight: &[Bounds], loose: &[Bounds]| {
        tight
            .iter()
            .zip(loose)
            .all(|(&tight, &loose)| within(tight, loose))
    };
    let some = |tight: &[Option<Bounds>], loose: &[Option<Bounds>]| {
        tight.iter().zip(loose).all(|(tight, loose)| {
            within(tight.unwrap_or(Bounds::ANY), loose.unwrap_or(Bounds::ANY))
        })
    };
    each(&tight.terms, &loose.terms)
        && each(&tight.matched, &loose.matched)
        && tight
            .arguments
            .iter()
            .zip(&loose.arguments)
            .all(|(tight, loose)| each(tight, loose))
        && tight
            .parameter_bounds
            .iter()
            .zip(&loose.parameter_bounds)
            .all(|pair| match pair {
                (Some(tight), Some(loose)) => each(tight, loose),
                (_, None) => true,
                (None, Some(loose)) => loose.iter().all(|&stored| within(Bounds::ANY, stored)),
            })
        && some(&tight.result_bounds, &loose.result_bounds)
        && some(&tight.slots, &loose.slots)
}

/// Terms numbered as they are written, so each is recorded apart.
struct Terms(usize);

impl Terms {
    fn term(&mut self, kind: Kind) -> Term {
        self.0 += 1;
        Term {
            expr: self.0 - 1,
            kind,
        }
    }

    fn call(&mut self, callee: usize, args: Vec<Var>, operation: Option<Operation>) -> Term {
        self.term(Kind::Call(Call {
            callee,
            args,
            recognition: CallRecognition {
                arithmetic: operation.map(|operation| ArithmeticRecognition {
                    operation,
                    tags: ComparisonTags { yes: 1, no: 0 },
                }),
                sequence: None,
            },
            float: None,
            count: None,
            truncation: None,
            exit: CallExit::Returns,
        }))
    }

    fn constant(&mut self, value: u64) -> Term {
        self.term(Kind::Const {
            value: Bounds::at(value),
            exact: Some(u128::from(value)),
            stores: Box::default(),
            resets: Box::default(),
            record: None,
        })
    }
}

fn statements(terms: Vec<Term>, first: Site) -> Vec<Statement> {
    terms
        .into_iter()
        .enumerate()
        .map(|(at, term)| Statement {
            site: first + at,
            term,
        })
        .collect()
}

const ADD: usize = 1;
const LESS: usize = 2;

fn less() -> Operation {
    Operation::LessThan {
        yes: CtorId::at(1),
        no: CtorId::at(0),
    }
}

/// `walk(list, count)`: the count when the list is empty, and else the
/// walk of the rest with one more counted, passed a list of at most
/// `most` and a count of zero. With `ADD` and `LESS` recognized.
#[expect(
    clippy::too_many_lines,
    reason = "a numeric program written out by hand"
)]
fn counting(most: u64) -> Numeric {
    let mut terms = Terms(0);
    // Values: 0 list, 1 count; the step arm binds 2 rest; then 3 one,
    // 4 count + 1.
    let one = terms.constant(1);
    let stepped = terms.call(ADD, vec![1, 3], Some(Operation::Add));
    let again = terms.call(0, vec![2, 4], None);
    let empty = terms.term(Kind::Copy(1));
    let walk = Block {
        statements: Vec::new(),
        tail: terms.term(Kind::Match {
            on: 0,
            arms: vec![
                Arm {
                    ctor: 0,
                    test: Test::Empty,
                    fields: Vec::new(),
                    body: Block {
                        statements: Vec::new(),
                        tail: empty,
                    },
                },
                Arm {
                    ctor: 1,
                    test: Test::Step(0),
                    fields: vec![FieldBinding {
                        within: None,
                        site: 2,
                        field: Field::Rest,
                    }],
                    body: Block {
                        statements: statements(vec![one, stepped], 3),
                        tail: again,
                    },
                },
            ],
            implications: MatchImplications::Ignore,
        }),
    };
    let operation = |operation| Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Operation(operation, ComparisonTags { yes: 1, no: 0 }),
    };
    Numeric {
        functions: vec![
            Function {
                counts: vec![true, true],
                entry_inputs: Some(vec![Bounds::new(0, Some(most)), Bounds::at(0)]),
                evaluation: Evaluation::body(walk),
            },
            operation(Operation::Add),
            operation(less()),
        ],
        terms: terms.0,
        ..Numeric::default()
    }
}

/// The count beside the list goes up by one as the list goes down by
/// one, so both are bounded from what the walk is first passed, with no
/// climb one step at a time.
#[test]
fn bounds_count_beside_list_without_climbing() {
    let solution = solve(&counting(1000));
    assert!(solution.walks[0] <= 3, "{:?}", solution.walks);
    let parameters = solution.parameter_bounds[0]
        .clone()
        .expect("parameter bounds must be available");
    assert_eq!(parameters, [Bounds::new(0, Some(1000)); 2]);
}

/// The walk from the entry says the call to itself can pass the count
/// one more than the entry holds, at the end of the list; no run does,
/// and the facts say what the closed form says.
#[test]
fn passes_itself_what_closed_form_holds() {
    let program = counting(1000);
    let solution = solve(&program);
    let held = solution.parameter_bounds[0]
        .clone()
        .expect("parameter bounds must be available");
    let passed = &solution.arguments[again_expr(&program)];
    assert!(
        passed
            .iter()
            .zip(&held)
            .all(|(passed, held)| passed.within(*held)),
        "{passed:?} {held:?}"
    );
}

/// Climbing alone stops at the threshold the count was widened to, where
/// narrowing brings it back to the bound its test gives; both hold it.
#[test]
fn climbs_to_sound_coarser_bounds() {
    let program = climbing();
    let plan = super::Plan::build(&program, super::Purpose::Fields);
    let stored = super::climb_fields(&program, &plan, program.terms);
    let climbed = super::trusted(&program, &plan, stored);
    let solved = solve(&program);
    assert!(proves_at_least(&solved, &climbed));
    let i = |solution: &Solution| {
        solution.parameter_bounds[1]
            .clone()
            .expect("parameter bounds must be available")[1]
    };
    assert_eq!(i(&solved).high, Some(1000));
    assert!(
        i(&climbed).high.is_none_or(|high| high > 1000),
        "{:?}",
        i(&climbed)
    );
}

/// `walk(bit, total)`: while `bit + 9 < total`, the walk of `bit + 9`;
/// passed a total of at most `most`. The guard on the sum bounds `bit`
/// itself, with no walk back through the sum.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "a numeric program written out by hand"
)]
fn bounds_operands_from_sum_guards() {
    let mut terms = Terms(0);
    // Values: 0 bit, 1 total, 2 nine, 3 bit + 9, 4 sum < total.
    let nine = terms.constant(9);
    let sum = terms.call(ADD, vec![0, 2], Some(Operation::Add));
    let below = terms.call(LESS, vec![3, 1], Some(less()));
    let again = terms.call(0, vec![3, 1], None);
    let stop = terms.term(Kind::Copy(0));
    let body = Block {
        statements: statements(vec![nine, sum, below], 2),
        tail: terms.term(Kind::Match {
            on: 4,
            arms: vec![
                Arm {
                    ctor: 10,
                    test: Test::Tag(0),
                    fields: Vec::new(),
                    body: Block {
                        statements: Vec::new(),
                        tail: stop,
                    },
                },
                Arm {
                    ctor: 11,
                    test: Test::Tag(1),
                    fields: Vec::new(),
                    body: Block {
                        statements: Vec::new(),
                        tail: again,
                    },
                },
            ],
            implications: MatchImplications::Ignore,
        }),
    };
    let operation = |operation| Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Operation(operation, ComparisonTags { yes: 1, no: 0 }),
    };
    let program = Numeric {
        functions: vec![
            Function {
                counts: vec![true, true],
                entry_inputs: Some(vec![Bounds::at(0), Bounds::new(0, Some(4096))]),
                evaluation: Evaluation::body(body),
            },
            operation(Operation::Add),
            operation(less()),
        ],
        terms: terms.0,
        ..Numeric::default()
    };
    let solution = solve(&program);
    let bit = solution.parameter_bounds[0]
        .clone()
        .expect("parameter bounds must be available")[0];
    assert!(bit.high.is_some_and(|high| high <= 4096), "{bit:?}");
    // What the call iterating is passed is below the total.
    assert!(
        solution.arguments[again_expr(&program)][0]
            .high
            .is_some_and(|high| high < 4096)
    );
}

/// A count beside a walk passed a list of at most ten, whose empty end
/// is reached from the first time round: what it answers grows with
/// the count it is passed, and the count is widened first, bounded by
/// the list through their sum, so the result is never widened past it.
#[test]
fn widens_result_with_growing_input() {
    let solution = solve(&counting(10));
    assert_eq!(
        solution.result_bounds[0].and_then(|computed| computed.high),
        Some(10)
    );
}

/// `main(n)`: `other(5)` and `count(n, 0)`, passed `n` of at most a
/// thousand; `count(n, i)`: while `i < n`, `count(n, i + 1)`, and else
/// `i`; `other(x)`: `x + 1`.
#[expect(
    clippy::too_many_lines,
    reason = "a numeric program written out by hand"
)]
fn climbing() -> Numeric {
    const COUNT: usize = 1;
    const ADD: usize = 2;
    const LESS: usize = 3;
    const OTHER: usize = 4;
    let mut terms = Terms(0);
    // main: 0 n, 1 zero, 2 five, 3 other(five).
    let main = {
        let zero = terms.constant(0);
        let five = terms.constant(5);
        let other = terms.call(OTHER, vec![2], None);
        Block {
            statements: statements(vec![zero, five, other], 1),
            tail: terms.call(COUNT, vec![0, 1], None),
        }
    };
    // count: 0 n, 1 i, 2 i < n; continuing, 3 one, 4 i + 1.
    let count = {
        let below = terms.call(LESS, vec![1, 0], Some(less()));
        let stop = terms.term(Kind::Copy(1));
        let one = terms.constant(1);
        let next = terms.call(ADD, vec![1, 3], Some(Operation::Add));
        let again = terms.call(COUNT, vec![0, 4], None);
        Block {
            statements: statements(vec![below], 2),
            tail: terms.term(Kind::Match {
                on: 2,
                arms: vec![
                    Arm {
                        ctor: 10,
                        test: Test::Tag(0),
                        fields: Vec::new(),
                        body: Block {
                            statements: Vec::new(),
                            tail: stop,
                        },
                    },
                    Arm {
                        ctor: 11,
                        test: Test::Tag(1),
                        fields: Vec::new(),
                        body: Block {
                            statements: statements(vec![one, next], 3),
                            tail: again,
                        },
                    },
                ],
                implications: MatchImplications::Ignore,
            }),
        }
    };
    // other: 0 x, 1 one, 2 x + 1.
    let other = {
        let one = terms.constant(1);
        let sum = terms.call(ADD, vec![0, 1], Some(Operation::Add));
        Block {
            statements: statements(vec![one, sum], 1),
            tail: terms.term(Kind::Copy(2)),
        }
    };
    let body = |counts: usize, entry_inputs, block| Function {
        counts: vec![true; counts],
        entry_inputs,
        evaluation: Evaluation::body(block),
    };
    let operation = |operation| Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Operation(operation, ComparisonTags { yes: 1, no: 0 }),
    };
    let functions = vec![
        body(1, Some(vec![Bounds::new(0, Some(1000))]), main),
        body(2, None, count),
        operation(Operation::Add),
        operation(less()),
        body(1, None, other),
    ];
    assert_eq!(functions.len(), OTHER + 1);
    Numeric {
        functions,
        terms: terms.0,
        ..Numeric::default()
    }
}

/// A recursion climbing a thousand settles, widened and all, before
/// what calls it is walked again, so its caller is walked a few times
/// rather than once for each step of the climb; and a definition that
/// only adds, as the climb does, is not walked again each time the sums
/// the climb evaluates grow, since nothing reads what an operation's
/// definition answers.
#[test]
fn settles_recursion_before_revisiting_callers() {
    let solution = solve(&climbing());
    assert!(solution.walks[0] <= 3, "{:?}", solution.walks);
    assert!(solution.walks[4] <= 2, "{:?}", solution.walks);
    assert!(solution.walks[1] >= WIDEN, "{:?}", solution.walks);
    let i = solution.parameter_bounds[1]
        .clone()
        .expect("parameter bounds must be available")[1];
    assert_eq!((i.low, i.high), (0, Some(1000)));
    assert_eq!(solution.result_bounds[4], Some(Bounds::at(6)));
}

/// `main()`: `walk_k(0)` for each `k` from one to `loops`; `walk_k(i)`:
/// while `i < 3`, `walk_k(i + 1)`, and else `last(k)`; `last(x)`: `x`.
#[expect(
    clippy::too_many_lines,
    reason = "a numeric program written out by hand"
)]
fn many_walks(loops: u64) -> Numeric {
    let first = 4;
    let mut terms = Terms(0);
    let mut main = Vec::new();
    main.push(terms.constant(0));
    let walks: Vec<Block> = (1..=loops)
        .map(|k| {
            let at = first + usize::try_from(k).expect("small") - 1;
            main.push(terms.call(at, vec![0], None));
            // walk_k: 0 i, 1 three, 2 one, 3 i + 1, 4 i < 3, 5 k.
            let three = terms.constant(3);
            let one = terms.constant(1);
            let next = terms.call(1, vec![0, 2], Some(Operation::Add));
            let below = terms.call(2, vec![0, 1], Some(less()));
            let mine = terms.constant(k);
            let last = terms.call(3, vec![5], None);
            let again = terms.call(at, vec![3], None);
            Block {
                statements: statements(vec![three, one, next, below, mine], 1),
                tail: terms.term(Kind::Match {
                    on: 4,
                    arms: vec![
                        Arm {
                            ctor: 10,
                            test: Test::Tag(0),
                            fields: Vec::new(),
                            body: Block {
                                statements: Vec::new(),
                                tail: last,
                            },
                        },
                        Arm {
                            ctor: 11,
                            test: Test::Tag(1),
                            fields: Vec::new(),
                            body: Block {
                                statements: Vec::new(),
                                tail: again,
                            },
                        },
                    ],
                    implications: MatchImplications::Ignore,
                }),
            }
        })
        .collect();
    let tail = terms.term(Kind::Copy(0));
    let operation = |operation| Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Operation(operation, ComparisonTags { yes: 1, no: 0 }),
    };
    let mut functions = vec![
        Function {
            counts: Vec::new(),
            entry_inputs: Some(Vec::new()),
            evaluation: Evaluation::body(Block {
                statements: statements(main, 0),
                tail,
            }),
        },
        operation(Operation::Add),
        operation(less()),
        Function {
            counts: vec![true],
            entry_inputs: None,
            evaluation: Evaluation::body(Block {
                statements: Vec::new(),
                tail: terms.term(Kind::Copy(0)),
            }),
        },
    ];
    functions.extend(walks.into_iter().map(|walk| Function {
        counts: vec![true],
        entry_inputs: None,
        evaluation: Evaluation::body(walk),
    }));
    Numeric {
        functions,
        terms: terms.0,
        ..Numeric::default()
    }
}

/// Each of a dozen recursions hands one definition a number of its
/// own once it has gone round: what that definition is passed grows a
/// dozen times, but in one sweep, and each recursion iterating hands
/// it its number from outside, so it is not taken for a climb and
/// widened.
#[test]
fn preserves_bounds_from_multiple_recursions() {
    let solution = solve(&many_walks(12));
    let inputs = solution.parameter_bounds[3]
        .clone()
        .expect("parameter bounds must be available")[0];
    assert_eq!((inputs.low, inputs.high), (1, Some(12)));
    assert_eq!(
        solution.result_bounds[3].and_then(|computed| computed.high),
        Some(12)
    );
}

/// The term the self-call of the guarded walk was recorded against.
fn again_expr(program: &Numeric) -> usize {
    let Evaluation::Body(body) = &program.functions[0].evaluation else {
        unreachable!("a body")
    };
    let Kind::Match { arms, .. } = &body.tail.kind else {
        unreachable!("a match")
    };
    arms[1].body.tail.expr
}

/// `main` calls a definition counting `count` down with `count` and
/// `code`; its step arm evaluates `step` of the code and itself from
/// values 3 on and calls itself as `step` says, the rest value 2, and
/// its empty arm answers the code.
/// The sum is definition 2.
#[expect(
    clippy::too_many_lines,
    reason = "two definitions and the sum, written out"
)]
fn counted_down(count: u64, code: u64, step: impl Fn(&mut Terms) -> (Vec<Term>, Term)) -> Numeric {
    let mut terms = Terms(0);
    let main = Block {
        statements: statements(vec![terms.constant(count), terms.constant(code)], 1),
        tail: terms.call(1, vec![1, 2], None),
    };
    let empty = terms.term(Kind::Copy(1));
    let (worked, tail) = step(&mut terms);
    let body = Block {
        statements: Vec::new(),
        tail: terms.term(Kind::Match {
            on: 0,
            arms: vec![
                Arm {
                    ctor: 0,
                    test: Test::Empty,
                    fields: Vec::new(),
                    body: Block {
                        statements: Vec::new(),
                        tail: empty,
                    },
                },
                Arm {
                    ctor: 1,
                    test: Test::Step(0),
                    fields: vec![FieldBinding {
                        within: None,
                        site: 2,
                        field: Field::Rest,
                    }],
                    body: Block {
                        statements: statements(worked, 3),
                        tail,
                    },
                },
            ],
            implications: MatchImplications::Ignore,
        }),
    };
    Numeric {
        functions: vec![
            Function {
                counts: vec![true],
                entry_inputs: Some(vec![Bounds::at(0)]),
                evaluation: Evaluation::body(main),
            },
            Function {
                counts: vec![true, true],
                entry_inputs: None,
                evaluation: Evaluation::body(body),
            },
            Function {
                counts: vec![true, true],
                entry_inputs: None,
                evaluation: Evaluation::Operation(Operation::Add, ComparisonTags { yes: 1, no: 0 }),
            },
        ],
        terms: terms.0,
        ..Numeric::default()
    }
}

/// Doubling a code and adding one, a count's worth of times from
/// zero, answers one less than two to the count: each call handing a
/// small count is walked apart, as deep as the count goes, where every
/// call joined would widen the code without end.
#[test]
fn evaluates_small_countdown_exactly() {
    let program = counted_down(3, 0, |terms| {
        // 3 the code doubled, 4 one, 5 that and one.
        let doubled = terms.call(2, vec![1, 1], Some(Operation::Add));
        let one = terms.constant(1);
        let more = terms.call(2, vec![3, 4], Some(Operation::Add));
        let again = terms.call(1, vec![2, 5], None);
        (vec![doubled, one, more], again)
    });
    let solution = solve(&program);
    // Each walk apart is passed one count, so knows the code outright.
    assert_eq!(solution.result_bounds[0], Some(Bounds::at(7)));
    // What the definition is passed is what each walk apart was.
    let parameter_bounds = solution.parameter_bounds[1]
        .clone()
        .expect("parameter bounds must be available");
    assert_eq!(parameter_bounds[0].high, Some(3));
    assert_eq!(parameter_bounds[1].high, Some(7));
    // All walks contribute, even when the general entry is never reached.
    let Evaluation::Body(body) = &program.functions[1].evaluation else {
        unreachable!("a countdown")
    };
    let Kind::Match { arms, .. } = &body.tail.kind else {
        unreachable!("a countdown")
    };
    let doubled = arms[1].body.statements[0].term.expr;
    assert_eq!(solution.matched[body.tail.expr], Bounds::new(0, Some(3)));
    assert_eq!(solution.terms[doubled], Bounds::new(0, Some(6)));
}

/// A definition calling itself twice on the rest of a count is walked
/// apart once for each step of the count, not once for each way down:
/// what each walk apart found is shared, not copied into every walk
/// that reaches it.
#[test]
fn reuses_duplicate_countdown_analysis() {
    use super::{Phase, Plan, Propagation, climb, walk};

    let program = counted_down(40, 1, |terms| {
        // 3 and 4 the rest's answer twice, 5 their sum.
        let first = terms.call(1, vec![2, 1], None);
        let second = terms.call(1, vec![2, 1], None);
        let sum = terms.call(2, vec![3, 4], Some(Operation::Add));
        let tail = terms.term(Kind::Copy(5));
        (vec![first, second, sum], tail)
    });
    // Forty is more than is walked apart: the joined walk answers.
    let solution = solve(&program);
    assert!(solution.result_bounds[0].is_some());
    let program = counted_down(16, 1, |terms| {
        let first = terms.call(1, vec![2, 1], None);
        let second = terms.call(1, vec![2, 1], None);
        let sum = terms.call(2, vec![3, 4], Some(Operation::Add));
        let tail = terms.term(Kind::Copy(5));
        (vec![first, second, sum], tail)
    });
    let solution = solve(&program);
    // One doubled sixteen times.
    assert_eq!(solution.result_bounds[0], Some(Bounds::at(1 << 16)));

    let plan = Plan::new(&program);
    let mut stored = Propagation::start(&program, &plan, program.terms);
    climb(&program, &plan, &mut stored).unwrap();
    stored.phase = Phase::Specializing;
    let mut passed = Vec::new();
    walk(
        &program,
        &plan,
        &stored,
        0,
        Some(&mut passed),
        &mut Scratch::default(),
    )
    .unwrap();
    // Three calls of two arguments for each step, and the first call's two.
    assert_eq!(passed.len(), 16 * 6 + 2);
}

/// A constant holding `value`, which may be no number at all.
fn holding(terms: &mut Terms, value: Bounds) -> Term {
    terms.term(Kind::Const {
        value,
        exact: None,
        stores: Box::default(),
        resets: Box::default(),
        record: None,
    })
}

/// A record of constructor zero around `number`, in slot zero.
fn record_of(terms: &mut Terms, number: Var) -> Term {
    terms.term(Kind::Build {
        ctor: 0,
        args: vec![number],
        slots: 0,
        built: Built::Tag(0),
    })
}

/// The arm of constructor zero, binding slot zero at site five.
fn reading_slot(tail: Term) -> Arm {
    let field = Field::Slot {
        slot: 0,
        tags: None,
    };
    Arm {
        ctor: 0,
        test: Test::Wrapper,
        fields: vec![FieldBinding {
            within: None,
            site: 5,
            field,
        }],
        body: Block {
            statements: Vec::new(),
            tail,
        },
    }
}

/// `main(record)`: builds a record around each of two numbers that can be
/// nothing, spelled differently, into the slot it then reads from the one
/// passed.
fn rebuilding_nothing() -> Numeric {
    let mut terms = Terms(0);
    // Values: 0 record, 1 and 2 nothing, 3 and 4 records, 5 the field.
    let capped = Bounds::new(9, Some(3));
    let records = vec![
        holding(&mut terms, capped),
        holding(&mut terms, Bounds::NOTHING),
        record_of(&mut terms, 1),
        record_of(&mut terms, 2),
    ];
    let read = reading_slot(terms.term(Kind::Copy(5)));
    let main = Block {
        statements: statements(records, 1),
        tail: terms.term(Kind::Match {
            on: 0,
            arms: vec![read],
            implications: MatchImplications::Ignore,
        }),
    };
    Numeric {
        functions: vec![Function {
            counts: vec![false],
            entry_inputs: Some(vec![Bounds::ANY]),
            evaluation: Evaluation::body(main),
        }],
        slots: 1,
        terms: terms.0,
        ..Numeric::default()
    }
}

/// One spelling of nothing stored over another is no growth, so the
/// definition that builds both into a slot it reads is not walked again.
#[test]
fn settles_slot_built_with_nothing_twice() {
    let program = rebuilding_nothing();
    let solution = solve(&program);
    assert!(solution.walks[0] <= 2, "{:?}", solution.walks);
}

/// Widening everything after a few walks, fewer than the climb takes,
/// settles, proving no more than widening only what grew often.
#[test]
fn widens_everything_past_its_walks() {
    let patient = solve(&climbing());
    assert!(patient.walks.iter().sum::<usize>() > 4);
    let hasty = solve_within(&climbing(), 4).expect("settles widened");
    assert!(proves_at_least(&patient, &hasty));
    let n = hasty.parameter_bounds[0]
        .clone()
        .expect("parameter bounds must be available")[0];
    assert_eq!((n.low, n.high), (0, Some(1000)));
}

#[test]
fn stops_when_out_of_walks() {
    assert_eq!(
        solve_within(&climbing(), 0).map(|solution| solution.walks),
        Err(NotSettled)
    );
}

/// `count(n, code)`, definition `at`: the code when `n` is zero, and else
/// the count of the rest with twice the code, which has no closed form. The
/// product is definition 3.
fn counter(terms: &mut Terms, at: usize) -> Function {
    // Values: 0 the count, 1 the code; the step arm binds 2 the rest,
    // then 3 two, 4 twice the code.
    let empty = terms.term(Kind::Copy(1));
    let two = terms.constant(2);
    let more = terms.call(3, vec![1, 3], Some(Operation::Mul));
    let again = terms.call(at, vec![2, 4], None);
    let body = Block {
        statements: Vec::new(),
        tail: terms.term(Kind::Match {
            on: 0,
            arms: vec![
                Arm {
                    ctor: 0,
                    test: Test::Empty,
                    fields: Vec::new(),
                    body: Block {
                        statements: Vec::new(),
                        tail: empty,
                    },
                },
                Arm {
                    ctor: 1,
                    test: Test::Step(0),
                    fields: vec![FieldBinding {
                        within: None,
                        site: 2,
                        field: Field::Rest,
                    }],
                    body: Block {
                        statements: statements(vec![two, more], 3),
                        tail: again,
                    },
                },
            ],
            implications: MatchImplications::Ignore,
        }),
    };
    Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::body(body),
    }
}

/// Four counts from sixteen, each with its own code, use up the walks apart,
/// in the last walk too. The count from three then answers the general count's
/// code, not eight, and the second counter is passed that.
#[test]
fn holds_calls_the_last_walk_joins() {
    let mut terms = Terms(0);
    // Values: 0 up to 2^40, 1 sixteen, 2 to 5 the codes from one, 6 to 9
    // their counts, 10 the count of 0, 11 three, 12 its count, 13 the
    // second count of that.
    let mut main = Vec::from([16, 1, 2, 3, 4].map(|number| terms.constant(number)));
    main.extend((2..6).map(|code| terms.call(1, vec![1, code], None)));
    main.push(terms.call(1, vec![0, 2], None));
    main.push(terms.constant(3));
    main.push(terms.call(1, vec![11, 2], None));
    let passed = terms.call(2, vec![12, 2], None);
    let tail = terms.term(Kind::Copy(13));
    let main = Block {
        statements: statements(main.into_iter().chain([passed]).collect(), 1),
        tail,
    };
    let first = counter(&mut terms, 1);
    let second = counter(&mut terms, 2);
    let program = Numeric {
        functions: vec![
            Function {
                counts: vec![true],
                entry_inputs: Some(vec![Bounds::new(0, Some(1 << 40))]),
                evaluation: Evaluation::body(main),
            },
            first,
            second,
            Function {
                counts: vec![true, true],
                entry_inputs: None,
                evaluation: Evaluation::Operation(Operation::Mul, ComparisonTags { yes: 1, no: 0 }),
            },
        ],
        terms: terms.0,
        ..Numeric::default()
    };
    let solution = solve(&program);
    let passed = solution.parameter_bounds[2]
        .clone()
        .expect("the second counter is called");
    assert!(Bounds::at(8).within(passed[0]), "{passed:?}");
}

/// A program with two like terms, one reached and one never reached.
struct MadeAndNever {
    program: Numeric,
    made: usize,
    never: usize,
}

/// `main()`: a count from three, walked apart, and a count from five passed
/// a code that holds nothing, which is never made.
fn counting_three_and_never_five() -> MadeAndNever {
    let mut terms = Terms(0);
    // Values: 0 three, 1 2^40, 2 five, 3 nothing, 4 and 5 the counts.
    let mut main = vec![
        terms.constant(3),
        terms.constant(1 << 40),
        terms.constant(5),
        holding(&mut terms, Bounds::NOTHING),
    ];
    let made = terms.call(1, vec![0, 1], None);
    let never = terms.call(1, vec![2, 3], None);
    let (made_at, never_at) = (made.expr, never.expr);
    main.extend([made, never]);
    let main = Block {
        statements: statements(main, 0),
        tail: terms.term(Kind::Copy(4)),
    };
    let first = counter(&mut terms, 1);
    let second = counter(&mut terms, 2);
    let add = Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Operation(Operation::Add, ComparisonTags { yes: 1, no: 0 }),
    };
    let main = Function {
        counts: Vec::new(),
        entry_inputs: Some(Vec::new()),
        evaluation: Evaluation::body(main),
    };
    MadeAndNever {
        program: Numeric {
            functions: vec![main, first, second, add],
            terms: terms.0,
            ..Numeric::default()
        },
        made: made_at,
        never: never_at,
    }
}

/// Only the call made records what it passes.
#[test]
fn records_no_arguments_of_a_call_never_made() {
    let MadeAndNever {
        program,
        made,
        never,
    } = counting_three_and_never_five();
    let solution = solve(&program);
    let held = solution.parameter_bounds[1]
        .clone()
        .expect("the count is called");
    assert_eq!(
        solution.arguments[made],
        [Bounds::at(3), Bounds::at(1 << 40)]
    );
    assert!(Bounds::at(3).within(held[0]), "{held:?}");
    assert_eq!(solution.arguments[never], []);
}

/// Whether every argument a call is recorded to pass is within what its
/// callee is said to be passed.
fn passes_what_is_held(program: &Numeric, solution: &Solution) -> bool {
    let mut held = true;
    for function in &program.functions {
        if let Evaluation::Body(body) = &function.evaluation {
            super::visit(body, &mut |term| {
                if let Kind::Call(Call { callee, .. }) = term.kind
                    && let Some(bounds) = &solution.parameter_bounds[callee]
                {
                    let passed = &solution.arguments[term.expr];
                    held &= passed
                        .iter()
                        .zip(bounds)
                        .all(|(&passed, &bounds)| passed.is_nothing() || passed.within(bounds));
                }
            });
        }
    }
    held
}

/// `reverse_all(lists, onto)`: each list of `lists` reversed onto `onto`
/// in turn, though no list was ever built into one, so each holds nothing.
/// Passed at most three lists and the empty list, with lists of at most a
/// hundred.
#[expect(
    clippy::too_many_lines,
    reason = "a numeric program written out by hand"
)]
fn reversing_lists_never_built() -> Numeric {
    let mut terms = Terms(0);
    // Values: 0 the lists, 1 onto; the step arm binds 2 the first list and
    // 3 the rest, then 4 the first reversed onto `onto`.
    let reversed = terms.term(Kind::Call(Call {
        callee: 2,
        args: vec![2, 1],
        recognition: CallRecognition {
            arithmetic: None,
            sequence: Some(SequenceOperation::ReverseOnto),
        },
        float: None,
        count: None,
        truncation: None,
        exit: CallExit::Returns,
    }));
    let again = terms.call(1, vec![3, 4], None);
    let empty = terms.term(Kind::Copy(1));
    let first = Field::Slot {
        slot: 0,
        tags: None,
    };
    let body = Block {
        statements: Vec::new(),
        tail: terms.term(Kind::Match {
            on: 0,
            arms: vec![
                Arm {
                    ctor: 0,
                    test: Test::Empty,
                    fields: Vec::new(),
                    body: Block {
                        statements: Vec::new(),
                        tail: empty,
                    },
                },
                Arm {
                    ctor: 1,
                    test: Test::Step(1),
                    fields: vec![
                        FieldBinding {
                            within: None,
                            site: 2,
                            field: first,
                        },
                        FieldBinding {
                            within: None,
                            site: 3,
                            field: Field::Rest,
                        },
                    ],
                    body: Block {
                        statements: statements(vec![reversed], 4),
                        tail: again,
                    },
                },
            ],
            implications: MatchImplications::Ignore,
        }),
    };
    // Values: 0 the lists, 1 zero.
    let start = vec![terms.constant(0)];
    let main = Block {
        statements: statements(start, 1),
        tail: terms.call(1, vec![0, 1], None),
    };
    let main = Function {
        counts: vec![true],
        entry_inputs: Some(vec![Bounds::new(0, Some(3))]),
        evaluation: Evaluation::body(main),
    };
    let reverse_all = Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::body(body),
    };
    let reverse_onto = Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Known(Bounds::ANY),
    };
    Numeric {
        functions: vec![main, reverse_all, reverse_onto],
        slots: 1,
        length: Some(Bounds::new(0, Some(100))),
        terms: terms.0,
        ..Numeric::default()
    }
}

/// A list reversed onto another is no longer than it where the first holds
/// nothing: that relates nothing, rather than the two lists as alike.
#[test]
fn relates_nothing_by_a_list_that_holds_nothing() {
    let program = reversing_lists_never_built();
    let solution = solve(&program);
    assert!(
        passes_what_is_held(&program, &solution),
        "{:?}",
        solution.parameter_bounds
    );
}

#[test]
fn counted_returns_follow_every_push() {
    let mut program = counting(16);
    let result = solve(&program);
    assert_eq!(result.result_bounds[0], Some(Bounds::new(0, Some(16))));
    let Evaluation::Body(body) = &mut program.functions[0].evaluation else {
        panic!("the counted function has a body");
    };
    let Kind::Match { arms, .. } = &mut body.tail.kind else {
        panic!("the counted function matches its count");
    };
    // The exit returns zero instead of the accumulator.
    arms[0].body.tail.kind = Kind::Const {
        value: Bounds::at(0),
        exact: Some(0),
        stores: Box::default(),
        resets: Box::default(),
        record: None,
    };
    assert_eq!(solve(&program).result_bounds[0], Some(Bounds::at(0)));
}

fn remainder_check(divisor: Bounds) -> Numeric {
    let mut terms = Terms(0);
    let modulo = terms.call(1, vec![0, 1], Some(Operation::Mod));
    let less_than = terms.call(LESS, vec![2, 1], Some(less()));
    let arithmetic = |op| Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Operation(op, ComparisonTags { yes: 1, no: 0 }),
    };
    Numeric {
        functions: vec![
            Function {
                counts: vec![true, true],
                entry_inputs: Some(vec![Bounds::ANY, divisor]),
                evaluation: Evaluation::body(Block {
                    statements: statements(vec![modulo], 2),
                    tail: less_than,
                }),
            },
            arithmetic(Operation::Mod),
            arithmetic(less()),
        ],
        terms: terms.0,
        ..Numeric::default()
    }
}

/// The comparison reads a copy of a copy. Both parameters must still
/// share a pack, and an order passed in either direction must reach it.
#[test]
fn carries_parameter_order_through_copies() {
    use crate::domain::{Constraint, INFINITE, Orders};

    let mut program = remainder_check(Bounds::ANY);
    let mut terms = Terms(0);
    program.functions[0].evaluation = Evaluation::body(Block {
        statements: statements(
            vec![terms.term(Kind::Copy(0)), terms.term(Kind::Copy(2))],
            2,
        ),
        tail: terms.call(LESS, vec![3, 1], Some(less())),
    });
    program.terms = terms.0;
    let plan = super::Plan::new(&program);
    let layout = &plan.layouts[0];
    assert!(layout.relates_parameters);
    let primitive = super::Propagation::entry(&program, &plan, LESS);
    assert!(primitive.relations.is_empty());
    for (x, y) in [(0, 1), (1, 0)] {
        let mut entry = super::Entry::new(2, layout);
        let mut orders = Orders::top(2);
        orders.assume(Constraint::difference(x, y, -1));
        let inputs = super::CallInputs {
            products: Vec::new(),
            records: vec![None; 2],
            relations: Some(orders),
            unknown: vec![false; 2],
            from_itself: false,
        };
        entry.merge_inputs(&[Bounds::ANY; 2], &inputs, None, None);
        let Some(super::InitialState::Reachable { state, .. }) = super::started(layout, &entry)
        else {
            panic!("either order is possible");
        };
        let slot = |param| layout.place(param).unwrap().slot;
        let pack = &state.packs[layout.place(x).unwrap().pack];
        assert_eq!(pack.get(slot(x), slot(y)), -1);
        assert_eq!(pack.get(slot(y), slot(x)), INFINITE);
    }
}

#[test]
fn the_remainder_is_below_a_positive_divisor() {
    let positive = remainder_check(Bounds::new(1, None));
    let possibly_zero = remainder_check(Bounds::ANY);
    let result = solve(&positive);
    assert_eq!(result.result_bounds[0], Some(Bounds::at(1)));
    let result = solve(&possibly_zero);
    assert_eq!(
        result.result_bounds[0],
        Some(Bounds::at(0).or(Bounds::at(1)))
    );
}

fn midpoint_comparison(terms: &mut Terms, site: Site) -> Block {
    let sum = terms.call(ADD, vec![0, 1], Some(Operation::Add));
    let two = terms.constant(2);
    let midpoint = terms.call(3, vec![3, 4], Some(Operation::Div));
    Block {
        statements: statements(vec![sum, two, midpoint], site),
        tail: terms.call(LESS, vec![5, 1], Some(less())),
    }
}

#[test]
fn midpoint_needs_ordered_endpoints() {
    let mut terms = Terms(0);
    let order = terms.call(LESS, vec![0, 1], Some(less()));
    let arms: Vec<_> = [0, 1]
        .into_iter()
        .map(|tag| Arm {
            ctor: tag,
            test: Test::Tag(u64::try_from(tag).unwrap()),
            fields: Vec::new(),
            body: midpoint_comparison(&mut terms, 3 + tag * 3),
        })
        .collect();
    let reversed = arms[0].body.tail.expr;
    let ordered = arms[1].body.tail.expr;
    let body = Block {
        statements: statements(vec![order], 2),
        tail: terms.term(Kind::Match {
            on: 2,
            arms,
            implications: MatchImplications::Ignore,
        }),
    };
    let mut program = remainder_check(Bounds::ANY);
    program.functions[0].evaluation = Evaluation::body(body);
    program.functions[1].evaluation =
        Evaluation::Operation(Operation::Add, ComparisonTags::default());
    program.functions.push(Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Operation(Operation::Div, ComparisonTags::default()),
    });
    program.terms = terms.0;
    let result = solve(&program);
    assert_eq!(result.terms[ordered], Bounds::at(1));
    assert_ne!(result.terms[reversed], Bounds::at(1));
}

fn external_field(terms: &mut Terms) -> Term {
    let field = terms.term(Kind::Copy(1));
    terms.term(Kind::Match {
        on: 0,
        arms: vec![Arm {
            ctor: 0,
            test: Test::Tag(0),
            fields: vec![FieldBinding {
                within: None,
                site: 1,
                field: Field::Slot {
                    slot: 0,
                    tags: None,
                },
            }],
            body: Block {
                statements: Vec::new(),
                tail: field,
            },
        }],
        implications: MatchImplications::Ignore,
    })
}

fn external_record(known: Option<Bounds>) -> Numeric {
    let mut terms = Terms(0);
    let call = terms.call(1, Vec::new(), None);
    let tail = external_field(&mut terms);
    Numeric {
        functions: vec![
            Function {
                counts: Vec::new(),
                entry_inputs: Some(Vec::new()),
                evaluation: Evaluation::body(Block {
                    statements: statements(vec![call], 0),
                    tail,
                }),
            },
            Function {
                counts: Vec::new(),
                entry_inputs: None,
                evaluation: Evaluation::Known(Bounds::at(0)),
            },
        ],
        outside: vec![crate::numeric::SlotBounds {
            slot: 0,
            bounds: Bounds::ANY,
        }],
        external_records: vec![
            None,
            known.map(|bounds| crate::numeric::ConstructorBounds {
                payload: None,
                ctor: 0,
                fields: vec![bounds],
            }),
        ],
        terms: terms.0,
        slots: 1,
        ..Numeric::default()
    }
}

#[test]
fn field_layout_agrees_with_recording_every_term() {
    for program in [
        rebuilding_nothing(),
        counting_three_and_never_five().program,
        external_record(Some(Bounds::at(42))),
        external_record(None),
    ] {
        let plan = super::Plan::build(&program, super::Purpose::Fields);
        let stored = super::climb_fields(&program, &plan, program.terms);
        let full = super::trusted(&program, &plan, stored);
        assert_eq!(solve_fields(&program), full.slots);
    }
}

#[test]
fn bounds_primitive_result_fields_from_the_contract() {
    let word = Bounds::new(0, Some(u64::MAX));
    for (contract, expected) in [(Some(word), word), (None, Bounds::ANY)] {
        let result = solve(&external_record(contract));
        assert_eq!(result.result_bounds[0], Some(expected));
    }
}

fn offset_example(amount: Option<u64>) -> Numeric {
    let mut terms = Terms(0);
    let offset = match amount {
        Some(amount) => terms.constant(amount),
        None => terms.term(Kind::Copy(1)),
    };
    let sum = terms.call(ADD, vec![0, 2], Some(Operation::Add));
    let five = terms.constant(5);
    let small = terms.call(LESS, vec![0, 4], Some(less()));
    let ten = terms.constant(10);
    let subtraction = terms.call(3, vec![3, 6], Some(Operation::Monus));
    let tail = terms.term(Kind::Match {
        on: 5,
        arms: vec![Arm {
            ctor: 1,
            test: Test::Tag(1),
            fields: Vec::new(),
            body: Block {
                statements: statements(vec![ten], 6),
                tail: subtraction,
            },
        }],
        implications: MatchImplications::Ignore,
    });
    let mut program = remainder_check(Bounds::ANY);
    program.functions[0].evaluation = Evaluation::body(Block {
        statements: statements(vec![offset, sum, five, small], 2),
        tail,
    });
    program.functions[1].evaluation =
        Evaluation::Operation(Operation::Add, ComparisonTags::default());
    program.functions.push(Function {
        counts: vec![true; 2],
        entry_inputs: None,
        evaluation: Evaluation::Operation(Operation::Monus, ComparisonTags::default()),
    });
    program.terms = terms.0;
    program
}

#[test]
fn guarded_source_bounds_an_earlier_shift_by_a_constant() {
    let bounded = solve(&offset_example(Some(20)));
    assert_eq!(bounded.result_bounds[0], Some(Bounds::new(10, Some(14))));
    let variable = solve(&offset_example(None));
    assert_eq!(variable.result_bounds[0], Some(Bounds::ANY));
}

#[test]
fn only_lists_inherit_the_target_length_limit() {
    let (mut program, nat, _, list) = crate::tests::types();
    program.declare("list", &[nat, list], list);
    program.declare("count", &[], nat);
    let mut numeric = Numeric {
        length: Some(Bounds::new(0, Some(255))),
        ..Numeric::default()
    };
    numeric.limit_sequences(&program);
    assert_eq!(numeric.sequence_params, [(0, 1)]);
    assert_eq!(numeric.result_length_limits, [Some(255), None]);
}

fn choose(terms: &mut Terms, on: Var, tails: [Term; 3]) -> Term {
    let arms = tails
        .into_iter()
        .enumerate()
        .map(|(ctor, tail)| Arm {
            ctor,
            test: Test::Tag(u64::try_from(ctor).unwrap()),
            fields: Vec::new(),
            body: Block {
                statements: Vec::new(),
                tail,
            },
        })
        .collect();
    terms.term(Kind::Match {
        on,
        arms,
        implications: MatchImplications::Ignore,
    })
}

/// A match used as a binding must restore the input for the following match.
/// The two reachable returns refine it differently, even in nested arms.
#[test]
fn only_returning_arms_can_discard_their_state() {
    let mut terms = Terms(0);
    let copies = std::array::from_fn(|_| terms.term(Kind::Copy(1)));
    let binding = choose(&mut terms, 1, copies);
    let answers = [5, 99, 100].map(|value| terms.constant(value));
    let nested = choose(&mut terms, 1, answers);
    let tails = [nested, terms.constant(7), terms.constant(101)];
    let tail = choose(&mut terms, 1, tails);
    let bit = Bounds::new(0, Some(1));
    let mut program = remainder_check(bit);
    let matched = tail.expr;
    program.functions[0].evaluation = Evaluation::body(Block {
        statements: statements(vec![binding], 2),
        tail,
    });
    program.terms = terms.0;

    let result = solve(&program);
    assert_eq!(result.matched[matched], bit);
    assert_eq!(result.terms[matched], Bounds::new(5, Some(7)));
}

#[test]
fn sibling_arms_reuse_released_pack_slots() {
    use crate::packs::{Layout, PackPosition};
    let mut layout = Layout::default();
    layout.sizes.push(2);
    let mut scope = super::Scope::new(&layout, 0);
    let place = |slot| Some(PackPosition { pack: 0, slot });
    scope.push(place(0));
    scope.push(place(1));
    scope.truncate(1);
    assert_eq!(scope.members(0), [0]);
    scope.push(None);
    scope.push(place(1));
    assert_eq!(scope.members(0), [0, 2]);
    assert_eq!(scope.place(2), place(1));
}

#[test]
fn final_arguments_follow_the_inputs_of_the_walk() {
    use super::{LastWalk, Phase, Plan, Propagation, record_arguments, walk_narrowing};

    let program = remainder_check(Bounds::at(5));
    let plan = Plan::new(&program);
    let mut stored = Propagation::start(&program, &plan, program.terms);
    stored.phase = Phase::Narrowing;
    walk_narrowing(&program, &plan, &stored, 0, &mut Scratch::default()).unwrap();
    stored.phase = Phase::Specializing;
    let cached = plan.final_walk(0, &stored, LastWalk::Checked).unwrap();
    let mut arguments = vec![Vec::new(); program.terms];
    record_arguments(&mut arguments, &cached.arguments);
    assert_eq!(arguments[0], [Bounds::ANY, Bounds::at(5)]);
    assert!(plan.final_walk(0, &stored, LastWalk::Trusted).is_none());

    // No recursive call reads this definition's own result.
    stored.results[0] = Some(Bounds::at(1));
    assert!(plan.final_walk(0, &stored, LastWalk::Checked).is_some());
    stored.results[0] = None;
    stored.entries[0].values[1] = Some(Bounds::at(7));
    assert!(plan.final_walk(0, &stored, LastWalk::Checked).is_none());
}

#[test]
fn cached_walk_depends_only_on_fields_read_from_the_global_store() {
    use super::{Phase, Plan, Propagation, walk_narrowing};

    for contract in [None, Some(Bounds::at(42))] {
        let program = external_record(contract);
        let plan = Plan::new(&program);
        let mut stored = Propagation::start(&program, &plan, program.terms);
        stored.phase = Phase::Narrowing;
        stored.results[1] = Some(Bounds::at(0));
        let first = walk_narrowing(&program, &plan, &stored, 0, &mut Scratch::default()).unwrap();
        assert_eq!(first.result.computed, contract.unwrap_or(Bounds::ANY));
        stored.fields[0] = Some(Bounds::at(7));
        assert_eq!(plan.last_walk(0, &stored).is_some(), contract.is_some());
        let next = walk_narrowing(&program, &plan, &stored, 0, &mut Scratch::default()).unwrap();
        assert_eq!(next.result.computed, contract.unwrap_or(Bounds::at(7)));
        stored.results[1] = None;
        assert!(plan.last_walk(0, &stored).is_none());
    }
}

#[test]
fn final_walk_rechecks_calls_that_can_specialize() {
    use super::{LastWalk, Phase, Plan, Propagation, walk_narrowing};

    let program = counting_three_and_never_five().program;
    let plan = Plan::new(&program);
    let mut stored = Propagation::start(&program, &plan, program.terms);
    stored.phase = Phase::Narrowing;
    let first = walk_narrowing(&program, &plan, &stored, 0, &mut Scratch::default()).unwrap();
    assert!(first.result.found.can_specialize);
    assert!(plan.final_walk(0, &stored, LastWalk::Checked).is_none());

    // A small general result rules out the first specialization.
    stored.results[1] = Some(Bounds::at(1));
    let last = walk_narrowing(&program, &plan, &stored, 0, &mut Scratch::default()).unwrap();
    assert!(!last.result.found.can_specialize);
    assert!(!last.arguments.is_empty());
    assert!(plan.final_walk(0, &stored, LastWalk::Checked).is_some());
}

#[test]
fn an_omitted_record_still_widens_a_known_constructor() {
    use super::{CallInputs, Entry, Record, Shape};
    use crate::packs::Layout;
    use std::rc::Rc;

    let mut entry = Entry::new(3, &Layout::default());
    let known = Rc::new(Record::of(0, vec![Bounds::at(2)]));
    let values = [Bounds::at(3), Bounds::at(2), Bounds::NOTHING];
    let mut inputs = CallInputs {
        products: Vec::new(),
        records: vec![None, Some(Rc::clone(&known))],
        relations: None,
        unknown: Vec::new(),
        from_itself: false,
    };
    assert!(entry.merge_inputs(&values, &inputs, None, None));
    assert_eq!(
        entry.records,
        [Shape::Unknown, Shape::Seen(known), Shape::Unseen]
    );
    assert!(!entry.merge_inputs(&values, &inputs, None, None));
    inputs.records.clear();
    assert!(entry.merge_inputs(&values, &inputs, None, None));
    assert_eq!(entry.records[1], Shape::Unknown);
}

#[test]
fn narrowing_discards_old_inputs_when_reusing_a_buffer() {
    use super::{Phase, Plan, Propagation, climb, narrowed};

    for program in [
        counting_three_and_never_five().program,
        external_record(Some(Bounds::at(42))),
        reversing_lists_never_built(),
    ] {
        let plan = Plan::new(&program);
        let mut stored = Propagation::start(&program, &plan, program.terms);
        climb(&program, &plan, &mut stored).unwrap();
        stored.phase = Phase::Narrowing;
        let mut spare = stored.clone();
        spare.fields.fill(None);
        for entry in &mut spare.entries {
            entry.values.fill(Some(Bounds::ANY));
        }
        let fresh = narrowed(&program, &plan, &stored, None);
        assert!(fresh == narrowed(&program, &plan, &stored, Some(spare)));
    }
}

#[test]
fn narrowing_propagates_calls_without_scheduling_another_walk() {
    use super::{Phase, Plan, Propagation, walk_narrowing};

    let program = remainder_check(Bounds::at(5));
    let plan = Plan::new(&program);
    let mut stored = Propagation::start(&program, &plan, program.terms);
    stored.phase = Phase::Narrowing;
    let before = stored.grown.clone();
    let last = walk_narrowing(&program, &plan, &stored, 0, &mut Scratch::default()).unwrap();
    stored.learn(&plan, &last.result.found, |_| {
        panic!("narrowing queued a walk")
    });
    assert_eq!(stored.entries[1].values[1], Some(Bounds::at(5)));
    assert!(stored.grown == before);
}

#[test]
fn failed_checks_leave_the_bounds_for_climbing_again() {
    use super::{LastWalk, Phase, Plan, Propagation, finished};

    let program = remainder_check(Bounds::at(5));
    let plan = Plan::new(&program);
    let mut stored = Propagation::start(&program, &plan, program.terms);
    stored.phase = Phase::Narrowing;
    let before = stored.clone();
    assert!(finished(&program, &plan, &mut stored, LastWalk::Checked).is_none());
    assert!(stored == before);
}

#[test]
fn narrowing_reuses_a_settled_walk_with_its_arguments() {
    use super::{Phase, Plan, Propagation, climb, walk_narrowing};
    use std::rc::Rc;

    let program = remainder_check(Bounds::at(5));
    let plan = Plan::new(&program);
    let mut stored = Propagation::start(&program, &plan, program.terms);
    climb(&program, &plan, &mut stored).unwrap();
    stored.phase = Phase::Narrowing;
    let cached = plan.last_walk(0, &stored).unwrap();
    assert!(!cached.arguments.is_empty());
    let next = walk_narrowing(&program, &plan, &stored, 0, &mut Scratch::default()).unwrap();
    assert!(Rc::ptr_eq(&cached, &next));
    stored.entries[0].values[1] = Some(Bounds::at(7));
    assert!(plan.last_walk(0, &stored).is_none());
}

#[test]
fn narrowing_revisits_unreached_sequence_operands() {
    use super::{Phase, Plan, Propagation, climb, walk_narrowing};

    let program = reversing_lists_never_built();
    let plan = Plan::new(&program);
    let mut stored = Propagation::start(&program, &plan, program.terms);
    climb(&program, &plan, &mut stored).unwrap();
    stored.phase = Phase::Narrowing;
    assert!(plan.last_walk(1, &stored).is_none());
    assert!(walk_narrowing(&program, &plan, &stored, 1, &mut Scratch::default()).is_some());
}

#[test]
fn a_list_limits_the_walk_even_when_the_caller_lost_its_length() {
    let mut program = counting(1000);
    program.length = Some(Bounds::new(0, Some(255)));
    let most = |program: &Numeric| solve(program).parameter_bounds[0].as_ref().unwrap()[1].high;
    assert_eq!(most(&program), Some(1000));
    program.sequence_params.push((0, 0));
    assert_eq!(most(&program), Some(255));
    program.functions[0].entry_inputs.as_mut().unwrap()[0] = Bounds::ANY;
    assert_eq!(most(&program), Some(255));
}

/// A number passed the same way has no such limit.
#[test]
fn a_list_passed_with_no_known_length_fits_in_memory() {
    let mut program = counting(1000);
    program.length = Some(Bounds::new(0, Some(255)));
    program.functions[0].entry_inputs.as_mut().unwrap()[0] = Bounds::ANY;
    let longest = |program: &Numeric| solve(program).parameter_bounds[0].as_ref().unwrap()[0].high;
    assert_eq!(longest(&program), None);
    program.sequence_params.push((0, 0));
    assert_eq!(longest(&program), Some(255));
}

#[test]
fn multiplying_a_quotient_back_is_bounded_by_the_dividend() {
    for (args, high) in [
        (vec![2, 1], Some(100)),
        (vec![1, 2], Some(100)),
        (vec![2, 0], Some(10000)),
    ] {
        let mut terms = Terms(0);
        let quotient = terms.call(1, vec![0, 1], Some(Operation::Div));
        let product = terms.call(2, args, Some(Operation::Mul));
        let mut program = remainder_check(Bounds::ANY);
        program.functions[0].entry_inputs = Some(vec![Bounds::new(0, Some(100)), Bounds::ANY]);
        program.functions[0].evaluation = Evaluation::body(Block {
            statements: statements(vec![quotient, product], 2),
            tail: terms.term(Kind::Copy(3)),
        });
        program.functions[1].evaluation =
            Evaluation::Operation(Operation::Div, ComparisonTags::default());
        program.functions[2].evaluation =
            Evaluation::Operation(Operation::Mul, ComparisonTags::default());
        program.terms = terms.0;
        assert_eq!(solve(&program).result_bounds[0].unwrap().high, high);
    }
}

/// x * (x % (d % 256)) / d, with x a full word.
fn scaled_remainder(denominator: Bounds) -> Bounds {
    let mut terms = Terms(0);
    let width = terms.constant(256);
    let divisor = terms.call(1, vec![1, 2], Some(Operation::Mod));
    let remainder = terms.call(1, vec![0, 3], Some(Operation::Mod));
    let product = terms.call(2, vec![4, 0], Some(Operation::Mul));
    let quotient = terms.call(3, vec![5, 1], Some(Operation::Div));
    let mut program = remainder_check(denominator);
    let word = Bounds::new(0, Some(u64::MAX));
    program.functions[0].entry_inputs = Some(vec![word, denominator]);
    program.functions[0].evaluation = Evaluation::body(Block {
        statements: statements(vec![width, divisor, remainder, product, quotient], 2),
        tail: terms.term(Kind::Copy(6)),
    });
    program.functions[2].evaluation =
        Evaluation::Operation(Operation::Mul, ComparisonTags::default());
    program.functions.push(Function {
        counts: vec![true, true],
        entry_inputs: None,
        evaluation: Evaluation::Operation(Operation::Div, ComparisonTags::default()),
    });
    program.terms = terms.0;
    solve(&program).result_bounds[0].unwrap()
}

#[test]
fn scaling_by_a_remainder_needs_the_same_divisor() {
    let small = Bounds::new(0, Some(255));
    assert_eq!(scaled_remainder(small).high, Some(u64::MAX));
    // When d wraps to zero, x % 0 gives x, so the product may
    // still be wider than one word after division by d.
    assert_eq!(scaled_remainder(Bounds::at(256)).high, None);
}

#[test]
fn one_unproved_caller_keeps_the_replacement_check() {
    let proved = super::RecordedBounds::Check {
        expr: 0,
        omitted: Some(super::Check::Replacement),
    };
    let unknown = super::RecordedBounds::Check {
        expr: 0,
        omitted: None,
    };
    for records in [[proved, unknown], [unknown, proved]] {
        let mut proofs = [super::Proof::default()];
        super::record(&mut [], &mut [], &mut proofs, &records);
        assert_eq!(proofs[0].omitted, None);
    }
}

#[test]
fn guard_arguments_come_only_from_selected_callers_after_convergence() {
    let MadeAndNever {
        program,
        made,
        never,
    } = counting_three_and_never_five();
    let calls = super::solve_calls(&program, &[0]);
    assert_eq!(calls[made], [Bounds::at(3), Bounds::at(1 << 40)]);
    assert!(calls[never].is_empty());
    assert_eq!(calls.iter().filter(|a| !a.is_empty()).count(), 1);

    // Recording only the recursive caller still sees the arguments
    // propagated from the entry.
    let plan = super::Plan::build(&program, super::Purpose::Fields);
    let stored = super::climb_fields(&program, &plan, program.terms);
    let full = super::trusted(&program, &plan, stored);
    let recursive = super::solve_calls(&program, &[1]);
    assert!(recursive[made].is_empty());
    assert!(recursive.iter().any(|args| !args.is_empty()));
    for (args, expected) in recursive.iter().zip(&full.arguments) {
        assert!(args.is_empty() || args == expected);
    }
}

#[test]
fn joins_nested_fields_only_for_matching_constructors() {
    use super::state::{Record, Shape};
    use std::rc::Rc;
    let wrapped = |ctor, n| {
        let mut outer = Record::of(0, vec![Bounds::at(0)]);
        outer.set_payload(Record::of(ctor, vec![Bounds::at(n)]).unary());
        Rc::new(outer)
    };
    let mut shape = Shape::default();
    shape.take(Some(&wrapped(1, 0)), None);
    shape.take(Some(&wrapped(1, 15)), None);
    let inner = shape.record().unwrap().payload(0).unwrap();
    assert_eq!(inner.fields(1).unwrap(), &[Bounds::new(0, Some(15))]);
    shape.take(Some(&wrapped(2, 99)), None);
    assert!(shape.record().unwrap().payload(0).is_none());
}

#[test]
fn appending_walks_preserves_arguments_and_recursive_calls() {
    use super::{CallInputs, Calls};

    let mut calls = Calls::default();
    calls.push(0, 0, CallInputs::default());
    calls.values.push(Bounds::at(1));
    calls.push(
        1,
        1,
        CallInputs {
            from_itself: true,
            ..CallInputs::default()
        },
    );
    calls.values.extend([Bounds::at(2), Bounds::at(3)]);
    calls.push(2, 2, CallInputs::default());
    let mut joined = calls.clone();
    joined.append(&calls);
    let mut read = joined.iter();
    for _ in 0..2 {
        assert!(matches!(read.next(), Some((0, [], None))));
        let (1, [one], Some(extra)) = read.next().unwrap() else {
            panic!()
        };
        assert_eq!(*one, Bounds::at(1));
        assert!(extra.from_itself);
        let (2, pair, None) = read.next().unwrap() else {
            panic!()
        };
        assert_eq!(pair, [Bounds::at(2), Bounds::at(3)]);
    }
    assert!(read.next().is_none());
}
