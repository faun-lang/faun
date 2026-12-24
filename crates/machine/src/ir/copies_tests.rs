use super::copies::{agreed_fields, read_copies};
use super::test_support::returned;
use super::{
    Binary, BufferPosition, BufferSlice, Builder, Class, Exit, Holds, ListForm, Op, Program,
    Relation, ShapeId, TypeId, ValueId, validate,
};

/// How many sums in `p` read the constant `number`.
fn sums_reading(p: &Program, number: u64) -> usize {
    let reads = |value| p.constant_value(value) == Some(number);
    p.ops
        .iter()
        .filter(|op| {
            matches!(op, Op::Binary { op: Binary::Add, left, right }
                if reads(*left) || reads(*right))
        })
        .count()
}

/// `p` with what is always one constant read as it, which answers the same.
fn reading_constants(p: &Program) -> Program {
    let rewritten = read_copies(p.clone());
    validate(&rewritten).unwrap();
    assert_eq!(
        returned(&rewritten, rewritten.entry()),
        returned(p, p.entry())
    );
    rewritten
}

/// Three rounds, each adding a parameter that starts as 7: the first round
/// passes 7 on and the second `last`.
fn adding_a_parameter(last: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let seven = b.constant(Class::Word, 7);
        let result = b.loop_(&[zero, seven, zero], &[Class::Word], |b, now| {
            let [count, passed, sum] = [now[0], now[1], now[2]];
            let sum = b.binary(Binary::Add, sum, passed);
            let two = b.constant(Class::Word, 2);
            let done = b.compare(Relation::Equal, count, two);
            b.exit_if(done, |b| b.break_(&[sum]));
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, count, one);
            let first = b.compare(Relation::Equal, count, zero);
            b.exit_if(first, |b| {
                let seven = b.constant(Class::Word, 7);
                b.continue_(&[next, seven, sum]);
            });
            let last = b.constant(Class::Word, last);
            b.continue_(&[next, last, sum]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn reads_a_loop_parameter_every_round_passes_one_constant() {
    for (last, constant) in [(7, 1), (8, 0)] {
        let rewritten = reading_constants(&adding_a_parameter(last));
        assert_eq!(sums_reading(&rewritten, 7), constant, "{last}");
    }
}

/// Two rounds, each adding what an inner loop returns: 7 where its test
/// holds, and `other` or 7 where it does not.
fn adding_inner_results(other: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[zero, zero], &[Class::Word], |b, now| {
            let [count, sum] = [now[0], now[1]];
            let two = b.constant(Class::Word, 2);
            let done = b.compare(Relation::Equal, count, two);
            b.exit_if(done, |b| b.break_(&[sum]));
            let inner = b.loop_(&[count], &[Class::Word], |b, state| {
                let test = b.compare(Relation::Equal, state[0], zero);
                let chosen = b.if_(
                    test,
                    &[Class::Word],
                    |b| {
                        let seven = b.constant(Class::Word, 7);
                        b.yield_(&[seven]);
                    },
                    |b| {
                        let other = b.constant(Class::Word, other);
                        b.yield_(&[other]);
                    },
                );
                b.break_(&chosen);
            })[0];
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, count, one);
            let sum = b.binary(Binary::Add, sum, inner);
            b.continue_(&[next, sum]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn reads_a_result_that_is_one_constant_every_way() {
    for (other, constant) in [(7, 1), (8, 0)] {
        let rewritten = reading_constants(&adding_inner_results(other));
        assert_eq!(sums_reading(&rewritten, 7), constant, "{other}");
    }
}

/// `walk(count, start)` adds `start` to what it answers for one less, and
/// answers `start` beside the sum. It calls itself with the `start` it was
/// answered, and `main` calls it with 7 and then with `second`.
fn walking(second: u64) -> Program {
    let words = [Class::Word; 2];
    let (mut p, main) = Program::new("main");
    let walk = p.declare("walk", &words, &words);
    p.define(walk, |b, args| {
        let [count, start] = [args[0], args[1]];
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, count, zero);
        b.exit_if(done, |b| b.ret(&[start, zero]));
        let one = b.constant(Class::Word, 1);
        let less = b.binary(Binary::Sub, count, one);
        let rest = b.call(walk, &[less, start]);
        let sum = b.binary(Binary::Add, rest[1], rest[0]);
        b.ret(&[rest[0], sum]);
    });
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let sums = [7, second].map(|start| {
            let start = b.constant(Class::Word, start);
            b.call(walk, &[three, start])[1]
        });
        let both = b.binary(Binary::Add, sums[0], sums[1]);
        b.ret(&[both]);
    });
    p
}

#[test]
fn follows_a_constant_through_a_function_that_calls_itself() {
    for (second, constant) in [(7, 1), (8, 0)] {
        let rewritten = reading_constants(&walking(second));
        assert_eq!(sums_reading(&rewritten, 7), constant, "{second}");
    }
}

/// A call would otherwise carry the constant, in a block in its caller's
/// frame where it carries more than the registers hold.
#[test]
fn a_parameter_that_is_one_constant_is_not_passed() {
    for (second, passed) in [(7, 1), (8, 2)] {
        let source = walking(second);
        let settled = read_copies(source.clone());
        validate(&settled).unwrap();
        assert_eq!(
            returned(&settled, settled.entry()),
            returned(&source, source.entry())
        );
        let walk = &settled.functions[super::FunctionId::at(1)];
        assert_eq!(settled.signature(walk.params).len(), passed, "{second}");
    }
}

/// Lists of rows, each row held as its buffer, where it starts and how many
/// words it has.
struct Rows {
    row: TypeId,
    words: ShapeId,
    held: ShapeId,
}

impl Rows {
    /// A list of type `ty` holding one row, which starts at `start`.
    fn holding(&self, b: &mut Builder<'_>, ty: TypeId, start: u64) -> [ValueId; 2] {
        let [zero, two, start] = [0, 2, start].map(|number| b.constant(Class::Word, number));
        let row = b.buffer_repeat(self.row, two, &[two], self.words);
        let none = b.buffer_empty(ty, self.held);
        b.buffer_append(
            BufferSlice::new(none, zero, zero),
            self.held,
            &[row, start, two],
        )
    }

    /// Where the first row of `list` starts.
    fn first_start(&self, b: &mut Builder<'_>, [buffer, start]: [ValueId; 2]) -> ValueId {
        b.buffer_field(
            Class::Word,
            self.held,
            BufferPosition::new(buffer, start),
            1,
        )
    }
}

/// What is known of the one value `main` answers, which `build` makes given
/// two types of lists of rows and a type for either.
fn known_of(build: impl Fn(&mut Builder<'_>, &Rows, [TypeId; 3]) -> ValueId) -> Option<u64> {
    let (mut p, main) = Program::new("main");
    let [row, rows, others] = ["Row", "Rows", "Others"]
        .map(|name| p.declare_type(name, Holds::Elements(ListForm::Slice)));
    let either = p.declare_slot(&[rows, others]);
    let mut answered = None;
    p.define(main, |b, _| {
        let lists = Rows {
            row,
            words: b.shape(&[Class::Word]),
            held: b.shape(&[Class::Buffer(row), Class::Word, Class::Word]),
        };
        let answer = build(b, &lists, [rows, others, either]);
        answered = Some(answer);
        b.ret(&[answer]);
    });
    validate(&p).unwrap();
    agreed_fields(&p)[answered.unwrap().index()]
}

#[test]
fn reads_where_a_held_list_starts_as_what_every_write_gives() {
    for (second, known) in [(0, Some(0)), (1, None)] {
        let start = known_of(|b, lists, [rows, ..]| {
            let first = lists.holding(b, rows, 0);
            lists.holding(b, rows, second);
            lists.first_start(b, first)
        });
        assert_eq!(start, known, "{second}");
    }
}

/// The two are held in elements of one shape.
#[test]
fn a_list_of_another_type_says_nothing_of_a_held_list() {
    let start = known_of(|b, lists, [rows, others, _]| {
        let first = lists.holding(b, rows, 0);
        lists.holding(b, others, 1);
        lists.first_start(b, first)
    });
    assert_eq!(start, Some(0));
}

#[test]
fn a_list_of_either_type_holds_what_was_written_to_both() {
    for (second, known) in [(0, Some(0)), (1, None)] {
        let start = known_of(|b, lists, [rows, others, either]| {
            let zero = b.constant(Class::Word, 0);
            let one = b.constant(Class::Word, 1);
            let chosen = b.if_(
                one,
                &[Class::Buffer(either), Class::Word],
                |b| {
                    let list = lists.holding(b, rows, 0);
                    b.yield_(&list);
                },
                |b| {
                    let list = lists.holding(b, others, second);
                    b.yield_(&list);
                },
            );
            lists.first_start(b, [chosen[0], zero])
        });
        assert_eq!(start, known, "{second}");
    }
}

/// A row appended to starts where it did, or at zero in a copy, and one
/// pushed to starts wherever there was room.
#[test]
fn a_held_list_grown_at_its_end_still_starts_at_zero() {
    for (at_end, known) in [(true, Some(0)), (false, None)] {
        let start = known_of(|b, lists, [rows, ..]| {
            let [zero, two] = [0, 2].map(|number| b.constant(Class::Word, number));
            let row = b.buffer_repeat(lists.row, two, &[two], lists.words);
            let row = BufferSlice::new(row, zero, two);
            let [row, start] = if at_end {
                b.buffer_append(row, lists.words, &[two])
            } else {
                b.buffer_push(row, lists.words, &[two])
            };
            let three = b.constant(Class::Word, 3);
            let none = BufferSlice::new(b.buffer_empty(rows, lists.held), zero, zero);
            let list = b.buffer_append(none, lists.held, &[row, start, three]);
            lists.first_start(b, list)
        });
        assert_eq!(start, known, "{at_end}");
    }
}

/// How many parameters each loop of the entry carries, outermost first.
fn carried(p: &Program) -> Vec<usize> {
    let entry = p.function(p.entry()).body().unwrap();
    p.every(entry)
        .filter_map(|op| match *op {
            Op::Loop { initial, .. } => Some(initial.len()),
            _ => None,
        })
        .collect()
}

/// Rounds of an outer loop, each summing a step `k` five times in an inner
/// loop: both hand `k` on as it came, and the outer hands the inner its own
/// `k`, so once the inner's goes the outer's can.
fn nested() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let k = b.constant(Class::Word, 7);
        let result = b.loop_(&[zero, zero, k], &[Class::Word], |b, outer| {
            let (round, total, k) = (outer[0], outer[1], outer[2]);
            let three = b.constant(Class::Word, 3);
            let done = b.compare(Relation::Equal, round, three);
            b.exit_if(done, |b| b.break_(&[total]));
            let summed = b.loop_(&[zero, total, k], &[Class::Word], |b, inner| {
                let (count, sum, k) = (inner[0], inner[1], inner[2]);
                let five = b.constant(Class::Word, 5);
                let done = b.compare(Relation::Equal, count, five);
                b.exit_if(done, |b| b.break_(&[sum]));
                let one = b.constant(Class::Word, 1);
                let next = b.binary(Binary::Add, count, one);
                let sum = b.binary(Binary::Add, sum, k);
                b.continue_(&[next, sum, k]);
            });
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, round, one);
            b.continue_(&[next, summed[0], k]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn reads_invariant_loop_state_from_entry() {
    let source = nested();
    validate(&source).unwrap();
    assert_eq!(carried(&source), [3, 3]);
    let value = read_copies(source.clone());
    validate(&value).unwrap();
    assert_eq!(carried(&value), [2, 2]);
    assert_eq!(returned(&value, value.entry()), [105u8.into()]);
}

/// A start that is nought until the second round of a loop makes it one, and
/// that a loop within only hands itself.
fn started_within() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let counted = |b: &mut Builder<'_>, count: ValueId, state: ValueId| {
            let three = b.constant(Class::Word, 3);
            let done = b.compare(Relation::Equal, count, three);
            b.exit_if(done, |b| b.break_(&[state]));
            b.binary(Binary::Add, count, one)
        };
        let result = b.loop_(&[zero, zero], &[Class::Word], |b, outer| {
            let next = counted(b, outer[0], outer[1]);
            let second = b.compare(Relation::Equal, outer[0], one);
            let start = b.if_(
                second,
                &[Class::Word],
                |b| b.yield_(&[one]),
                |b| b.yield_(&[outer[1]]),
            );
            let handed_on = b.loop_(&[zero, start[0]], &[Class::Word], |b, inner| {
                let next = counted(b, inner[0], inner[1]);
                b.continue_(&[next, inner[1]]);
            });
            b.continue_(&[next, handed_on[0]]);
        });
        b.ret(&result);
    });
    validate(&p).unwrap();
    p
}

/// The start seems to be nought at first, and nought to reach the round
/// after, before it is found to vary.
#[test]
fn reads_what_a_loop_hands_itself_though_its_start_varies() {
    let source = started_within();
    let value = read_copies(source.clone());
    validate(&value).unwrap();
    let mut carries = carried(&value);
    carries.sort_unstable();
    assert_eq!(carries, [1, 2]);
    for p in [source, value] {
        assert_eq!(returned(&p, p.entry()), [1u8.into()]);
    }
}

/// A loop appending to a list until it has three words, which the last
/// round hands on out of a branch.
fn growing(bound: bool) -> Program {
    let (mut p, main) = Program::new("main");
    if bound {
        p.bind_layout(super::Layout { word_bits: 64 }).unwrap();
    }
    let ty = p.declare_type("Words", Holds::Elements(ListForm::Slice));
    p.define(main, |b, _| {
        let words = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(ty, words);
        let list = b.loop_(&[zero, empty], &[Class::Buffer(ty)], |b, now| {
            let [length, buffer] = [now[0], now[1]];
            let three = b.constant(Class::Word, 3);
            let done = b.compare(Relation::Equal, length, three);
            let last = b.if_(
                done,
                &[Class::Buffer(ty)],
                |b| b.yield_(&[buffer]),
                |b| {
                    let list = BufferSlice::new(buffer, zero, length);
                    let [grown, _] = b.buffer_append(list, words, &[length]);
                    let one = b.constant(Class::Word, 1);
                    let length = b.binary(Binary::Add, length, one);
                    b.continue_(&[length, grown]);
                },
            );
            b.break_(&last);
        });
        let last = b.buffer_field(Class::Word, words, BufferPosition::new(list[0], zero), 0);
        b.ret(&[last]);
    });
    validate(&p).unwrap();
    p
}

/// A walk whose every round chooses between its own list and itself.
fn choosing() -> Program {
    let (mut p, main) = Program::new("main");
    let ty = p.declare_type("Words", Holds::Elements(ListForm::Slice));
    p.define(main, |b, _| {
        let words = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(ty, words);
        let nothing = BufferSlice::new(empty, zero, zero);
        let [list, _] = b.buffer_append(nothing, words, &[zero]);
        let sum = b.loop_(&[zero, list], &[Class::Word], |b, now| {
            let [length, list] = [now[0], now[1]];
            let three = b.constant(Class::Word, 3);
            let less = b.compare(Relation::Less, length, three);
            let chosen = b.if_(
                less,
                &[Class::Buffer(ty)],
                |b| b.yield_(&[list]),
                |b| b.yield_(&[list]),
            )[0];
            let read = b.buffer_field(Class::Word, words, BufferPosition::new(chosen, zero), 0);
            b.if_(
                less,
                &[],
                |b| {
                    let one = b.constant(Class::Word, 1);
                    let length = b.binary(Binary::Add, length, one);
                    b.continue_(&[length, chosen]);
                },
                |b| b.yield_(&[]),
            );
            b.break_(&[read]);
        });
        b.ret(&[sum[0]]);
    });
    validate(&p).unwrap();
    p
}

/// Read from before the loop, it would be claimed again for each round.
#[test]
fn a_round_hands_on_the_list_it_was_given() {
    let value = read_copies(choosing());
    validate(&value).unwrap();
    let body = value.ops.iter().find_map(|op| match *op {
        Op::Loop { body, .. } => Some(body),
        _ => None,
    });
    let body = body.unwrap();
    let given = value.values(value.region(body).params);
    let list = |values: &[ValueId]| {
        let mut lists = values.iter().copied();
        lists.find(|&value_id| value.class(value_id).is_object())
    };
    let rounds = value.exits(body, Exit::Continue);
    assert_eq!(rounds.len(), 1);
    assert_eq!(list(&rounds[0]), list(given));
}

/// The other arm gives up its claims, and what the last round answers tells
/// later passes which round that is.
#[test]
fn a_list_one_arm_hands_on_is_answered_by_the_branch() {
    for bound in [false, true] {
        let value = read_copies(growing(bound));
        validate(&value).unwrap();
        let handed_on = (value.ops.iter().zip(&value.results))
            .filter(|(op, _)| matches!(op, Op::If { .. }))
            .map(|(_, &results)| value.values(results).len());
        assert_eq!(handed_on.sum::<usize>(), 1);
    }
}

/// A list each round appends to is carried, and where it starts is not.
#[test]
fn a_list_grown_each_round_is_no_copy_of_the_first() {
    let (mut source, main) = Program::new("main");
    let ty = source.declare_type("Words", Holds::Elements(ListForm::Slice));
    source.define(main, |b, _| {
        let words = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(ty, words);
        let grown = [Class::Buffer(ty), Class::Word];
        let list = b.loop_(&[zero, zero, empty], &grown, |b, now| {
            let [length, start, buffer] = [now[0], now[1], now[2]];
            let three = b.constant(Class::Word, 3);
            let done = b.compare(Relation::Equal, length, three);
            b.exit_if(done, |b| b.break_(&[buffer, start]));
            let list = BufferSlice::new(buffer, start, length);
            let [buffer, start] = b.buffer_append(list, words, &[length]);
            let one = b.constant(Class::Word, 1);
            let length = b.binary(Binary::Add, length, one);
            b.continue_(&[length, start, buffer]);
        });
        let two = b.constant(Class::Word, 2);
        let last = b.binary(Binary::Add, list[1], two);
        let last = b.buffer_field(Class::Word, words, BufferPosition::new(list[0], last), 0);
        b.ret(&[last]);
    });
    validate(&source).unwrap();
    let value = read_copies(source);
    validate(&value).unwrap();
    assert_eq!(carried(&value), [2]);
    assert_eq!(returned(&value, value.entry()), [2u8.into()]);
}

/// A loop answering a value it carries, which one branch of its rounds may
/// change, and which is not seen to end where it is not said to.
fn forwarded_state(changes: bool, ends: bool) -> Program {
    let (mut program, main) = Program::new("main");
    program
        .bind_layout(super::Layout { word_bits: 64 })
        .unwrap();
    program.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let two = b.constant(Class::Word, 2);
        let result = b.loop_(&[zero, two], &[Class::Word], |b, now| {
            let [step, state] = [now[0], now[1]];
            let finished = b.compare(Relation::Equal, step, two);
            b.exit_if(finished, |b| b.break_(&[state]));
            let first = b.compare(Relation::Equal, step, zero);
            let next = b.if_(
                first,
                &[Class::Word],
                |b| b.yield_(&[state]),
                |b| b.yield_(&[if changes { one } else { state }]),
            );
            let step = b.binary(Binary::Add, step, one);
            if !ends {
                b.may_not_end();
            }
            b.continue_(&[step, next[0]]);
        });
        b.ret(&result);
    });
    program
}

#[test]
fn both_branches_must_forward_the_same_loop_state() {
    let cases: [(bool, bool, &[usize]); 4] = [
        (true, true, &[2]),
        (true, false, &[2]),
        // Its result is what it started with, so only a loop that may not
        // end is still run.
        (false, true, &[]),
        (false, false, &[1]),
    ];
    for (changes, ends, kept) in cases {
        let source = forwarded_state(changes, ends);
        let value = read_copies(source.clone());
        validate(&value).unwrap();
        assert_eq!(carried(&value), kept);
        assert_eq!(
            returned(&value, value.entry()),
            returned(&source, source.entry())
        );
    }
}

/// A loop counting twice, the second count started at `start` and stepped
/// by `step`, that sums the products of the two.
fn counted_twice(start: u64, step: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let start = b.constant(Class::Word, start);
        let result = b.loop_(&[zero, start, zero], &[Class::Word], |b, now| {
            let [first, second, sum] = [now[0], now[1], now[2]];
            let four = b.constant(Class::Word, 4);
            let done = b.compare(Relation::Equal, first, four);
            b.exit_if(done, |b| b.break_(&[sum]));
            let product = b.binary(Binary::Mul, first, second);
            let sum = b.binary(Binary::Add, sum, product);
            let one = b.constant(Class::Word, 1);
            let first = b.binary(Binary::Add, first, one);
            let step = b.constant(Class::Word, step);
            let second = b.binary(Binary::Add, second, step);
            b.continue_(&[first, second, sum]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn keeps_one_of_two_counts_that_start_and_step_alike() {
    for (start, step, kept, sum) in [(0, 1, 2, 14u8), (1, 1, 3, 20), (0, 2, 3, 28)] {
        let source = counted_twice(start, step);
        let value = read_copies(source.clone());
        validate(&value).unwrap();
        assert_eq!(carried(&value), [kept]);
        assert_eq!(returned(&value, value.entry()), [sum.into()]);
    }
}

/// What a function answers whose every branch yields the value before it
/// on both arms, with one more added on the last arm where `changes`.
fn echoing(changes: bool) -> Program {
    const BRANCHES: usize = 64;
    let (mut program, main) = Program::new("main");
    let walk = program.declare("walk", &[Class::Word], &[Class::Word]);
    program.mark_inert(walk);
    program.define(walk, |b, params| {
        let mut value = params[0];
        let seven = b.constant(Class::Word, 7);
        let chosen = b.compare(Relation::Less, value, seven);
        for branch in 1..=BRANCHES {
            let before = value;
            value = b.if_(
                chosen,
                &[Class::Word],
                |b| b.yield_(&[before]),
                |b| {
                    if changes && branch == BRANCHES {
                        let one = b.constant(Class::Word, 1);
                        let more = b.binary(Binary::Add, before, one);
                        b.yield_(&[more]);
                    } else {
                        b.yield_(&[before]);
                    }
                },
            )[0];
        }
        b.ret(&[value]);
    });
    program.define(main, |b, _| {
        let seven = b.constant(Class::Word, 7);
        let eight = b.constant(Class::Word, 8);
        let answers = [seven, eight].map(|passed| b.call_one(walk, &[passed]));
        let sum = b.binary(Binary::Mul, answers[0], answers[1]);
        b.ret(&[sum]);
    });
    validate(&program).unwrap();
    program
}

#[test]
fn a_call_answers_what_every_branch_hands_on() {
    for (changes, called, answer) in [(false, 0, 56u8), (true, 2, 72)] {
        let source = echoing(changes);
        let read = read_copies(source.clone());
        validate(&read).unwrap();
        let answers = |p: &Program| returned(p, p.entry());
        assert_eq!(
            (answers(&source), answers(&read)),
            ([answer.into()].into(), [answer.into()].into())
        );
        let calls = (read.ops.iter()).filter(|op| matches!(op, Op::Call { .. }));
        assert_eq!(calls.count(), called);
    }
}
