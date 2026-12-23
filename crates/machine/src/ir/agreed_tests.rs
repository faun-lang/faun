use super::agreed::{Constant, agreed, agreed_fields, agreed_params};
use super::test_support::returned;
use super::{
    Binary, BufferPosition, BufferSlice, Builder, Class, Holds, Known, KnownLeaves, ListForm, Op,
    Program, Relation, ShapeId, TypeId, ValueId, settle_constants, validate,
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
    let rewritten = agreed(p).unwrap_or_else(|| p.clone());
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
        let settled = settle_constants(source.clone());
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
    agreed_fields(&p)[answered.unwrap().index()].map(|constant| match constant {
        Constant::Number(number) => number,
        Constant::Object(_) => panic!("a start is a number"),
    })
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

/// Two calls of a function that reads a list at its start and adds the
/// list's length and a number. Both pass 3 as the length, 0 as the start and
/// one table, the second `table` instead, and it passes `last` as the number.
fn reading_a_table(table: u64, last: u64) -> Program {
    let (mut p, main) = Program::new("main");
    let row = p.declare_type("Row", Holds::Elements(ListForm::Slice));
    let shape = p.shape(&[Class::Word]);
    let word = Class::Word;
    let read = p.declare("read", &[Class::Buffer(row), word, word, word], &[word]);
    p.define(read, |b, given| {
        let first = BufferPosition::new(given[0], given[1]);
        let first = b.buffer_field(word, shape, first, 0);
        let sum = b.binary(Binary::Add, first, given[2]);
        let sum = b.binary(Binary::Add, sum, given[3]);
        b.ret(&[sum]);
    });
    p.define(main, |b, _| {
        let answers = [(5, 7), (table, last)].map(|(held, number)| {
            let table = Known {
                tag: None,
                shape,
                count: 3,
                leaves: KnownLeaves::numbers(&[held, 0, 0]),
            };
            let table = b.known(table, row);
            let [zero, three, number] = [0, 3, number].map(|number| b.constant(word, number));
            b.call_one(read, &[table, zero, three, number])
        });
        let sum = b.binary(Binary::Add, answers[0], answers[1]);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    p
}

/// A list's start and length stay with its buffer, where legalization looks
/// for them.
#[test]
fn a_parameter_every_call_passes_one_constant_is_read_as_it() {
    for (table, last, read) in [
        (5, 7, [true; 4]),
        (5, 8, [true, true, true, false]),
        (6, 7, [false, false, false, true]),
    ] {
        let source = reading_a_table(table, last);
        let settled = agreed_params(&source).unwrap();
        validate(&settled).unwrap();
        assert_eq!(
            returned(&settled, settled.entry()),
            returned(&source, source.entry())
        );
        let body = settled.functions[super::FunctionId::at(1)].body().unwrap();
        let uses = settled.use_counts();
        let params = settled.values(settled.region(body).params);
        let unread: Vec<_> = params.iter().map(|at| uses[at.index()] == 0).collect();
        assert_eq!(unread, read, "{table} {last}");
    }
}

/// A function answering one table, its start and `length`, and the sum of
/// that length and a first element read from what it answers.
fn answering_a_table(length: u64, recursive: bool) -> Program {
    let (mut p, main) = Program::new("main");
    let row = p.declare_type("Row", Holds::Elements(ListForm::Slice));
    let shape = p.shape(&[Class::Word]);
    let word = Class::Word;
    let list = [Class::Buffer(row), word, word];
    let answer = p.declare("answer", &[word], &list);
    p.define(answer, |b, given| {
        let [zero, one, three, length] = [0, 1, 3, length].map(|number| b.constant(word, number));
        let table = Known {
            tag: None,
            shape,
            count: 3,
            leaves: KnownLeaves::numbers(&[5, 0, 0]),
        };
        let table = b.known(table, row);
        let done = b.compare(Relation::Equal, given[0], zero);
        b.exit_if(done, |b| b.ret(&[table, zero, three]));
        if recursive {
            let less = b.binary(Binary::Sub, given[0], one);
            let answered = b.call(answer, &[less]);
            b.ret(&answered);
        } else {
            b.ret(&[table, zero, length]);
        }
    });
    p.define(main, |b, _| {
        let sums = [0, 2].map(|given| {
            let given = b.constant(word, given);
            let answered = b.call(answer, &[given]);
            let first = BufferPosition::new(answered[0], answered[1]);
            let first = b.buffer_field(word, shape, first, 0);
            b.binary(Binary::Add, first, answered[2])
        });
        let sum = b.binary(Binary::Add, sums[0], sums[1]);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn a_result_every_return_answers_with_one_constant_is_read_as_it() {
    for (length, recursive, expected) in [
        (3, false, [false; 3]),
        (3, true, [false; 3]),
        (2, false, [false, false, true]),
    ] {
        let source = answering_a_table(length, recursive);
        let settled = agreed_params(&source).unwrap();
        validate(&settled).unwrap();
        assert_eq!(
            returned(&settled, settled.entry()),
            returned(&source, source.entry())
        );
        let uses = settled.use_counts();
        let main = settled.functions[settled.entry()].body().unwrap();
        for (op, results) in settled.walk(main) {
            if matches!(op, Op::Call { .. }) {
                let reads: Vec<_> = results.iter().map(|at| uses[at.index()] > 0).collect();
                assert_eq!(reads, expected, "{length} {recursive}");
            }
        }
    }
}
