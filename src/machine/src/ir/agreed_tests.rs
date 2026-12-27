use super::agreed::{agreed, agreed_fields};
use super::test_support::returned;
use super::{
    Binary, BufferPosition, BufferSlice, Builder, Class, Holds, ListForm, Op, Program, Relation,
    ShapeId, TypeId, ValueId, settle_constants, validate,
};

/// Returns how many sums in `p` read the constant `number`.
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

/// Runs the pass on `p`, and checks that the result is valid and still returns
/// the same number.
fn reading_constants(p: &Program) -> Program {
    let mut rewritten = p.clone();
    let _ = agreed(&mut rewritten);
    validate(&rewritten).unwrap();
    assert_eq!(
        returned(&rewritten, rewritten.entry()),
        returned(p, p.entry())
    );
    rewritten
}

/// Three rounds that each add a parameter. It starts as 7, the first round
/// passes 7 on, and the second passes `last`.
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

/// Two rounds that each add the result of an inner loop. The result is 7 if the
/// inner test is true, and `other` if it is false.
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

/// `walk(count, start)` returns `start` and `count` times `start`. It calls
/// itself with the same `start` and uses the one it gets back. `main` calls it
/// with 7 and then with `second`.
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

/// If the constant were passed and the call had more arguments than registers,
/// it would take space in the caller's frame.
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

/// Lists of rows. A row is a list of words, stored as its buffer, start and
/// length.
struct Rows {
    row: TypeId,
    words: ShapeId,
    held: ShapeId,
}

impl Rows {
    /// Returns a list of type `ty` with one row, whose start is `start`.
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

    /// Reads the start of the first row of `list`.
    fn first_start(&self, b: &mut Builder<'_>, [buffer, start]: [ValueId; 2]) -> ValueId {
        b.buffer_field(
            Class::Word,
            self.held,
            BufferPosition::new(buffer, start),
            1,
        )
    }
}

/// Returns the constant that the pass finds for the result of `main`. `build`
/// gets two types of lists of rows and a slot type for either.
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

/// Both lists store their rows with the same shape.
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

/// An append keeps the row's start, or makes a copy that starts at zero. A push
/// moves the start to wherever there was room.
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
