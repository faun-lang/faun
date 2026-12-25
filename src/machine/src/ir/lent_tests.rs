//! Tests where claims are placed for values read from a cell or buffer that is
//! still held. A loop can also borrow such a value from another of its
//! parameters.
use super::natural::Heap;
use super::ownership::owned_parameters;
use super::test_support::{BUFFERS, CELLS, program, settled};
use super::{
    Binary, BufferPosition, BufferSlice, Builder, Class, FunctionId, Op, Program, Relation,
    ValueId, claims::place, validate,
};

const WORD: Class = Class::Word;
const CELL: Class = Class::Cell(CELLS);
const BUFFER: Class = Class::Buffer(BUFFERS);

fn word(b: &mut Builder, value: u64) -> ValueId {
    b.constant(WORD, value)
}

/// Places claims in `p`. Returns the numbers of claims and releases in
/// `function`, and how many of both are outside all branches.
fn counted(p: &Program, function: FunctionId) -> ((usize, usize), usize) {
    validate(p).unwrap();
    let placed = place(p, 64, Heap::Requested { first_bytes: 1024 });
    validate(&placed).unwrap();
    let body = placed.function(function).body().unwrap();
    let count = |ops: &mut dyn Iterator<Item = &Op>, claim: bool| {
        ops.filter(|op| match op {
            Op::Claim { .. } => claim,
            Op::Release { .. } => !claim,
            _ => false,
        })
        .count()
    };
    let claims = count(&mut placed.every(body), true);
    let releases = count(&mut placed.every(body), false);
    let outside =
        count(&mut placed.ops(body).iter(), true) + count(&mut placed.ops(body).iter(), false);
    ((claims, releases), outside)
}

/// Returns two shapes: a cell with a word, and a cell with a word and a cell.
fn shapes(p: &mut Program) -> (super::ShapeId, super::ShapeId) {
    (p.shape(&[WORD]), p.shape(&[WORD, CELL]))
}

/// Builds a pair of the word `held` and a cell that holds the same word. Both
/// are unshared.
fn pair(b: &mut Builder, held: u64) -> ValueId {
    let (one, pair) = (b.shape(&[WORD]), b.shape(&[WORD, CELL]));
    let held = word(b, held);
    let inner = b.cell(CELLS, 0, one, &[held]);
    b.cell(CELLS, 1, pair, &[held, inner])
}

/// Builds a program that calls `tested` once for each number in `wanted`, with
/// a pair that holds seven. Its result combines the tags of the cells returned.
fn testing(define: impl FnOnce(&mut Program, FunctionId), wanted: &[u64]) -> (Program, FunctionId) {
    let (mut p, main) = program("main");
    let tested = p.declare("tested", &[CELL, WORD], &[CELL]);
    define(&mut p, tested);
    p.define(main, |b, _| {
        let mut sum = word(b, 0);
        for &wanted in wanted {
            let pair = pair(b, 7);
            let wanted = word(b, wanted);
            let kept = b.call_one(tested, &[pair, wanted]);
            let tag = b.cell_tag(kept);
            let doubled = b.binary(Binary::Add, sum, sum);
            sum = b.binary(Binary::Add, doubled, tag);
        }
        b.ret(&[sum]);
    });
    (p, tested)
}

/// The function reads a cell from its pair and tests the word in it. It then
/// returns either the cell or the pair.
///
/// The pair keeps the cell alive during the test. Only the arm that returns the
/// cell needs a claim to it, and that arm also releases the pair. The other arm
/// needs no counting.
#[test]
fn claims_a_tested_field_only_in_the_arm_keeping_it() {
    let (p, tested) = testing(
        |p, tested| {
            let (one, pair) = shapes(p);
            p.define(tested, |b, args| {
                let held = b.cell_field(CELL, pair, args[0], 1);
                let read = b.cell_field(WORD, one, held, 0);
                let wanted = b.compare(Relation::Equal, read, args[1]);
                let kept = b.if_(
                    wanted,
                    &[CELL],
                    |b| b.yield_(&[held]),
                    |b| b.yield_(&[args[0]]),
                );
                b.ret(&kept);
            });
        },
        &[7, 8, 7],
    );
    assert!(owned_parameters(&p)[tested.index()][0]);
    assert_eq!(counted(&p, tested), ((1, 1), 0));
    assert_eq!(settled(&p, |_| {}), [2u8.into()]);
}

/// The function builds a pair around a cell, and then tests the word in the
/// cell.
///
/// The cell's claim moves into the pair, which keeps the cell alive for the
/// test. The arm that returns the pair needs no counting. The arm that returns
/// only the cell claims it and releases the pair.
#[test]
fn moves_a_claim_into_a_built_cell_that_lends_it_back() {
    let (p, tested) = testing(
        |p, tested| {
            let (one, pair) = shapes(p);
            p.define(tested, |b, args| {
                let leaf = b.cell(CELLS, 0, one, &[args[1]]);
                let node = b.cell(CELLS, 1, pair, &[args[1], leaf]);
                let read = b.cell_field(WORD, one, leaf, 0);
                let seven = word(b, 7);
                let alone = b.compare(Relation::Equal, read, seven);
                let kept = b.if_(alone, &[CELL], |b| b.yield_(&[leaf]), |b| b.yield_(&[node]));
                b.ret(&kept);
            });
        },
        &[7, 8, 7],
    );
    assert_eq!(counted(&p, tested), ((1, 1), 0));
    assert_eq!(settled(&p, |_| {}), [2u8.into()]);
}

/// Builds a program that returns the result of `read` on a pair that holds
/// five. The function that calls `read` also builds the pair, so it owns the
/// pair.
fn reading(read: impl FnOnce(&mut Builder, ValueId) -> ValueId) -> (Program, FunctionId) {
    let (mut p, main) = program("main");
    let made = p.declare("made", &[], &[WORD]);
    p.define(made, |b, _| {
        let pair = pair(b, 5);
        let result = read(b, pair);
        b.ret(&[result]);
    });
    p.define(main, |b, _| {
        let result = b.call(made, &[]);
        b.ret(&result);
    });
    (p, made)
}

/// Returns the cell in the pair `outer`, and the word in that cell.
fn held_word(b: &mut Builder, outer: ValueId) -> (ValueId, ValueId) {
    let (one, pair) = (b.shape(&[WORD]), b.shape(&[WORD, CELL]));
    let held = b.cell_field(CELL, pair, outer, 1);
    (held, b.cell_field(WORD, one, held, 0))
}

/// The cell is read after the last use of its pair. The pair is released before
/// that, so the cell needs a claim as soon as it is read from the pair.
#[test]
fn claims_at_the_read_what_is_read_past_its_holder() {
    let (p, made) = reading(|b, outer| {
        let (one, pair) = (b.shape(&[WORD]), b.shape(&[WORD, CELL]));
        let held = b.cell_field(CELL, pair, outer, 1);
        b.cell_field(WORD, one, held, 0)
    });
    assert_eq!(counted(&p, made), ((1, 2), 3));
    assert_eq!(settled(&p, |_| {}), [5u8.into()]);
}

/// The cell is stored in a second pair while the first is still held. The store
/// needs a claim. It is taken where the cell is read, and the store then takes
/// it over.
#[test]
fn claims_at_the_read_what_its_last_use_takes() {
    let (p, made) = reading(|b, outer| {
        let pair = b.shape(&[WORD, CELL]);
        let (held, read) = held_word(b, outer);
        let again = b.cell(CELLS, 1, pair, &[read, held]);
        let tags = [b.cell_tag(again), b.cell_tag(outer)];
        let sum = b.binary(Binary::Add, tags[0], tags[1]);
        b.binary(Binary::Add, sum, read)
    });
    let placed = place(&p, 64, Heap::Requested { first_bytes: 1024 });
    let body = placed.function(made).body().unwrap();
    let ops = placed.ops(body);
    let read = ops
        .iter()
        .position(|op| matches!(op, Op::CellField { index: 1, .. }))
        .unwrap();
    assert!(matches!(ops[read + 1], Op::Claim { .. }));
    assert_eq!(counted(&p, made), ((1, 2), 3));
    assert_eq!(settled(&p, |_| {}), [7u8.into()]);
}

/// The call takes both the cell and its pair, and the callee releases the pair
/// before it reads the cell. The pair can't keep the cell alive that long, so
/// the cell gets a claim of its own.
#[test]
fn claims_what_is_read_as_its_holder_is_given_away() {
    let (mut p, main) = program("main");
    let (one, pair_shape) = shapes(&mut p);
    let dropping = p.declare("dropping", &[CELL, CELL], &[WORD]);
    p.define(dropping, |b, args| {
        let zero = word(b, 0);
        let gone = b.cell(CELLS, 1, pair_shape, &[zero, args[1]]);
        let tag = b.cell_tag(gone);
        let read = b.cell_field(WORD, one, args[0], 0);
        let sum = b.binary(Binary::Add, tag, read);
        b.ret(&[sum]);
    });
    p.define(main, |b, _| {
        let outer = pair(b, 5);
        let held = b.cell_field(CELL, pair_shape, outer, 1);
        let result = b.call(dropping, &[held, outer]);
        b.ret(&result);
    });
    assert_eq!(owned_parameters(&p)[dropping.index()], [false, true]);
    assert_eq!(counted(&p, main), ((1, 1), 2));
    assert_eq!(settled(&p, |_| {}), [6u8.into()]);
}

/// The pair that contains the cell is given away before the cell is read again.
/// The pair can't keep the cell alive, so storing the cell takes a new claim.
#[test]
fn claims_what_is_read_after_the_cell_built_from_it_is_given_away() {
    let (mut p, main) = program("main");
    let (one, pair) = shapes(&mut p);
    p.define(main, |b, _| {
        let five = word(b, 5);
        let leaf = b.cell(CELLS, 0, one, &[five]);
        let node = b.cell(CELLS, 1, pair, &[five, leaf]);
        let gone = b.cell(CELLS, 1, pair, &[five, node]);
        let tag = b.cell_tag(gone);
        let read = b.cell_field(WORD, one, leaf, 0);
        let sum = b.binary(Binary::Add, tag, read);
        b.ret(&[sum]);
    });
    assert_eq!(counted(&p, main), ((1, 2), 3));
    assert_eq!(settled(&p, |_| {}), [6u8.into()]);
}

/// The function follows cells through a table for `steps` steps, adding up
/// their words.
///
/// Each cell holds the position of the next one. With `kept`, each iteration
/// also stores the table in a cell, which takes a claim to the table.
fn following(kept: bool) -> (Program, FunctionId) {
    let (mut p, main) = program("main");
    let (one, cells) = (p.shape(&[WORD]), p.shape(&[CELL]));
    let holding = p.shape(&[BUFFER]);
    let follow = p.declare("follow", &[CELL, BUFFER, WORD, WORD], &[WORD]);
    p.define(follow, |b, args| {
        let zero = word(b, 0);
        let state = [args[0], args[1], args[3], zero];
        let total = b.loop_(&state, &[WORD], |b, state| {
            let zero = word(b, 0);
            let done = b.compare(Relation::Equal, state[2], zero);
            b.exit_if(done, |b| b.break_(&[state[3]]));
            if kept {
                let _ = b.cell(CELLS, 1, holding, &[state[1]]);
            }
            let at = b.cell_field(WORD, one, state[0], 0);
            let place = b.binary(Binary::Add, args[2], at);
            let next = b.buffer_field(CELL, cells, BufferPosition::new(state[1], place), 0);
            let total = b.binary(Binary::Add, state[3], at);
            let step = word(b, 1);
            let left = b.binary(Binary::Sub, state[2], step);
            b.continue_(&[next, state[1], left, total]);
        });
        b.ret(&total);
    });
    p.define(main, |b, _| {
        let (zero, step) = (word(b, 0), word(b, 1));
        let first = b.cell(CELLS, 0, one, &[step]);
        let second = b.cell(CELLS, 0, one, &[zero]);
        let start = b.cell(CELLS, 0, one, &[zero]);
        let empty = b.buffer_empty(BUFFERS, cells);
        let [table, at] = b.buffer_push(BufferSlice::new(empty, zero, zero), cells, &[second]);
        // A push adds its element at the front.
        let [table, at] = b.buffer_push(BufferSlice::new(table, at, step), cells, &[first]);
        let steps = word(b, 5);
        let total = b.call(follow, &[start, table, at, steps]);
        b.ret(&total);
    });
    p.walks_borrow = true;
    (p, follow)
}

/// The caller keeps the table alive for the whole loop, and the table keeps its
/// cells alive. The loop can borrow both and needs no counting.
#[test]
fn a_loop_borrows_what_a_place_it_borrows_lends_another() {
    let (p, follow) = following(false);
    assert_eq!(owned_parameters(&p)[follow.index()][..2], [false, false]);
    assert_eq!(counted(&p, follow), ((0, 0), 0));
    assert_eq!(settled(&p, |_| {}), [2u8.into()]);
}

/// Each iteration takes a claim to the table, so the loop owns the table.
/// Nothing then keeps a cell alive from one iteration to the next. The loop
/// owns its current cell and claims each next one.
#[test]
fn a_loop_owns_what_a_place_it_owns_hands_another() {
    let (p, follow) = following(true);
    assert_eq!(owned_parameters(&p)[follow.index()][..2], [true, true]);
    let ((claims, releases), _) = counted(&p, follow);
    assert!(
        claims >= 2 && releases >= 2,
        "{claims} claims, {releases} releases"
    );
    assert_eq!(settled(&p, |_| {}), [2u8.into()]);
}
