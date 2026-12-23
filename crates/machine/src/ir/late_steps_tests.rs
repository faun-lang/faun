use super::late_steps::late_steps;
use super::test_support::returned;
use super::{
    Binary, Builder, Class, FunctionId, Offset, Op, Program, Relation, ValueId, Width, validate,
};

/// What a loop over the bytes at 0 to 3 does after its step is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum After {
    /// Writes a byte at the index.
    Stores,
    /// Writes a byte at the index only if it is not 2.
    StoresInAnArm,
    /// Writes the next index as a byte at the index.
    StoresTheStep,
    /// Writes a byte at the next index.
    StoresAtTheStep,
    /// Branches on the index.
    Compares,
}

fn number(b: &mut Builder, value: u64) -> ValueId {
    b.constant(Class::Word, value)
}

fn write(b: &mut Builder, base: ValueId, at: ValueId, value: ValueId) {
    let sum = b.binary(Binary::Add, base, at);
    let address = b.convert(Class::Address, sum);
    b.store(Width::Byte, address, Offset::Bytes(0), value);
}

/// Loops over an index, stepping it first, and returns the word it wrote.
fn stepped(after: After) -> (Program, FunctionId) {
    let (mut p, main) = Program::new("main");
    let memory = p.global(&[0; 8]);
    p.define(main, |b, _| {
        let memory = b.address_of(memory);
        let base = b.convert(Class::Word, memory);
        let [zero, two] = [number(b, 0), number(b, 2)];
        b.loop_(&[zero], &[], |b, state| {
            let at = state[0];
            let one = number(b, 1);
            let next = b.binary(Binary::Add, at, one);
            let write = |b: &mut Builder, at, value| write(b, base, at, value);
            match after {
                After::Stores => write(b, at, two),
                After::StoresTheStep => write(b, at, next),
                After::StoresAtTheStep => write(b, next, two),
                After::StoresInAnArm | After::Compares => {
                    let is_two = b.compare(Relation::Equal, at, two);
                    b.if_(
                        is_two,
                        &[],
                        |b| b.yield_(&[]),
                        |b| {
                            let to = if after == After::Compares { two } else { at };
                            write(b, to, two);
                            b.yield_(&[]);
                        },
                    );
                }
            }
            let four = number(b, 4);
            let more = b.compare(Relation::Less, next, four);
            b.if_(more, &[], |b| b.continue_(&[next]), |b| b.break_(&[]));
        });
        let written = b.load(Width::Word, memory, Offset::Bytes(0));
        b.ret(&[written]);
    });
    (p, main)
}

/// The program after the pass, and whether its step is written after the
/// first store or branch of the loop.
fn moves(after: After) -> bool {
    let (p, main) = stepped(after);
    let late = late_steps(p.clone());
    validate(&late).unwrap();
    assert_eq!(returned(&late, main), returned(&p, main), "{after:?}");
    let body = late
        .ops(late.function(main).body().unwrap())
        .iter()
        .find_map(|op| match *op {
            Op::Loop { body, .. } => Some(body),
            _ => None,
        })
        .unwrap();
    let index = late.values(late.region(body).params)[0];
    let place = |found: &dyn Fn(&Op) -> bool| late.ops(body).iter().position(found).unwrap();
    let step = place(&|op| matches!(*op, Op::Binary { left, .. } if left == index));
    step > place(&|op| matches!(op, Op::Store { .. } | Op::If { .. }))
}

#[test]
fn a_step_waits_for_the_last_read_of_what_it_steps() {
    assert!(moves(After::Stores));
    assert!(moves(After::StoresInAnArm));
    assert!(moves(After::Compares));
}

#[test]
fn a_step_stays_before_what_reads_it() {
    assert!(!moves(After::StoresTheStep));
    assert!(!moves(After::StoresAtTheStep));
}
