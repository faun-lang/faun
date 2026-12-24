use barb::float::{Float, Format, Operation};

use super::{Binary, Class, Program, float_reads};

const ROOT: Float = Float {
    format: Format::Binary64,
    operation: Operation::Sqrt,
};

/// Which parameters of `main` are read as floats, where it calls `passing`,
/// which starts a loop with its first two parameters and becomes `reading`
/// with its last two. The loop reads its second as a float, and `reading`
/// its first.
fn read(both: bool) -> Vec<bool> {
    let pattern = Class::fixed(64);
    let (mut p, main) = Program::new("main");
    let four = [pattern; 4];
    let outer = p.declare("outer", &four, &[pattern]);
    let passing = p.declare("passing", &four, &[pattern]);
    let reading = p.declare("reading", &[pattern; 2], &[pattern]);
    p.define(main, |b, _| {
        let one = b.constant(pattern, 1);
        let result = b.call_one(outer, &[one; 4]);
        let result = b.convert(Class::Word, result);
        b.ret(&[result]);
    });
    p.define(outer, |b, args| {
        let result = b.call(passing, args);
        b.ret(&result);
    });
    p.define(passing, |b, args| {
        let root = b.loop_(&args[..2], &[pattern], |b, state| {
            let root = b.float(ROOT, &[state[1]]);
            let mixed = b.binary(Binary::Xor, state[0], root);
            b.break_(&[mixed]);
        });
        let kept = b.binary(Binary::Xor, root[0], args[3]);
        b.tail_call(reading, &[args[2], kept]);
    });
    p.define(reading, |b, args| {
        let root = b.float(ROOT, &[args[0]]);
        let word = if both { args[0] } else { args[1] };
        let mixed = b.binary(Binary::Xor, root, word);
        b.ret(&[mixed]);
    });
    let reads = float_reads(&p);
    let body = p.function(outer).body().expect("a body");
    let params = p.values(p.region(body).params);
    params.iter().map(|param| reads[param.index()]).collect()
}

/// One the callee also reads as a word is a float still.
#[test]
fn follows_arguments_into_calls_and_loops() {
    for both in [false, true] {
        assert_eq!(read(both), [false, true, true, false]);
    }
}
