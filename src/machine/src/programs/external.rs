//! External symbols and internal bodies share IDs but not code-generation roles.

use super::{declare_argument_count, declare_write, write_out};
use crate::ir::{Binary, Class, Offset, Program, Relation, Returns, Width};

/// Interleave external declarations and bodies whose names resemble host functions.
///
/// Writes `externals\n`, then exits 42 if two declarations of `argument_count` agree.
#[must_use]
pub fn interleaved() -> Program {
    let (mut p, main) = Program::new("main");
    let count = declare_argument_count(&mut p);
    let increment = p.declare("argument_count!", &[Class::Word], &[Class::Word]);
    let write = declare_write(&mut p);
    let wrapper = p.declare("exit!", &[Class::Word], &[Class::Word]);
    let again = declare_argument_count(&mut p);
    let exit = p.external("exit!", &[Class::Word], Returns::Never);
    let data = p.intern(b"externals\n");
    p.define(increment, |b, args| {
        let one = b.constant(Class::Word, 1);
        let next = b.binary(Binary::Add, args[0], one);
        b.ret(&[next]);
    });
    p.define(wrapper, |b, args| {
        let address = b.address_of(data);
        let length = b.data_len(data);
        write_out(b, write, address, length);
        let value = b.call(increment, args);
        b.ret(&value);
    });
    p.define(main, |b, _| {
        let before = b.call_one(count, &[]);
        let result = b.call_one(wrapper, &[before]);
        let after = b.call_one(again, &[]);
        let difference = b.binary(Binary::Sub, result, after);
        let expected = b.constant(Class::Word, 41);
        let status = b.binary(Binary::Add, expected, difference);
        b.call(exit, &[status]);
    });
    p
}

/// Read three arbitrary bytes, then observe EOF twice. Answers zero only when
/// the host preserves every byte and keeps EOF stable across repeated reads.
#[must_use]
pub fn reads_bytes() -> Program {
    let (mut program, main) = Program::new("main");
    let read = program.external(
        "read!",
        &[Class::Word, Class::Address, Class::Word],
        Returns::Values(&[Class::Word]),
    );
    let byte = program.global(&[0]);
    program.define(main, |b, _| {
        let mut correct = b.constant(Class::Word, 1);
        // At the end, the byte read last is still there.
        for (count, expected) in [(1, 0), (1, 127), (1, 255), (0, 255), (0, 255)] {
            let input = b.constant(Class::Word, 0);
            let one = b.constant(Class::Word, 1);
            let at = b.address_of(byte);
            let got = b.call_one(read, &[input, at, one]);
            let count = b.constant(Class::Word, count);
            let counted = b.compare(Relation::Equal, got, count);
            let value = b.load(Width::Byte, at, Offset::Bytes(0));
            let expected = b.constant(Class::Word, expected);
            let same = b.compare(Relation::Equal, value, expected);
            correct = b.binary(Binary::Mul, correct, counted);
            correct = b.binary(Binary::Mul, correct, same);
        }
        let one = b.constant(Class::Word, 1);
        let status = b.binary(Binary::Sub, one, correct);
        b.ret(&[status]);
    });
    program
}
