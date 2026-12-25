//! Programs that return from inside a branch or a loop.

use crate::ir::{Class, Program};

/// Builds an entry that returns in both arms of a branch, so nothing follows
/// the branch.
#[must_use]
pub fn entry_returns(condition: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let condition = b.constant(Class::Word, condition);
        let yes = b.constant(Class::Word, 42);
        let no = b.constant(Class::Word, 17);
        b.if_(condition, &[], |b| b.ret(&[yes]), |b| b.ret(&[no]));
    });
    p
}

/// Builds the same branch in a function that returns a value to the entry.
#[must_use]
pub fn function_returns(condition: u64) -> Program {
    let (mut p, main) = Program::new("main");
    let helper = p.declare("choose", &[Class::Word], &[Class::Word]);
    p.define(helper, |b, params| {
        let yes = b.constant(Class::Word, 42);
        let no = b.constant(Class::Word, 17);
        b.if_(params[0], &[], |b| b.ret(&[yes]), |b| b.ret(&[no]));
    });
    p.define(main, |b, _| {
        let condition = b.constant(Class::Word, condition);
        let result = b.call(helper, &[condition]);
        b.ret(&result);
    });
    p
}

/// Builds an entry that returns zero from inside a loop, which must skip the
/// write after the loop. The program calls no function to exit the process.
#[must_use]
pub fn early_success(condition: u64) -> Program {
    let (mut p, main) = Program::new("main");
    let write = super::declare_write(&mut p);
    let text = p.intern(b"continued\n");
    p.define(main, |b, _| {
        let condition = b.constant(Class::Word, condition);
        let zero = b.constant(Class::Word, 0);
        b.loop_(&[], &[], |b, _| {
            b.if_(condition, &[], |b| b.ret(&[zero]), |b| b.break_(&[]));
        });
        let address = b.address_of(text);
        let len = b.data_len(text);
        super::write_out(b, write, address, len);
        b.ret(&[zero]);
    });
    p
}
