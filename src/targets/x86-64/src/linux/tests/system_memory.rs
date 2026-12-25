use super::shared;
use faun_machine::ir;

#[path = "../../../../../machine/tests/support/system_memory.rs"]
mod fixture;

#[test]
fn keeps_each_memory_promise() {
    let (status, _) = shared::execute(&fixture::every_memory_routine());
    assert_eq!(u64::try_from(status), Ok(fixture::KEPT_PROMISES));
}

/// The kernel may or may not have huge pages to give, and the routine handles
/// the two cases differently.
///
/// In both, the mapping has to keep its contents, its new bytes have to be
/// zero, and it must still be able to grow.
#[test]
fn asking_for_huge_pages_changes_no_byte() {
    use ir::{Class, Offset, Program, Returns, Width};
    let (mut program, main) = Program::new("main");
    let address = Class::Address;
    let word = Class::Word;
    let map = program.external("map", &[word], Returns::Values(&[address]));
    let remap = program.external("remap", &[address, word, word], Returns::Values(&[address]));
    let unmap = program.external("unmap", &[address, word], Returns::Values(&[]));
    let huge_pages = program.external("huge_pages", &[address, word, word], Returns::Values(&[]));
    program.define(main, |b, _| {
        let none = b.constant(word, 0);
        let bytes = b.constant(word, 6 << 20);
        let more = b.constant(word, 12 << 20);
        let most = b.constant(word, 24 << 20);
        let last = Offset::Bytes((6 << 20) - 8);
        let block = b.call_one(map, &[bytes]);
        b.call(huge_pages, &[block, none, bytes]);
        let value = b.constant(word, 40);
        b.store(Width::Word, block, Offset::Words(0), value);
        let value = b.constant(word, 2);
        b.store(Width::Word, block, last, value);
        let grown = b.call_one(remap, &[block, bytes, more]);
        b.call(huge_pages, &[grown, bytes, more]);
        let grown = b.call_one(remap, &[grown, more, most]);
        b.call(huge_pages, &[grown, more, most]);
        let mut sum = b.load(Width::Word, grown, Offset::Words(0));
        let fresh = [6 << 20, 8 << 20, 10 << 20, 12 << 20, 16 << 20, 20 << 20];
        for offset in std::iter::once(last).chain(fresh.map(Offset::Bytes)) {
            let read = b.load(Width::Word, grown, offset);
            sum = b.binary(ir::Binary::Add, sum, read);
        }
        b.call(unmap, &[grown, most]);
        b.ret(&[sum]);
    });
    assert_eq!(shared::execute(&program).0, 42);
}
