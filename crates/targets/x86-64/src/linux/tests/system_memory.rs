use super::shared;
use faun_machine::ir;

#[path = "../../../../../machine/tests/support/system_memory.rs"]
mod fixture;

#[test]
fn keeps_each_memory_promise() {
    let (status, _) = shared::execute(&fixture::every_memory_routine());
    assert_eq!(u64::try_from(status), Ok(fixture::KEPT_PROMISES));
}

#[test]
fn large_mappings_keep_their_address_result_and_contents_after_advice() {
    use ir::{Class, Offset, Program, Returns, Width};
    let (mut program, main) = Program::new("main");
    let address = Class::Address;
    let word = Class::Word;
    let map = program.external("map", &[word], Returns::Values(&[address]));
    let remap = program.external("remap", &[address, word, word], Returns::Values(&[address]));
    let unmap = program.external("unmap", &[address, word], Returns::Values(&[]));
    program.define(main, |b, _| {
        let bytes = b.constant(word, 2 << 20);
        let more = b.constant(word, 4 << 20);
        let block = b.call_one(map, &[bytes]);
        let value = b.constant(word, 42);
        b.store(Width::Word, block, Offset::Words(0), value);
        let grown = b.call_one(remap, &[block, bytes, more]);
        let kept = b.load(Width::Word, grown, Offset::Words(0));
        b.call(unmap, &[grown, more]);
        b.ret(&[kept]);
    });
    assert_eq!(shared::execute(&program).0, 42);
}
