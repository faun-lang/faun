use num_bigint::BigUint;

use super::super::{Config, Error, RejectHost, evaluate};
use crate::ir::{self, Class, Offset, Returns, Width};

#[path = "../../../tests/support/system_memory.rs"]
mod fixture;

fn run(program: &ir::Program) -> Result<Vec<BigUint>, Error> {
    let evaluation = evaluate(
        program,
        program.entry(),
        &[],
        Config::default(),
        &mut RejectHost,
    )?;
    Ok(evaluation.returned().expect("a return").to_vec())
}

#[test]
fn keeps_each_memory_promise() {
    let returned = run(&fixture::every_memory_routine());
    assert_eq!(returned, Ok(vec![BigUint::from(fixture::KEPT_PROMISES)]));
}

/// Read the last word of a page mapped, after unmapping `unmapped` bytes
/// of it where there are some.
fn read_mapped(unmapped: Option<u64>) -> ir::Program {
    let (mut program, main) = ir::Program::new("main");
    let (address, word) = (Class::Address, Class::Word);
    let map = program.external("map", &[word], Returns::Values(&[address]));
    let unmap = program.external("unmap", &[address, word], Returns::Values(&[]));
    program.define(main, |b, _| {
        let bytes = b.constant(word, 4096);
        let mapped = b.call_one(map, &[bytes]);
        if let Some(unmapped) = unmapped {
            let unmapped = b.constant(word, unmapped);
            b.call(unmap, &[mapped, unmapped]);
        }
        let read = b.load(Width::Word, mapped, Offset::Bytes(4088));
        b.ret(&[read]);
    });
    program
}

#[test]
fn reads_zeros_from_a_mapping_until_it_is_unmapped() {
    assert_eq!(run(&read_mapped(None)), Ok(vec![BigUint::from(0u8)]));
    assert_eq!(run(&read_mapped(Some(4096))), Err(Error::InvalidMemory));
}

#[test]
fn rejects_an_unmap_of_more_than_the_mapping() {
    assert_eq!(run(&read_mapped(Some(8192))), Err(Error::InvalidMemory));
}

/// What has been done to the page of a reservation that is read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Page {
    Reserved,
    Committed,
    Decommitted,
}

fn read_reserved(page: Page) -> ir::Program {
    let (mut program, main) = ir::Program::new("main");
    let (address, word) = (Class::Address, Class::Word);
    let reserve = program.external("reserve", &[word], Returns::Values(&[address]));
    let commit = program.external("commit", &[address, word], Returns::Values(&[word]));
    let decommit = program.external("decommit", &[address, word], Returns::Values(&[]));
    program.define(main, |b, _| {
        let bytes = b.constant(word, 1 << 20);
        let at = b.call_one(reserve, &[bytes]);
        let one = b.constant(word, 4096);
        if page != Page::Reserved {
            b.call(commit, &[at, one]);
        }
        if page == Page::Decommitted {
            b.call(decommit, &[at, one]);
        }
        let read = b.load(Width::Word, at, Offset::Bytes(4088));
        b.ret(&[read]);
    });
    program
}

#[test]
fn reads_a_reserved_page_only_while_it_is_committed() {
    let zero = Ok(vec![BigUint::from(0u8)]);
    assert_eq!(run(&read_reserved(Page::Committed)), zero);
    assert_eq!(
        run(&read_reserved(Page::Reserved)),
        Err(Error::InvalidMemory)
    );
    assert_eq!(
        run(&read_reserved(Page::Decommitted)),
        Err(Error::InvalidMemory)
    );
}
