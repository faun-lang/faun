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

/// Maps a page and reads its last word. If `unmapped` is set, unmaps that many
/// bytes of the page first.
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
fn unmaps_part_of_a_mapping() {
    let (mut program, main) = ir::Program::new("main");
    let (address, word) = (Class::Address, Class::Word);
    let map = program.external("map", &[word], Returns::Values(&[address]));
    let unmap = program.external("unmap", &[address, word], Returns::Values(&[]));
    program.define(main, |b, _| {
        let bytes = b.constant(word, 3 * 4096);
        let mapped = b.call_one(map, &[bytes]);
        let page = b.constant(word, 4096);
        let second = b.binary(ir::Binary::Add, mapped, page);
        b.call(unmap, &[second, page]);
        b.ret(&[page]);
    });
    let evaluation = evaluate(&program, main, &[], Config::default(), &mut RejectHost).unwrap();
    let left: Vec<_> = evaluation.mappings.into_iter().collect();
    let [(first, _), (third, _)] = left.as_slice() else {
        panic!("two pages are left: {left:?}")
    };
    assert_eq!(third - first, 2 * 4096);
}

#[test]
fn rejects_an_unmap_of_more_than_the_mapping() {
    assert_eq!(run(&read_mapped(Some(8192))), Err(Error::InvalidMemory));
}
