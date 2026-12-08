use super::{Built, Families};
use crate::ir::test_support::{self, BUFFERS, CELLS};
use crate::ir::{BufferPosition, BufferSlice, Class, Program, ValueId};

/// Two cells built of the same shapes, each returned by a function of its
/// own, and what `meet` makes of them in `main`.
fn two_trees(
    meet: fn(&mut crate::ir::Builder<'_>, [ValueId; 2]) -> ValueId,
) -> (Program, [ValueId; 3]) {
    let (mut source, main) = test_support::program_with_params("main", &[("which", Class::Word)]);
    let mut seen = [ValueId::at(0); 3];
    let makers = ["expr", "named"].map(|name| {
        let maker = source.declare(name, &[], &[Class::Cell(CELLS)]);
        source.define(maker, |b, _| {
            let number = b.shape(&[Class::Word]);
            let pair = b.shape(&[Class::Cell(CELLS), Class::Cell(CELLS)]);
            let three = b.constant(Class::Word, 3);
            let leaf = b.cell(CELLS, 0, number, &[three]);
            let node = b.cell(CELLS, 1, pair, &[leaf, leaf]);
            b.ret(&[node]);
        });
        maker
    });
    source.define(main, |b, _| {
        let trees = makers.map(|maker| b.call_one(maker, &[]));
        let joined = meet(b, trees);
        seen = [trees[0], trees[1], joined];
        let tag = b.cell_tag(joined);
        b.ret(&[tag]);
    });
    (source, seen)
}

#[test]
fn keeps_cells_apart_where_their_values_never_meet() {
    let (source, [expr, named, _]) = two_trees(|_, trees| trees[0]);
    let families = Families::of(&source, &|_| false);
    assert_ne!(families.of_value(expr), families.of_value(named));
}

#[test]
fn joins_cells_a_branch_yields_either_of() {
    let (source, [expr, named, met]) = two_trees(|b, trees| {
        let which = b.constant(Class::Word, 1);
        b.if_(
            which,
            &[Class::Cell(CELLS)],
            |b| b.yield_(&[trees[0]]),
            |b| b.yield_(&[trees[1]]),
        )[0]
    });
    let families = Families::of(&source, &|_| false);
    let family = families.of_value(met);
    assert_eq!(families.of_value(expr), family);
    assert_eq!(families.of_value(named), family);
}

/// A value that is one of two shapes built with tag 0 gives each a
/// variant; one of a tag built of one shape has none.
#[test]
fn numbers_the_shapes_one_tag_is_built_of() {
    let (mut source, main) = test_support::program_with_params("main", &[("which", Class::Word)]);
    let mut seen = None;
    source.define(main, |b, args| {
        let number = b.shape(&[Class::Word]);
        let leaf = b.shape(&[Class::Natural]);
        let three = b.constant(Class::Word, 3);
        let either = b.if_(
            args[0],
            &[Class::Cell(CELLS)],
            |b| {
                let cell = b.cell(CELLS, 0, number, &[three]);
                b.yield_(&[cell]);
            },
            |b| {
                let natural = b.constant(Class::Natural, 3);
                let cell = b.cell(CELLS, 0, leaf, &[natural]);
                b.yield_(&[cell]);
            },
        )[0];
        let wrapped = b.cell(CELLS, 1, number, &[three]);
        seen = Some((either, wrapped, number, leaf));
        let tag = b.cell_tag(either);
        b.ret(&[tag]);
    });
    let (either, wrapped, number, leaf) = seen.unwrap();
    let families = Families::of(&source, &|_| false);
    let family = families.of_value(either);
    let variant = |shape| families.variant(family, Built { tag: 0, shape });
    assert_eq!([variant(number), variant(leaf)], [0, 1]);
    let alone = Built {
        tag: 1,
        shape: number,
    };
    assert!(!families.has_variants(families.of_value(wrapped), alone));
    assert_eq!(families.greatest_variant(), 1);
}

/// Cells of two types each in a list of their own are given up by one
/// routine, as a buffer's descriptor serves every buffer of its shape.
#[test]
fn joins_every_cell_a_buffer_holds() {
    let (source, [expr, named, _]) = two_trees(|b, trees| {
        let element = b.shape(&[Class::Cell(CELLS)]);
        let zero = b.constant(Class::Word, 0);
        let mut first = trees[0];
        for tree in trees {
            let empty = b.buffer_empty(BUFFERS, element);
            let list = b.buffer_push(BufferSlice::new(empty, zero, zero), element, &[tree]);
            first = b.buffer_field(Class::Cell(CELLS), element, BufferPosition::from(list), 0);
        }
        first
    });
    let families = Families::of(&source, &|_| false);
    let held = families.held().expect("a list holds cells");
    assert_eq!(families.of_value(expr), held);
    assert_eq!(families.of_value(named), held);
}
