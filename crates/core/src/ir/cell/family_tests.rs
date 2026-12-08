use super::{Built, Families};
use crate::ir::test_support::{self, CELLS};
use crate::ir::{BufferPosition, BufferSlice, Builder, Class, Holds, Program, ValueId};

/// Trees of two types, each built of the same shapes and returned by a
/// function of its own, and what `meet` makes of them in `main`.
fn two_trees(meet: fn(&mut Builder<'_>, [ValueId; 2]) -> ValueId) -> (Program, [ValueId; 3]) {
    let (mut source, main) = Program::new_with_params("main", &[("which", Class::Word)]);
    let mut seen = [ValueId::at(0); 3];
    let makers = ["expr", "named"].map(|name| {
        let ty = source.declare_type(name, Holds::Cells);
        let maker = source.declare(name, &[], &[Class::Cell(ty)]);
        source.define(maker, |b, _| {
            let number = b.shape(&[Class::Word]);
            let pair = b.shape(&[Class::Cell(ty), Class::Cell(ty)]);
            let three = b.constant(Class::Word, 3);
            let leaf = b.cell(ty, 0, number, &[three]);
            let node = b.cell(ty, 1, pair, &[leaf, leaf]);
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
fn keeps_types_apart_where_nothing_joins_them() {
    let (source, [expr, named, _]) = two_trees(|_, trees| trees[0]);
    let families = Families::of(&source, &|_| false);
    assert_ne!(families.of_value(expr), families.of_value(named));
}

/// Two constructors laid out alike hold trees of two types at one leaf,
/// which one routine gives up.
#[test]
fn joins_types_one_leaf_holds() {
    let (source, [expr, named, held]) = two_trees(|b, trees| {
        let pair = b.types().declare("Either", Holds::Cells);
        let holder = b.shape(&[Class::Cell(pair)]);
        b.cell(pair, 0, holder, &[trees[0]]);
        b.cell(pair, 1, holder, &[trees[1]])
    });
    let families = Families::of(&source, &|_| false);
    let family = families.of_value(expr);
    assert_eq!(families.of_value(named), family);
    assert_ne!(families.of_value(held), family);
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

/// Cells of two types each in a list of their own stay apart, and so do
/// the two lists, each of which says what it holds.
#[test]
fn lists_of_two_types_keep_their_cells_apart() {
    let (source, [expr, named, _]) = two_trees(|b, trees| {
        let zero = b.constant(Class::Word, 0);
        let mut first = trees[0];
        for tree in trees {
            let class = b.class(tree);
            let element = b.shape(&[class]);
            let list = b.types().declare("List", Holds::Elements);
            let empty = b.buffer_empty(list, element);
            let list = b.buffer_push(BufferSlice::new(empty, zero, zero), element, &[tree]);
            first = b.buffer_field(class, element, BufferPosition::from(list), 0);
        }
        first
    });
    let families = Families::of(&source, &|_| false);
    assert_ne!(families.of_value(expr), families.of_value(named));
    let lists: std::collections::BTreeSet<_> = (0..source.values_count())
        .map(ValueId::at)
        .filter(|&value| source.class(value).is_buffer())
        .map(|list| families.of_value(list))
        .collect();
    assert_eq!(lists.len(), 2);
    let held: Vec<_> = lists
        .iter()
        .flat_map(|&list| families.elements(list).map(move |shape| (list, shape)))
        .map(|(list, shape)| families.child(list, shape, 0))
        .collect();
    let trees = [expr, named].map(|tree| Some(families.of_value(tree)));
    assert_eq!(held, trees);
}
