use super::{Class, Holds, Program, TypeId};

/// Validates the program and always checks its types. [`super::validate`]
/// checks types only with debug assertions, so without this these tests would
/// fail in a release build.
fn validate(program: &Program) -> Result<(), String> {
    super::validate(program)?;
    super::types::check(program)
}

/// A program that builds a cell of type `A` inside a cell of type `Parent`, and
/// reads it back with the class `read` returns. `read` receives the ID of `A`,
/// which is 1. The type with ID 2 is a list.
fn read_back(read: fn(TypeId) -> Class) -> Result<(), String> {
    let (mut p, main) = Program::new("main");
    let [parent, a] = ["Parent", "A"].map(|name| p.declare_type(name, Holds::Cells));
    let list = p.declare_type("List(A)", Holds::Elements(crate::ir::ListForm::Slice));
    assert_eq!([a, list], [TypeId(1), TypeId(2)]);
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        let child = b.cell(a, 0, leaf, &[]);
        let holder = b.shape(&[Class::Cell(a)]);
        let cell = b.cell(parent, 0, holder, &[child]);
        b.cell_field(read(TypeId(1)), holder, cell, 0);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    validate(&p)
}

#[test]
fn accepts_field_read_as_the_type_built() {
    assert_eq!(read_back(Class::Cell), Ok(()));
}

/// Reading a field as a type that no built constructor holds is accepted. The
/// code may be the arm of another constructor with the same layout, which the
/// program never builds.
#[test]
fn accepts_field_read_as_a_type_no_constructor_built_holds() {
    assert_eq!(read_back(|_| Class::Cell(TypeId(0))), Ok(()));
}

#[test]
fn rejects_cell_leaf_read_as_a_buffer() {
    let error = read_back(|_| Class::Buffer(TypeId(2))).unwrap_err();
    assert!(error.contains("read from a leaf of Cell"), "{error}");
}

/// A program that builds two cells of type `Parent` with the same layout. One
/// has tag 0 and holds an `A`, and the other has the tag `second` and holds a
/// `B`.
fn two_constructors(second: u32) -> Result<(), String> {
    let (mut p, main) = Program::new("main");
    let [parent, a, b_type] = ["Parent", "A", "B"].map(|name| p.declare_type(name, Holds::Cells));
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        let holder = b.shape(&[Class::Cell(a)]);
        let first = b.cell(a, 0, leaf, &[]);
        b.cell(parent, 0, holder, &[first]);
        let other = b.cell(b_type, 0, leaf, &[]);
        b.cell(parent, second, holder, &[other]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    validate(&p)
}

/// For example, the string and the array of a JSON value have the same layout
/// but hold buffers of two types.
#[test]
fn accepts_constructors_laid_out_alike_holding_two_types() {
    assert_eq!(two_constructors(1), Ok(()));
}

#[test]
fn rejects_constructor_built_holding_two_types() {
    let error = two_constructors(0).unwrap_err();
    assert!(
        error.contains("built holding Cell(1) of `A` and Cell(2) of `B`"),
        "{error}"
    );
}

/// Two types with the same layout share a shape, but each can hold a different
/// type.
#[test]
fn accepts_types_sharing_a_shape() {
    let (mut p, main) = Program::new("main");
    let [a, b_type, child] = ["A", "B", "Child"].map(|name| p.declare_type(name, Holds::Cells));
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        let inner = b.cell(child, 0, leaf, &[]);
        let holder = b.shape(&[Class::Cell(child)]);
        b.cell(a, 0, holder, &[inner]);
        let other = b.cell(b_type, 0, leaf, &[]);
        let holder_of_b = b.shape(&[Class::Cell(b_type)]);
        assert_eq!(holder, holder_of_b, "a shape is a layout");
        b.cell(b_type, 1, holder_of_b, &[other]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    assert_eq!(validate(&p), Ok(()));
}

#[test]
fn rejects_cell_passed_where_another_type_is_taken() {
    let (mut p, main) = Program::new("main");
    let [a, b_type] = ["A", "B"].map(|name| p.declare_type(name, Holds::Cells));
    let take = p.declare("take", &[Class::Cell(b_type)], &[Class::Word]);
    p.define(take, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        let cell = b.cell(a, 0, leaf, &[]);
        let status = b.call_one(take, &[cell]);
        b.ret(&[status]);
    });
    let error = validate(&p).unwrap_err();
    assert!(error.contains("Cell(0) read as Cell(1)"), "{error}");
}

#[test]
fn rejects_class_naming_no_type() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        b.cell(TypeId::ERASED, 0, leaf, &[]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    let error = validate(&p).unwrap_err();
    assert!(error.contains("names no type"), "{error}");
}

#[test]
fn rejects_buffer_type_held_by_a_cell() {
    let (mut p, main) = Program::new("main");
    let elements = p.declare_type("List(A)", Holds::Elements(crate::ir::ListForm::Slice));
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        b.cell(elements, 0, leaf, &[]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    let error = validate(&p).unwrap_err();
    assert!(error.contains("names `List(A)`"), "{error}");
}

/// A program that passes a cell of type `passed` to a function whose parameter
/// has type `taken`. Both are indexes into the types `A`, `B`, `C` and the slot
/// type of `A` and `B`, in that order.
fn passed_as(passed: usize, taken: usize) -> Result<(), String> {
    let (mut p, main) = Program::new("main");
    let [a, b_type, c] = ["A", "B", "C"].map(|name| p.declare_type(name, Holds::Cells));
    let types = [a, b_type, c, p.declare_slot(&[a, b_type])];
    let take = p.declare("take", &[Class::Cell(types[taken])], &[Class::Word]);
    let give = p.declare("give", &[], &[Class::Cell(types[passed])]);
    p.define(take, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    p.define(give, |b, _| {
        let leaf = b.shape(&[]);
        let built = b.built_type(types[passed]);
        let cell = b.cell(built, 0, leaf, &[]);
        b.ret(&[cell]);
    });
    p.define(main, |b, _| {
        let cell = b.call_one(give, &[]);
        let status = b.call_one(take, &[cell]);
        b.ret(&[status]);
    });
    validate(&p)
}

#[test]
fn accepts_member_read_as_its_slot_and_slot_read_as_a_member() {
    assert_eq!(passed_as(0, 3), Ok(()));
    assert_eq!(passed_as(3, 1), Ok(()));
}

#[test]
fn rejects_slot_read_as_a_type_not_its_member() {
    let error = passed_as(3, 2).unwrap_err();
    assert!(error.contains("Cell(3) read as Cell(2)"), "{error}");
    let error = passed_as(2, 3).unwrap_err();
    assert!(error.contains("Cell(2) read as Cell(3)"), "{error}");
}

/// A program that builds two cells of type `Parent` with the same tag, one
/// holding an `A` and one a `B`. If `slot` is set, a slot type covers both.
fn one_leaf_holding_two_types(slot: bool) -> Result<(), String> {
    let (mut p, main) = Program::new("main");
    let [parent, a, b_type] = ["Parent", "A", "B"].map(|name| p.declare_type(name, Holds::Cells));
    if slot {
        p.declare_slot(&[a, b_type]);
    }
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        let holder = b.shape(&[Class::Cell(a)]);
        for ty in [a, b_type] {
            let held = b.cell(ty, 0, leaf, &[]);
            b.cell(parent, 0, holder, &[held]);
        }
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    validate(&p)
}

#[test]
fn accepts_leaf_built_holding_two_members_of_a_slot() {
    assert_eq!(one_leaf_holding_two_types(true), Ok(()));
    assert!(one_leaf_holding_two_types(false).is_err());
}

/// A cell of type `Parent` built holding an `A` and then what a slot of `B`
/// and `C` does, where `outer` says whether a slot type has all three.
fn leaf_holding_a_slot(outer: bool) -> Result<(), String> {
    let (mut p, main) = Program::new("main");
    let [parent, a, b_type, c] =
        ["Parent", "A", "B", "C"].map(|name| p.declare_type(name, Holds::Cells));
    let inner = p.declare_slot(&[b_type, c]);
    if outer {
        p.declare_slot(&[a, b_type, c]);
    }
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        let holder = b.shape(&[Class::Cell(a)]);
        let first = b.cell(a, 0, leaf, &[]);
        let second = b.cell(b_type, 0, leaf, &[]);
        b.loop_at(&[Class::Cell(inner)], &[second], &[], |b, held| {
            b.cell(parent, 0, holder, &[held[0]]);
            b.break_(&[]);
        });
        b.cell(parent, 0, holder, &[first]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    validate(&p)
}

#[test]
fn accepts_leaf_built_holding_a_slot_within_its_own() {
    assert_eq!(leaf_holding_a_slot(true), Ok(()));
    assert!(leaf_holding_a_slot(false).is_err());
}

/// A `B` read from a slot of `B` and `C` is still a `B`, as a leaf of either an
/// `A` or a `B` may hold.
#[test]
fn accepts_leaf_built_holding_part_of_a_wider_slot() {
    let (mut p, main) = Program::new("main");
    let [parent, a, b_type, c] =
        ["Parent", "A", "B", "C"].map(|name| p.declare_type(name, Holds::Cells));
    let wider = p.declare_slot(&[b_type, c]);
    p.declare_slot(&[a, b_type]);
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        let holder = b.shape(&[Class::Cell(a)]);
        let first = b.cell(a, 0, leaf, &[]);
        let second = b.cell(b_type, 0, leaf, &[]);
        b.loop_at(&[Class::Cell(wider)], &[second], &[], |b, held| {
            b.cell(parent, 0, holder, &[held[0]]);
            b.break_(&[]);
        });
        b.cell(parent, 0, holder, &[first]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    assert_eq!(validate(&p), Ok(()));
}

#[test]
fn rejects_cell_built_as_a_slot_type() {
    let (mut p, main) = Program::new("main");
    let [a, b_type] = ["A", "B"].map(|name| p.declare_type(name, Holds::Cells));
    let slot = p.declare_slot(&[a, b_type]);
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        b.cell(slot, 0, leaf, &[]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    let error = validate(&p).unwrap_err();
    assert!(
        error.contains("a cell is built as the slot type `A | B`"),
        "{error}"
    );
}

#[test]
fn rejects_slot_type_of_a_cell_and_a_buffer() {
    let (mut p, main) = Program::new("main");
    let a = p.declare_type("A", Holds::Cells);
    let list = p.declare_type("List(A)", Holds::Elements(crate::ir::ListForm::Slice));
    p.declare_slot(&[a, list]);
    p.define(main, |b, _| {
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    let error = validate(&p).unwrap_err();
    assert!(error.contains("slot type `A | List(A)`"), "{error}");
}
