use super::{Class, Holds, Program, TypeId, validate};

/// A program whose entry builds a cell of type `Parent` holding a cell of
/// type `A`, and reads that leaf back as `read`, which names `A` as the
/// type numbered 1 and a buffer type as the type numbered 2.
fn read_back(read: fn(TypeId) -> Class) -> Result<(), String> {
    let (mut p, main) = Program::new("main");
    let [parent, a] = ["Parent", "A"].map(|name| p.declare_type(name, Holds::Cells));
    let list = p.declare_type("List(A)", Holds::Elements);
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

/// The arm of a constructor the program never builds may read its fields
/// as any type: another constructor laid out alike may hold another.
#[test]
fn accepts_field_read_as_a_type_no_constructor_built_holds() {
    assert_eq!(read_back(|_| Class::Cell(TypeId(0))), Ok(()));
}

#[test]
fn rejects_cell_leaf_read_as_a_buffer() {
    let error = read_back(|_| Class::Buffer(TypeId(2))).unwrap_err();
    assert!(error.contains("read from a leaf of Cell"), "{error}");
}

/// A cell of type `Parent` with tag 0 holding an `A`, and one with tag
/// `second` holding a `B`, laid out alike.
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

/// A JSON value's string and array are laid out alike and hold buffers of
/// two types.
#[test]
fn accepts_constructors_laid_out_alike_holding_two_types() {
    assert_eq!(two_constructors(1), Ok(()));
}

#[test]
fn rejects_constructor_built_holding_two_types() {
    let error = two_constructors(0).unwrap_err();
    assert!(
        error.contains("built holding Cell(1) and Cell(2)"),
        "{error}"
    );
}

/// Two types laid out alike share a shape, and each holds its own.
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
    let elements = p.declare_type("List(A)", Holds::Elements);
    p.define(main, |b, _| {
        let leaf = b.shape(&[]);
        b.cell(elements, 0, leaf, &[]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });
    let error = validate(&p).unwrap_err();
    assert!(error.contains("names `List(A)`"), "{error}");
}
