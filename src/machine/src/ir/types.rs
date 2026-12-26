//! Checks the types of cells and buffers across a whole program. Enter through
//! [`check`].
//!
//! A shape only gives the layout of an object. The types of its fields come
//! from the values that it is built with. So the check is that all objects
//! with the same type, tag and shape agree: each leaf always holds values of
//! one type, or of members of one slot type.
//!
//! A slot type stands for two or more types that are built, either all cells
//! or all buffers. No cell is built with a slot type. A buffer read from a
//! slot and then grown keeps the slot type as its class, since it still
//! belongs to one of the members.
//!
//! Reads are not checked. Two constructors of a type can have the same layout
//! but hold different types in the same leaf. For example, a JSON value can
//! hold a string or an array there. A read doesn't say which constructor it
//! expects, and the program may never build that one.

use rustc_hash::FxHashMap as HashMap;

use super::{
    BufferInsertion, BufferReplacement, Class, Holds, Op, Program, ShapeId, TypeId, ValueId,
};

/// Checks the classes, shapes and slot types of `program`, and the objects
/// that it builds.
///
/// # Errors
/// Describes the first disagreement.
pub(super) fn check(program: &Program) -> Result<(), String> {
    for &class in program.classes.iter().chain(&program.signature) {
        named(program, class)?;
    }
    if let Some(leaf) = program.shaped.iter().find(|leaf| leaf.erased() != **leaf) {
        return Err(format!("a shape's leaf {leaf:?} names a type"));
    }
    for ty in program.type_ids() {
        slot(program, ty)?;
    }
    let mut built = Built::default();
    for function in program.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for (op, results) in program.walk_within(body) {
            built
                .op(program, *op, results)
                .map_err(|error| format!("in {}, {error}", program.name(function.name)))?;
        }
    }
    Ok(())
}

/// Checks that a cell or buffer class names a declared type of the same kind.
fn named(program: &Program, class: Class) -> Result<(), String> {
    let (ty, buffer) = match class {
        Class::Cell(ty) => (ty, false),
        Class::Buffer(ty) => (ty, true),
        Class::Natural | Class::Word | Class::Bounded(_) | Class::Address | Class::Frame(_) => {
            return Ok(());
        }
    };
    match program.types.get(ty) {
        Some(declared) if matches!(declared.holds, Holds::Elements(_)) == buffer => Ok(()),
        Some(declared) => Err(format!("{class:?} names `{}`", declared.name)),
        None => Err(format!("{class:?} names no type")),
    }
}

/// Checks that a slot type has at least two members, and that each is a type
/// that is built and holds the same kind of object as the slot.
fn slot(program: &Program, ty: TypeId) -> Result<(), String> {
    let declared = program.type_(ty);
    if declared.members.is_empty() {
        return Ok(());
    }
    let built = |&member: &TypeId| {
        program
            .types
            .get(member)
            .is_some_and(|member| member.members.is_empty() && member.holds == declared.holds)
    };
    if declared.members.len() < 2 || !declared.members.iter().all(built) {
        return Err(format!(
            "the slot type `{}` is not of two types built, of its kind",
            declared.name
        ));
    }
    Ok(())
}

/// Returns whether one leaf can hold both `a` and `b`. They must be the same
/// class, or there must be one slot type that an object of either may belong
/// to.
///
/// Not every object of `a` or `b` has to be of that type. Code that knows what
/// a wider slot holds may read it as a narrower class.
fn share_a_slot(program: &Program, a: Class, b: Class) -> bool {
    let (Some(first), Some(second)) = (a.object_type(), b.object_type()) else {
        return a == b;
    };
    let types = &program.types;
    let holds_both = |slot: TypeId| types.overlap(first, slot) && types.overlap(second, slot);
    a == b || a.is_cell() == b.is_cell() && program.type_ids().any(holds_both)
}

/// The class with the names of the types its objects may be of.
fn spelled(program: &Program, class: Class) -> String {
    let Some(ty) = class.object_type() else {
        return format!("{class:?}");
    };
    let members = program.types.members(&ty).iter();
    let names: Vec<_> = members.map(|&ty| &*program.type_(ty).name).collect();
    format!("{class:?} of `{}`", names.join(" | "))
}

/// A leaf of an object, identified by the object's type, tag and shape. The
/// elements of a buffer have no tag.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Leaf {
    ty: TypeId,
    tag: Option<u32>,
    shape: ShapeId,
    index: u32,
}

/// The class that each leaf was first built with.
#[derive(Default)]
struct Built {
    held: HashMap<Leaf, Class>,
}

impl Built {
    fn op(&mut self, p: &Program, op: Op, results: &[ValueId]) -> Result<(), String> {
        let (tag, shape, values) = match op {
            Op::Cell { tag, fields, shape } => (Some(tag), shape, p.values(fields)),
            Op::BufferPush { operands, shape } | Op::BufferAppend { operands, shape } => (
                None,
                shape,
                BufferInsertion::read(p.values(operands)).fields,
            ),
            Op::BufferReplace { operands, shape } => (
                None,
                shape,
                BufferReplacement::read(p.values(operands)).fields,
            ),
            _ => return Ok(()),
        };
        let ty = p
            .class(results[0])
            .object_type()
            .expect("validation found a cell or a buffer here");
        if tag.is_some() && !p.type_(ty).members.is_empty() {
            return Err(format!(
                "a cell is built as the slot type `{}`",
                p.type_(ty).name
            ));
        }
        for (index, &value) in (0..).zip(values) {
            let leaf = Leaf {
                ty,
                tag,
                shape,
                index,
            };
            self.holds(p, leaf, p.class(value))?;
        }
        Ok(())
    }

    /// Records that an object holds a value of `class` at `leaf`, and checks
    /// this against the objects seen before.
    fn holds(&mut self, p: &Program, leaf: Leaf, class: Class) -> Result<(), String> {
        if !class.is_object() {
            return Ok(());
        }
        match *self.held.entry(leaf).or_insert(class) {
            held if share_a_slot(p, held, class) => Ok(()),
            held => Err(format!(
                "`{}` is built holding {} and {} at leaf {} of {:?}",
                p.type_(leaf.ty).name,
                spelled(p, held),
                spelled(p, class),
                leaf.index,
                leaf.shape
            )),
        }
    }
}
