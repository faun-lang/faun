//! The types of cells and buffers, checked across a whole program. Enter
//! through [`check`].
//!
//! A shape says how an object is laid out, and keeps no type; the values a
//! cell is built from say what it holds. So what one type's objects hold is
//! checked by agreement: every object of a type and tag built at one shape
//! holds values of one type at each leaf, or of members of one slot type.
//!
//! A slot type is two or more types that are built, all of cells or all of
//! buffers. No cell is built as one. A buffer grown from a buffer read from
//! a slot is one of the slot's members, as that was, and keeps its class.
//!
//! A read is not checked against what is built. Two constructors of one
//! type may be laid out alike and hold two types at one leaf, as a JSON
//! value's string and array do, and a read does not say which constructor
//! it reads; a program need not build the one an arm reads.

use rustc_hash::FxHashMap as HashMap;

use super::{Class, Holds, Op, Program, ShapeId, TypeId, ValueId};

/// Check that every class names a type of the program that holds what the
/// class says, that no shape names one, that every slot type is of types
/// built, that no cell is built as one, and that every object of a type
/// and tag is built holding one type at each leaf of each shape.
///
/// # Errors
/// Names the first disagreement.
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

/// That a cell or buffer class names a type of `program`, of cells or of
/// elements as it should.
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

/// That `ty`, where it is a slot type, has two members or more, each a
/// type that is built, holding what the slot does.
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

/// Whether one leaf may hold both `a` and `b`: they are one class, or an
/// object of either may be one of a single slot type. Either may be read from
/// a wider slot, by code that knows what it holds there, so it need not be of
/// that type whatever it holds.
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

/// Where an object holds a value: the object's type, its tag if a cell (a
/// buffer's elements have none), the shape it is laid out as, and the leaf.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Leaf {
    ty: TypeId,
    tag: Option<u32>,
    shape: ShapeId,
    index: u32,
}

/// What each object built holds at each leaf.
#[derive(Default)]
struct Built {
    held: HashMap<Leaf, Class>,
}

impl Built {
    fn op(&mut self, p: &Program, op: Op, results: &[ValueId]) -> Result<(), String> {
        let (object, tag, shape, values) = match op {
            Op::Cell { tag, fields, shape } => (results[0], Some(tag), shape, p.values(fields)),
            Op::BufferPush { operands, shape } | Op::BufferAppend { operands, shape } => {
                (results[0], None, shape, &p.values(operands)[3..])
            }
            Op::BufferReplace { operands, shape } => {
                (results[0], None, shape, &p.values(operands)[4..])
            }
            _ => return Ok(()),
        };
        let ty = p
            .class(object)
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

    /// Note that an object holds a value of `class` at `leaf`, as every
    /// object built alike does, or as a slot type says both may.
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
