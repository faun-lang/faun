//! The types of cells and buffers, checked across a whole program. Enter
//! through [`check`].
//!
//! A shape says how an object is laid out, and keeps no type; the values a
//! cell is built from say what it holds. So what one type's objects hold is
//! checked by agreement: every object of a type and tag built at one shape
//! holds values of one type at each leaf.
//!
//! A read is not checked against what is built. Two constructors of one
//! type may be laid out alike and hold two types at one leaf, as a JSON
//! value's string and array do, and a read does not say which constructor
//! it reads; a program need not build the one an arm reads.

use std::collections::HashMap;

use super::{Class, Holds, Op, Program, ShapeId, TypeId, ValueId};

/// Check that every class names a type of the program that holds what the
/// class says, that no shape names one, and that every object of a type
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
    let mut built = Built::default();
    for body in program.functions().iter().filter_map(super::Function::body) {
        for (op, results) in program.walk_within(body) {
            built.op(program, *op, results)?;
        }
    }
    Ok(())
}

/// That a cell or buffer class names a type of `program`, of cells or of
/// elements as it should.
fn named(program: &Program, class: Class) -> Result<(), String> {
    let (ty, holds) = match class {
        Class::Cell(ty) => (ty, Holds::Cells),
        Class::Buffer(ty) => (ty, Holds::Elements),
        Class::Natural | Class::Word | Class::Bounded(_) | Class::Address | Class::Frame(_) => {
            return Ok(());
        }
    };
    match program.types.get(ty) {
        Some(declared) if declared.holds == holds => Ok(()),
        Some(declared) => Err(format!("{class:?} names `{}`", declared.name)),
        None => Err(format!("{class:?} names no type")),
    }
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
                let operands = p.values(operands);
                (operands[0], None, shape, &operands[3..])
            }
            Op::BufferReplace { operands, shape } => {
                let operands = p.values(operands);
                (operands[0], None, shape, &operands[4..])
            }
            _ => return Ok(()),
        };
        let ty = p
            .class(object)
            .object_type()
            .expect("validation found a cell or a buffer here");
        for (index, &value) in (0..).zip(values) {
            let class = p.class(value);
            if !class.is_object() {
                continue;
            }
            let leaf = Leaf {
                ty,
                tag,
                shape,
                index,
            };
            match *self.held.entry(leaf).or_insert(class) {
                held if held == class => {}
                held => {
                    return Err(format!(
                        "`{}` is built holding {held:?} and {class:?} at leaf {index} of {shape:?}",
                        p.type_(ty).name
                    ));
                }
            }
        }
        Ok(())
    }
}
