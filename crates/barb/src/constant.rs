//! Constants use a self-delimiting structural encoding.
//!
//! Constants share one byte buffer and refer to ranges within it.
//! A `Nat` spine reduces to a count with logarithmic encoded size.
//! Machine IR chooses the target layout.

use num_bigint::BigUint;

#[cfg(test)]
use super::Program;
use super::types::{TypeInfo, TypeShape};
use super::{CtorId, TypeId};

mod checked;
mod pool;
mod view;
pub use checked::ConstructionError;
pub(super) use checked::DecodeError;
pub(super) use pool::ConstantPool;
pub use view::{Constant, ConstantView, ConstructorView, NaturalView, SpineView, TooWide};
pub(super) use view::{DecodedConstructor, natural_size};

/// Only the codec may construct this validated value.
#[derive(Clone, Debug)]
pub(super) struct OwnedConstant {
    owner: TypeId,
    bytes: Vec<u8>,
}

impl OwnedConstant {
    pub(super) const fn owner(&self) -> TypeId {
        self.owner
    }
    pub(super) fn encoded(&self) -> &[u8] {
        &self.bytes
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shape {
    /// Only `cons` has fields, with the rest at `recursive`.
    Spine {
        nil: CtorId,
        cons: CtorId,
        recursive: usize,
    },
    Tagged,
}

/// This constructor tree has yet to be encoded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Value(pub CtorId, pub Vec<Self>);

pub(super) fn shape(types: TypeInfo<'_>, id: TypeId) -> Shape {
    match types.shape(id) {
        TypeShape::Natural {
            empty,
            push,
            recursive,
        }
        | TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        }
        | TypeShape::Spine {
            empty,
            push,
            recursive,
        } => Shape::Spine {
            nil: empty,
            cons: push,
            recursive,
        },
        TypeShape::Uninhabited
        | TypeShape::Unit { .. }
        | TypeShape::Wrapper { .. }
        | TypeShape::Product { .. }
        | TypeShape::Enumeration
        | TypeShape::Sum => Shape::Tagged,
    }
}

/// The caller must validate the constructor tree before encoding it.
fn encode(types: TypeInfo<'_>, id: TypeId, value: &Value, out: &mut Vec<u8>) {
    match shape(types, id) {
        Shape::Spine {
            nil,
            cons,
            recursive,
        } => {
            // Two passes avoid allocating a temporary chain of references.
            let mut count = 0u64;
            let mut rest = value;
            while rest.0 == cons {
                count += 1;
                rest = &rest.1[recursive];
            }
            assert_eq!(rest.0, nil, "a spine ends in its empty constructor");
            let count = u32::try_from(count).expect("a spine within 4G");
            leb128(u64::from(count), out);
            let mut rest = value;
            while rest.0 == cons {
                for (at, field) in rest.1.iter().enumerate() {
                    if at != recursive {
                        encode(types, types.fields(cons)[at], field, out);
                    }
                }
                rest = &rest.1[recursive];
            }
        }
        Shape::Tagged => {
            if types.ctors(id).len() > 1 {
                leb128(u64::from(types.tag(value.0)), out);
            }
            for (field, at) in value.1.iter().zip(types.fields(value.0)) {
                encode(types, *at, field, out);
            }
        }
    }
}

/// Tests use this independent tree decoder as an oracle.
#[cfg(test)]
pub(super) fn decode(program: &Program, id: TypeId, bytes: &[u8]) -> (Value, usize) {
    match shape(program.type_info(), id) {
        Shape::Spine {
            nil,
            cons,
            recursive,
        } => decode_spine(program, bytes, nil, cons, recursive),
        Shape::Tagged => decode_tagged(program, id, bytes),
    }
}

#[cfg(test)]
fn decode_spine(
    program: &Program,
    bytes: &[u8],
    nil: CtorId,
    cons: CtorId,
    recursive: usize,
) -> (Value, usize) {
    let (count, mut at) = unleb128(bytes);
    let fields = program.fields(cons);
    let mut elements = Vec::new();
    for _ in 0..count {
        let mut element = Vec::new();
        for (index, field) in fields.iter().enumerate() {
            if index == recursive {
                element.push(Value(nil, Vec::new()));
            } else {
                let (value, took) = decode(program, *field, &bytes[at..]);
                element.push(value);
                at += took;
            }
        }
        elements.push(element);
    }
    let mut value = Value(nil, Vec::new());
    for mut element in elements.into_iter().rev() {
        element[recursive] = value;
        value = Value(cons, element);
    }
    (value, at)
}

#[cfg(test)]
fn decode_tagged(program: &Program, id: TypeId, bytes: &[u8]) -> (Value, usize) {
    let mut at = 0;
    let ctor = if program.type_(id).constructors().len() > 1 {
        let (tag, took) = unleb128(bytes);
        at += took;
        program.ctor_at(id, u32::try_from(tag).expect("a tag within 4G"))
    } else {
        program.ctor_at(id, 0)
    };
    let mut fields = Vec::with_capacity(program.fields(ctor).len());
    for index in 0..program.fields(ctor).len() {
        let field = program.fields(ctor)[index];
        let (value, took) = decode(program, field, &bytes[at..]);
        fields.push(value);
        at += took;
    }
    (Value(ctor, fields), at)
}

/// The header may encode a value larger than a machine integer.
fn header_bytes(bytes: &[u8]) -> Option<&[u8]> {
    let end = bytes.iter().position(|byte| byte & 0x80 == 0)?;
    Some(&bytes[..=end])
}

pub(super) fn read_natural(bytes: &[u8]) -> (BigUint, usize) {
    if let (Some(value), took) = read_u64(bytes) {
        return (BigUint::from(value), took);
    }
    let header = header_bytes(bytes).expect("a terminated number");
    let digits: Vec<u8> = header.iter().map(|byte| byte & 0x7f).collect();
    (
        BigUint::from_radix_le(&digits, 128).expect("base 128 digits"),
        header.len(),
    )
}

pub(super) fn write_natural(value: &BigUint, out: &mut Vec<u8>) {
    if let Ok(value) = u64::try_from(value) {
        return leb128(value, out);
    }
    let digits = value.to_radix_le(128);
    for (at, digit) in digits.iter().enumerate() {
        out.push(if at + 1 == digits.len() {
            *digit
        } else {
            *digit | 0x80
        });
    }
}

/// Encoding a number directly avoids constructing a unary chain.
pub(super) fn write_number(value: u64, out: &mut Vec<u8>) {
    leb128(value, out);
}

fn leb128(mut value: u64, out: &mut Vec<u8>) {
    loop {
        let byte = u8::try_from(value & 0x7F).expect("seven bits");
        value >>= 7;
        if value == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

// The header must terminate even if the value overflows.
// Zero padding is valid, so header length alone cannot prove overflow.
fn read_u64(bytes: &[u8]) -> (Option<u64>, usize) {
    let header = header_bytes(bytes).expect("a terminated number");
    let value = header.iter().rev().try_fold(0u64, |value, byte| {
        value.checked_mul(128)?.checked_add(u64::from(byte & 0x7f))
    });
    (value, header.len())
}

#[cfg(test)]
fn unleb128(bytes: &[u8]) -> (u64, usize) {
    let (value, took) = read_u64(bytes);
    (
        value.expect("a constructor count small enough to materialize"),
        took,
    )
}
