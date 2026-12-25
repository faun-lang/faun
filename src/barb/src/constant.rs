//! The encoding of constants as bytes.
//!
//! The encoding of a value shows where it ends. All constants share one buffer
//! and refer to ranges of it. A `Nat` is encoded as its count, so its size is
//! logarithmic. Machine IR chooses the layout on the target.

use std::sync::{Arc, OnceLock};

use num_bigint::BigUint;

#[cfg(test)]
use super::Program;
use super::budget::SHARED_ABOVE;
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

/// A valid encoded value, which only this module can create.
///
/// A long encoding is shared, so copying the value is cheap. The rest of a list
/// refers to the original list, and a list made from an element and a rest
/// refers to the rest. So walking down a list, or building one element by
/// element, takes time proportional to its length. The whole encoding is only
/// written out if something reads all of it.
#[derive(Clone, Debug)]
pub(super) struct OwnedConstant {
    owner: TypeId,
    bytes: Held,
}

/// The bytes of an encoding. A short value is copied when it is split, which
/// costs no more than sharing it. The shortest ones, such as most numbers, are
/// stored inline.
#[derive(Clone, Debug)]
enum Held {
    Inline(u8, [u8; INLINE]),
    Short(Arc<[u8]>),
    Shared(Arc<Encoding>),
}

/// The length of the longest encoding that is stored without an allocation.
const INLINE: usize = 22;

#[derive(Debug)]
enum Encoding {
    Whole(Box<[u8]>),
    /// The last `count` elements of `list`, whose whole encoding is available.
    /// They start at its byte `at`.
    Rest {
        count: u64,
        list: Arc<Self>,
        at: usize,
        whole: OnceLock<Box<[u8]>>,
    },
    /// A list of `count` elements. `head` has the encoded fields of the first
    /// element, and `rest` has the others.
    Linked {
        count: u64,
        head: Box<[u8]>,
        rest: Arc<Self>,
        len: usize,
        whole: OnceLock<Box<[u8]>>,
    },
}

impl Encoding {
    fn encoded(&self) -> &[u8] {
        match self {
            Self::Whole(bytes) => bytes,
            Self::Rest { count, whole, .. } | Self::Linked { count, whole, .. } => whole
                .get_or_init(|| {
                    let mut bytes = Vec::with_capacity(self.len());
                    leb128(*count, &mut bytes);
                    self.write_elements(&mut bytes);
                    bytes.into()
                }),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Whole(bytes) => bytes.len(),
            Self::Rest {
                count, list, at, ..
            } => number_len(*count) + list.encoded().len() - at,
            Self::Linked { len, .. } => *len,
        }
    }

    /// Returns the number of elements, if it fits in 64 bits.
    fn count(&self) -> Option<u64> {
        match self {
            Self::Whole(bytes) => read_u64(bytes).0,
            Self::Rest { count, .. } | Self::Linked { count, .. } => Some(*count),
        }
    }

    /// Writes the elements without the count in front of them.
    fn write_elements(&self, out: &mut Vec<u8>) {
        let mut at = self;
        loop {
            match at {
                Self::Whole(bytes) => {
                    let header = header_bytes(bytes).expect("a validated count").len();
                    return out.extend_from_slice(&bytes[header..]);
                }
                Self::Rest { list, at, .. } => {
                    return out.extend_from_slice(&list.encoded()[*at..]);
                }
                Self::Linked { head, rest, .. } => {
                    out.extend_from_slice(head);
                    at = rest;
                }
            }
        }
    }
}

impl Drop for Encoding {
    /// Drops a long linked list in a loop, because recursion could overflow the
    /// stack.
    fn drop(&mut self) {
        let Self::Linked { rest, .. } = self else {
            return;
        };
        let mut next = std::mem::replace(rest, Arc::new(Self::Whole(Box::default())));
        while let Ok(mut encoding) = Arc::try_unwrap(next) {
            let Self::Linked { rest, .. } = &mut encoding else {
                return;
            };
            next = std::mem::replace(rest, Arc::new(Self::Whole(Box::default())));
        }
    }
}

impl OwnedConstant {
    pub(super) fn new(owner: TypeId, bytes: Vec<u8>) -> Self {
        if bytes.len() <= INLINE {
            return Self::copied(owner, &bytes);
        }
        let bytes = if bytes.len() > SHARED_ABOVE {
            Held::Shared(Arc::new(Encoding::Whole(bytes.into())))
        } else {
            Held::Short(bytes.into())
        };
        Self { owner, bytes }
    }

    pub(super) fn copied(owner: TypeId, bytes: &[u8]) -> Self {
        let Ok(len) = u8::try_from(bytes.len()) else {
            return Self::new(owner, bytes.to_vec());
        };
        if bytes.len() > INLINE {
            return Self::new(owner, bytes.to_vec());
        }
        let mut held = [0; INLINE];
        held[..bytes.len()].copy_from_slice(bytes);
        Self {
            owner,
            bytes: Held::Inline(len, held),
        }
    }

    const fn shared(owner: TypeId, encoding: Arc<Encoding>) -> Self {
        Self {
            owner,
            bytes: Held::Shared(encoding),
        }
    }

    pub(super) const fn owner(&self) -> TypeId {
        self.owner
    }

    pub(super) fn encoded(&self) -> &[u8] {
        match &self.bytes {
            Held::Inline(len, bytes) => &bytes[..usize::from(*len)],
            Held::Short(bytes) => bytes,
            Held::Shared(encoding) => encoding.encoded(),
        }
    }

    /// Returns the number of elements of a list, or `None` for other values.
    pub(super) fn elements(&self, types: TypeInfo<'_>) -> Option<u64> {
        if !matches!(types.shape(self.owner), TypeShape::Sequence { .. }) {
            return None;
        }
        match &self.bytes {
            Held::Shared(encoding) => encoding.count(),
            Held::Inline(..) | Held::Short(_) => read_u64(self.encoded()).0,
        }
    }

    /// Returns the length of the encoding without writing it out.
    pub(super) fn encoded_len(&self) -> usize {
        match &self.bytes {
            Held::Inline(len, _) => usize::from(*len),
            Held::Short(bytes) => bytes.len(),
            Held::Shared(encoding) => encoding.len(),
        }
    }
}

/// Returns the number of bytes that `value` is encoded in.
fn number_len(value: u64) -> usize {
    usize::try_from(value.bit_width().div_ceil(7).max(1)).expect("ten at most")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shape {
    /// A type with an empty constructor and one other, whose field at
    /// `recursive` is the rest.
    Spine {
        nil: CtorId,
        cons: CtorId,
        recursive: usize,
    },
    Tagged,
}

/// A constructor tree that isn't encoded yet.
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

/// Encodes `value`, which must be a valid value of the type `id`.
fn encode(types: TypeInfo<'_>, id: TypeId, value: &Value, out: &mut Vec<u8>) {
    match shape(types, id) {
        Shape::Spine {
            nil,
            cons,
            recursive,
        } => {
            // Counting first and then writing avoids a temporary list of the
            // elements.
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

/// Decodes a value into a tree. Tests compare the other readers with it.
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

/// Returns the bytes of the number at the start of `bytes`. The number may be
/// larger than 64 bits.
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

// Reads a number, and returns `None` for it if it doesn't fit in 64 bits. The
// bytes must contain its end. It may be padded with zeros, so a long number can
// still fit.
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
