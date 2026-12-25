//! Typed views of constants whose encoding has been checked. A view borrows the
//! type declarations and the bytes of one value, but not the program.

use crate::types::peeled;
use num_bigint::BigUint;
use num_traits::One;

use std::sync::{Arc, OnceLock};

use super::{
    ConstructionError, Encoding, Held, OwnedConstant, Shape, checked, header_bytes, number_len,
    read_natural, read_u64, shape, write_natural, write_number,
};
use crate::budget::{Budget, LimitExceeded, SHARED_ABOVE};
use crate::types::TypeInfo;
use crate::{CtorId, TypeId};

/// A borrowed, well-typed value. Get one from [`crate::Program::constant`]. Its
/// bytes can't be changed or paired with another type:
///
/// ```compile_fail
/// use barb::Constant;
/// fn forge(mut value: Constant<'_>) { value.bytes = &[0]; }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Constant<'a> {
    types: TypeInfo<'a>,
    owner: TypeId,
    bytes: &'a [u8],
}

/// The kinds of value, by the shape of the type. The names in the source don't
/// matter.
#[derive(Clone, Copy, Debug)]
pub enum ConstantView<'a> {
    Natural(NaturalView<'a>),
    Spine(SpineView<'a>),
    Constructor(ConstructorView<'a>),
}

#[derive(Clone, Copy, Debug)]
pub struct NaturalView<'a>(Constant<'a>);

#[derive(Clone, Copy, Debug)]
pub struct SpineView<'a>(Constant<'a>);

#[derive(Clone, Copy, Debug)]
pub struct ConstructorView<'a> {
    constant: Constant<'a>,
    ctor: CtorId,
}

/// The natural is valid but doesn't fit in a `u64`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TooWide;

impl std::fmt::Display for TooWide {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("natural does not fit u64")
    }
}
impl std::error::Error for TooWide {}

impl NaturalView<'_> {
    /// # Errors
    /// If this natural doesn't fit in a `u64`.
    pub fn try_u64(self) -> Result<u64, TooWide> {
        read_u64(self.0.bytes).0.ok_or(TooWide)
    }

    #[must_use]
    pub fn to_biguint(self) -> BigUint {
        read_natural(self.0.bytes).0
    }
}

impl<'a> SpineView<'a> {
    /// Returns the number of elements, which the encoding stores.
    #[must_use]
    pub fn length(self) -> BigUint {
        read_natural(self.0.bytes).0
    }

    /// Returns the elements as bytes. Returns `None` if the elements aren't
    /// naturals, or one of them is above 255.
    #[must_use]
    pub fn to_bytes(self) -> Option<Vec<u8>> {
        let Shape::Spine {
            cons, recursive, ..
        } = shape(self.0.types, self.0.owner)
        else {
            return None;
        };
        let mut elements = self
            .0
            .types
            .fields(cons)
            .iter()
            .enumerate()
            .filter(|(at, _)| *at != recursive);
        let (_, &element) = elements.next()?;
        if elements.next().is_some() {
            return None;
        }
        // A type with one constructor and one field, such as `U8`, is encoded
        // as its field. A list of `U8` therefore has the same bytes as a list
        // of `Nat`.
        let element = peeled(self.0.types, element)?;
        let Shape::Spine { cons, .. } = shape(self.0.types, element) else {
            return None;
        };
        if self.0.types.fields(cons).len() != 1 {
            return None;
        }

        let (count, mut at) = read_u64(self.0.bytes);
        let count = usize::try_from(count?).ok()?;
        let mut bytes = Vec::with_capacity(count);
        for _ in 0..count {
            let (value, took) = read_u64(&self.0.bytes[at..]);
            bytes.push(u8::try_from(value?).ok()?);
            at += took;
        }
        (at == self.0.bytes.len()).then_some(bytes)
    }

    /// Returns the fields of each element in order, without the field for the
    /// rest of the spine.
    ///
    /// # Panics
    /// If the number of elements doesn't fit in `usize`. Otherwise never,
    /// because the constant was checked when it was built.
    #[must_use]
    pub fn elements(self) -> Vec<Vec<Constant<'a>>> {
        self.elements_within(&mut Budget::unlimited())
            .expect("a known spine's elements can be found")
    }

    /// Does the same as [`Self::elements`], within `budget`.
    ///
    /// # Errors
    /// If finding the fields exceeds the budget, or the number of elements
    /// doesn't fit in `usize`.
    pub(crate) fn elements_within(
        self,
        budget: &mut Budget,
    ) -> Result<Vec<Vec<Constant<'a>>>, LimitExceeded> {
        let Shape::Spine {
            cons, recursive, ..
        } = shape(self.0.types, self.0.owner)
        else {
            unreachable!("a spine view has a spine's shape");
        };
        let (count, mut at) = read_u64(self.0.bytes);
        let count = count
            .and_then(|count| usize::try_from(count).ok())
            .ok_or(LimitExceeded::ValueSize)?;
        budget.bytes(self.0.bytes.len())?;
        let mut elements = Vec::with_capacity(count);
        for _ in 0..count {
            let mut fields = Vec::new();
            for (index, &owner) in self.0.types.fields(cons).iter().enumerate() {
                if index == recursive {
                    continue;
                }
                let took = field_extent(self.0.types, owner, &self.0.bytes[at..], budget)?;
                fields.push(Constant::new(
                    self.0.types,
                    owner,
                    &self.0.bytes[at..at + took],
                ));
                at += took;
            }
            elements.push(fields);
        }
        Ok(elements)
    }
}

impl<'a> ConstructorView<'a> {
    #[must_use]
    pub const fn constructor(self) -> CtorId {
        self.ctor
    }

    /// Returns the constructor's fields in order.
    ///
    /// # Panics
    /// Never, because the constant was checked when it was built.
    #[must_use]
    pub fn fields(self) -> Vec<Constant<'a>> {
        self.fields_within(&mut Budget::unlimited())
            .expect("a known constructor's fields can be found")
    }

    /// Does the same as [`Self::fields`], within `budget`.
    ///
    /// # Errors
    /// If finding the fields exceeds the budget.
    pub(crate) fn fields_within(
        self,
        budget: &mut Budget,
    ) -> Result<Vec<Constant<'a>>, LimitExceeded> {
        let value = self.constant;
        budget.bytes(value.bytes.len())?;
        budget.spend(
            u64::try_from(value.types.fields(self.ctor).len()).map_err(|_| LimitExceeded::Work)?,
        )?;
        let mut at = value.head().at;
        let mut fields = Vec::new();
        for &owner in value.types.fields(self.ctor) {
            let took = field_extent(value.types, owner, &value.bytes[at..], budget)?;
            fields.push(Constant::new(
                value.types,
                owner,
                &value.bytes[at..at + took],
            ));
            at += took;
        }
        Ok(fields)
    }
}

impl<'a> Constant<'a> {
    // The caller must have checked that `bytes` encodes exactly one value of
    // `owner`.
    pub(super) const fn new(types: TypeInfo<'a>, owner: TypeId, bytes: &'a [u8]) -> Self {
        Self {
            types,
            owner,
            bytes,
        }
    }

    #[must_use]
    pub const fn owner(self) -> TypeId {
        self.owner
    }

    #[must_use]
    pub const fn encoded(self) -> &'a [u8] {
        self.bytes
    }

    #[must_use]
    pub fn view(self) -> ConstantView<'a> {
        match shape(self.types, self.owner) {
            Shape::Spine { cons, .. } if self.types.fields(cons).len() == 1 => {
                ConstantView::Natural(NaturalView(self))
            }
            Shape::Spine { .. } => ConstantView::Spine(SpineView(self)),
            Shape::Tagged => ConstantView::Constructor(ConstructorView {
                constant: self,
                ctor: self.head().ctor,
            }),
        }
    }

    /// Returns the outermost constructor. This is cheap even for a large
    /// natural.
    #[must_use]
    pub fn constructor(self) -> CtorId {
        self.head().ctor
    }

    pub(crate) const fn encoded_len(self) -> usize {
        self.bytes.len()
    }

    pub(crate) fn to_owned(self, budget: &mut Budget) -> Result<OwnedConstant, LimitExceeded> {
        budget.bytes(self.bytes.len())?;
        Ok(OwnedConstant::copied(self.owner, self.bytes))
    }

    fn head(self) -> Head {
        match shape(self.types, self.owner) {
            Shape::Spine {
                nil,
                cons,
                recursive,
            } => {
                let header = header_bytes(self.bytes).expect("a validated count");
                if header.iter().any(|byte| byte & 0x7f != 0) {
                    Head {
                        ctor: cons,
                        at: header.len(),
                        tail: Some(recursive),
                    }
                } else {
                    Head {
                        ctor: nil,
                        at: header.len(),
                        tail: None,
                    }
                }
            }
            Shape::Tagged => {
                let (tag, at) = if self.types.ctors(self.owner).len() > 1 {
                    let (tag, took) = read_u64(self.bytes);
                    (
                        u32::try_from(tag.expect("a validated tag")).expect("a validated tag"),
                        took,
                    )
                } else {
                    (0, 0)
                };
                Head {
                    ctor: self.types.ctor_at(self.owner, tag),
                    at,
                    tail: None,
                }
            }
        }
    }

    /// Destructures one level of the value. The budget is charged before
    /// anything is copied, and again for finding the ends of nested fields.
    pub(crate) fn parts(self, budget: &mut Budget) -> Result<DecodedConstructor, LimitExceeded> {
        budget.bytes(self.bytes.len())?;
        let Head { ctor, mut at, tail } = self.head();
        budget.spend(
            u64::try_from(self.types.fields(ctor).len()).map_err(|_| LimitExceeded::Work)?,
        )?;
        let mut fields = Vec::new();
        for (index, &owner) in self.types.fields(ctor).iter().enumerate() {
            if tail != Some(index) {
                let took = field_extent(self.types, owner, &self.bytes[at..], budget)?;
                fields.push(OwnedConstant::copied(owner, &self.bytes[at..at + took]));
                at += took;
            }
        }
        if let Some(recursive) = tail {
            // The count isn't zero, because `head` returns no `tail` for an
            // empty spine.
            let count = read_natural(self.bytes).0 - BigUint::one();
            let mut bytes = Vec::new();
            write_natural(&count, &mut bytes);
            bytes.extend_from_slice(&self.bytes[at..]);
            fields.insert(recursive, OwnedConstant::new(self.owner, bytes));
        }
        Ok(DecodedConstructor { ctor, fields })
    }
}

pub(crate) struct DecodedConstructor {
    pub(crate) ctor: CtorId,
    pub(crate) fields: Vec<OwnedConstant>,
}

/// Returns the number of bytes at the start of `bytes` that encode a value of
/// `owner`.
fn field_extent(
    types: TypeInfo<'_>,
    owner: TypeId,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<usize, LimitExceeded> {
    checked::extent(types, owner, bytes, budget).map_err(|error| match error {
        super::DecodeError::Limit(limit) => limit,
        _ => unreachable!("a field of a validated constant: {error:?}"),
    })
}

struct Head {
    ctor: CtorId,
    at: usize,
    tail: Option<usize>,
}

impl OwnedConstant {
    /// Does the same as [`Constant::parts`], except that the rest of a list
    /// shares the list's encoding. Matching a list therefore costs only its
    /// first element.
    pub(crate) fn parts(
        &self,
        types: TypeInfo<'_>,
        budget: &mut Budget,
    ) -> Result<DecodedConstructor, LimitExceeded> {
        let Shape::Spine {
            nil,
            cons,
            recursive,
        } = shape(types, self.owner)
        else {
            return self.as_constant(types).parts(budget);
        };
        budget.share(self.encoded_len())?;
        if let Held::Shared(encoding) = &self.bytes
            && let Encoding::Linked { head, rest, .. } = &**encoding
        {
            let fields = Self::fields_of(types, cons, recursive, head, 0, budget)?.0;
            let rest = Self::shared(self.owner, rest.clone());
            return Ok(Self::element(cons, fields, recursive, rest));
        }
        let (count, list, start) = self.elements_from();
        // A large `Nat` can have a count that doesn't fit in a `u64`.
        let Some(count) = count else {
            return self.as_constant(types).parts(budget);
        };
        if count == 0 {
            return Ok(DecodedConstructor {
                ctor: nil,
                fields: Vec::new(),
            });
        }
        let bytes = list.map_or_else(|| self.encoded(), |list| list.encoded());
        let (fields, at) = Self::fields_of(types, cons, recursive, bytes, start, budget)?;
        let rest = self.rest(list, count - 1, at, budget)?;
        Ok(Self::element(cons, fields, recursive, rest))
    }

    /// Returns the count of a spine, the encoding that contains its elements,
    /// and the offset where they start.
    ///
    /// The count is `None` if it doesn't fit in a `u64`. The encoding is `None`
    /// if it is the value's own. The spine must not be linked.
    fn elements_from(&self) -> (Option<u64>, Option<&Arc<Encoding>>, usize) {
        match &self.bytes {
            Held::Shared(encoding) => match &**encoding {
                Encoding::Rest {
                    count, list, at, ..
                } => (Some(*count), Some(list), *at),
                Encoding::Whole(_) | Encoding::Linked { .. } => {
                    let (count, took) = read_u64(encoding.encoded());
                    (count, Some(encoding), took)
                }
            },
            Held::Inline(..) | Held::Short(_) => {
                let (count, took) = read_u64(self.encoded());
                (count, None, took)
            }
        }
    }

    /// Returns the last `count` elements of this spine, which start at byte
    /// `at` of `list`. If `list` is `None`, they are in the value's own
    /// encoding. A long rest is shared and a short one is copied.
    fn rest(
        &self,
        list: Option<&Arc<Encoding>>,
        count: u64,
        at: usize,
        budget: &mut Budget,
    ) -> Result<Self, LimitExceeded> {
        let bytes = list.map_or_else(|| self.encoded(), |list| list.encoded());
        if let Some(list) = list
            && bytes.len() - at > SHARED_ABOVE
        {
            budget.share(bytes.len() - at)?;
            let rest = Encoding::Rest {
                count,
                list: list.clone(),
                at,
                whole: OnceLock::new(),
            };
            return Ok(Self::shared(self.owner, Arc::new(rest)));
        }
        let mut rest = Vec::new();
        write_number(count, &mut rest);
        rest.extend_from_slice(&bytes[at..]);
        budget.bytes(rest.len())?;
        Ok(Self::new(self.owner, rest))
    }

    /// Returns a spine's first element with `rest` inserted among its `fields`.
    fn element(
        cons: CtorId,
        mut fields: Vec<Self>,
        recursive: usize,
        rest: Self,
    ) -> DecodedConstructor {
        fields.insert(recursive, rest);
        DecodedConstructor { ctor: cons, fields }
    }

    /// Returns the fields of the spine element at byte `at` of `bytes`, without
    /// the rest, and the offset where they end.
    fn fields_of(
        types: TypeInfo<'_>,
        cons: CtorId,
        recursive: usize,
        bytes: &[u8],
        mut at: usize,
        budget: &mut Budget,
    ) -> Result<(Vec<Self>, usize), LimitExceeded> {
        let owners = types.fields(cons);
        budget.spend(u64::try_from(owners.len()).map_err(|_| LimitExceeded::Work)?)?;
        let mut fields = Vec::new();
        for (index, &owner) in owners.iter().enumerate() {
            if index != recursive {
                let took = field_extent(types, owner, &bytes[at..], budget)?;
                budget.bytes(took)?;
                fields.push(Self::copied(owner, &bytes[at..at + took]));
                at += took;
            }
        }
        Ok((fields, at))
    }

    /// Builds a spine from an element and a rest without copying the rest.
    /// Returns `None` if the value isn't such a spine or the rest is too short
    /// to share.
    fn linked(
        types: TypeInfo<'_>,
        ctor: CtorId,
        fields: &[Self],
        budget: &mut Budget,
    ) -> Result<Option<Self>, LimitExceeded> {
        let owner = types.ctor(ctor).owner;
        let Shape::Spine {
            cons, recursive, ..
        } = shape(types, owner)
        else {
            return Ok(None);
        };
        if ctor != cons {
            return Ok(None);
        }
        let Held::Shared(rest) = &fields[recursive].bytes else {
            return Ok(None);
        };
        let mut head = Vec::new();
        for (at, field) in fields.iter().enumerate() {
            if at != recursive {
                head.extend_from_slice(field.encoded());
            }
        }
        let Some(count) = rest.count().and_then(|count| count.checked_add(1)) else {
            return Ok(None);
        };
        let header = number_len(count);
        budget.bytes(header + head.len())?;
        let len = header + head.len() + rest.len() - number_len(count - 1);
        let linked = Encoding::Linked {
            count,
            head: head.into(),
            rest: rest.clone(),
            len,
            whole: OnceLock::new(),
        };
        Ok(Some(Self::shared(owner, Arc::new(linked))))
    }
}

impl OwnedConstant {
    pub(crate) fn as_constant<'a>(&'a self, types: TypeInfo<'a>) -> Constant<'a> {
        Constant::new(types, self.owner, self.encoded())
    }

    /// Returns this list with `element` added at the end, or `None` if its
    /// length doesn't fit in a `u64`.
    pub(crate) fn appended(
        &self,
        element: &Self,
        budget: &mut Budget,
    ) -> Result<Option<Self>, LimitExceeded> {
        let (list, element) = (self.encoded(), element.encoded());
        let (count, took) = read_u64(list);
        let Some(count) = count.and_then(|count| count.checked_add(1)) else {
            return Ok(None);
        };
        let elements = &list[took..];
        let len = number_len(count) + elements.len() + element.len();
        budget.bytes(len)?;
        let mut bytes = Vec::with_capacity(len);
        write_number(count, &mut bytes);
        bytes.extend_from_slice(elements);
        bytes.extend_from_slice(element);
        Ok(Some(Self::new(self.owner, bytes)))
    }

    // The caller must know that `owner` is a natural type, for example because
    // arithmetic on the type was recognized.
    pub(crate) fn number(types: TypeInfo<'_>, owner: TypeId, n: &BigUint) -> Self {
        checked::natural(types, owner).expect("a proven natural type");
        let mut bytes = Vec::new();
        write_natural(n, &mut bytes);
        Self::new(owner, bytes)
    }

    pub(crate) fn build(
        types: TypeInfo<'_>,
        ctor: CtorId,
        fields: &[Self],
        budget: &mut Budget,
    ) -> Result<Self, ConstructionError> {
        checked::fields(
            types,
            ctor,
            fields.len(),
            fields.iter().map(|value| Ok(value.owner())),
        )?;
        if let Some(linked) = Self::linked(types, ctor, fields, budget)? {
            return Ok(linked);
        }
        Ok(Self::assemble(
            types,
            ctor,
            fields.iter().map(|value| value.as_constant(types)),
            budget,
        )?)
    }

    /// Encodes a constructor and its fields, which the caller must have
    /// checked. The iterator is cloned to add up sizes and find the rest, which
    /// avoids collecting the fields.
    #[expect(
        clippy::too_many_lines,
        reason = "one encoding dispatch with its conservative reservation"
    )]
    pub(super) fn assemble<'a>(
        types: TypeInfo<'a>,
        ctor: CtorId,
        fields: impl ExactSizeIterator<Item = Constant<'a>> + Clone,
        budget: &mut Budget,
    ) -> Result<Self, LimitExceeded> {
        let owner = types.ctor(ctor).owner;
        let shape = shape(types, owner);
        let payload = fields
            .clone()
            .try_fold(0usize, |n, field| n.checked_add(field.bytes.len()))
            .ok_or(LimitExceeded::ValueSize)?;
        let overhead = if matches!(shape, Shape::Spine { .. }) {
            1
        } else {
            5
        };
        budget.bytes(
            payload
                .checked_add(overhead)
                .ok_or(LimitExceeded::ValueSize)?,
        )?;
        let mut bytes = Vec::with_capacity(payload + overhead);
        match shape {
            Shape::Spine { nil, recursive, .. } => {
                if ctor == nil {
                    return Ok(Self::new(owner, vec![0]));
                }
                let tail = fields
                    .clone()
                    .nth(recursive)
                    .expect("validated constructor arity")
                    .encoded();
                let took = match read_u64(tail) {
                    (Some(count), took) if count < u64::MAX => {
                        write_number(count + 1, &mut bytes);
                        took
                    }
                    _ => {
                        let (count, took) = read_natural(tail);
                        write_natural(&(count + BigUint::one()), &mut bytes);
                        took
                    }
                };
                for (at, field) in fields.enumerate() {
                    if at != recursive {
                        bytes.extend_from_slice(field.bytes);
                    }
                }
                bytes.extend_from_slice(&tail[took..]);
            }
            Shape::Tagged => {
                if types.ctors(owner).len() > 1 {
                    write_number(u64::from(types.tag(ctor)), &mut bytes);
                }
                for field in fields {
                    bytes.extend_from_slice(field.bytes);
                }
            }
        }
        Ok(Self::new(owner, bytes))
    }
}

pub(crate) fn natural_size(bits: u64) -> Result<usize, LimitExceeded> {
    usize::try_from(bits.div_ceil(7).max(1)).map_err(|_| LimitExceeded::ValueSize)
}
