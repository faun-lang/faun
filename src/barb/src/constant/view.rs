//! Semantic views of validated constants. Views borrow only declaration metadata
//! and an exact encoded value, never the whole program or mutable pool storage.

use crate::types::peeled;
use num_bigint::BigUint;
use num_traits::One;

use std::cell::OnceCell;
use std::rc::Rc;

use super::{
    ConstructionError, Encoding, Held, INLINE, OwnedConstant, Shape, checked, header_bytes, leb128,
    number_len, read_natural, read_u64, shape, write_natural,
};
use crate::budget::{Budget, LimitExceeded, SHARED_ABOVE};
use crate::types::TypeInfo;
use crate::{CtorId, TypeId};

/// A borrowed, well-typed value. Obtain it from [`crate::Program::constant`]
/// rather than attaching a type to bytes or replacing its validated encoding.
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

/// Disjoint structural cases, independent of source type names.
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

/// A natural was valid, but did not fit the requested machine word.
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
    /// If this natural exceeds `u64`. No constructor chain is expanded.
    pub fn try_u64(self) -> Result<u64, TooWide> {
        read_u64(self.0.bytes).0.ok_or(TooWide)
    }

    /// Read the magnitude, not its unary constructor chain.
    #[must_use]
    pub fn to_biguint(self) -> BigUint {
        read_natural(self.0.bytes).0
    }
}

impl<'a> SpineView<'a> {
    /// Element count without traversing or expanding the spine.
    #[must_use]
    pub fn length(self) -> BigUint {
        read_natural(self.0.bytes).0
    }

    /// Decode a spine whose one element field is a natural no greater than
    /// 255. The shape, not a source type name, establishes byte capability.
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
        // A one-constructor, one-field wrapper encodes as the value it
        // wraps: no tag is written where nothing else could have been
        // there. So a spine of wrapped bytes is a spine of bytes, and
        // saying otherwise would make `U8` a different run of bytes from
        // the `Nat` it is.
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

    /// Borrow each element's fields but the rest, first element first,
    /// without materializing them.
    ///
    /// # Panics
    /// If the spine has more elements than a word counts; never otherwise
    /// for a constant the program holds, which was checked whole when it
    /// was built.
    #[must_use]
    pub fn elements(self) -> Vec<Vec<Constant<'a>>> {
        self.elements_within(&mut Budget::unlimited())
            .expect("a known spine's elements can be found")
    }

    /// [`Self::elements`], within `budget`.
    ///
    /// # Errors
    /// If locating encoded field boundaries exceeds the budget, or the
    /// spine has more elements than a word counts.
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

    /// Borrow fields without materializing their constructor trees.
    ///
    /// # Panics
    /// Never for a constant the program holds, which was checked whole
    /// when it was built.
    #[must_use]
    pub fn fields(self) -> Vec<Constant<'a>> {
        self.fields_within(&mut Budget::unlimited())
            .expect("a known constructor's fields can be found")
    }

    /// [`Self::fields`], within `budget`.
    ///
    /// # Errors
    /// If locating encoded field boundaries exceeds the budget.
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
    // Only the codec and pool may establish this invariant, including field views.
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

    /// Identify the outer constructor without allocating or decoding a bigint.
    #[must_use]
    pub fn constructor(self) -> CtorId {
        self.head().ctor
    }

    /// How many bytes it is encoded in.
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

    /// Split one value into its constructor and its fields, charging before
    /// copies and while locating nested fields. Only requesting a tail
    /// decodes and decrements its count.
    pub(crate) fn parts(self, budget: &mut Budget) -> Result<DecodedConstructor, LimitExceeded> {
        DecodedConstructor::of(|fields| self.split(budget, |field| field, fields))
    }

    /// [`Self::parts`], each field pushed onto `out` as `hold` holds it.
    fn split<T>(
        self,
        budget: &mut Budget,
        hold: impl Fn(OwnedConstant) -> T,
        out: &mut Vec<T>,
    ) -> Result<CtorId, LimitExceeded> {
        budget.bytes(self.bytes.len())?;
        let Head { ctor, mut at, tail } = self.head();
        budget.spend(
            u64::try_from(self.types.fields(ctor).len()).map_err(|_| LimitExceeded::Work)?,
        )?;
        let first = out.len();
        for (index, &owner) in self.types.fields(ctor).iter().enumerate() {
            if tail != Some(index) {
                let took = field_extent(self.types, owner, &self.bytes[at..], budget)?;
                let field = OwnedConstant::copied(owner, &self.bytes[at..at + took]);
                out.push(hold(field));
                at += took;
            }
        }
        if let Some(recursive) = tail {
            // The head proved the count nonzero. No caller can request a
            // predecessor for an empty spine through this branch.
            let mut bytes = natural_bytes(&(read_natural(self.bytes).0 - BigUint::one()));
            bytes.extend_from_slice(&self.bytes[at..]);
            let rest = OwnedConstant::new(self.owner, bytes);
            out.insert(first + recursive, hold(rest));
        }
        Ok(ctor)
    }
}

pub(crate) struct DecodedConstructor {
    pub(crate) ctor: CtorId,
    pub(crate) fields: Vec<OwnedConstant>,
}

impl DecodedConstructor {
    fn of(
        split: impl FnOnce(&mut Vec<OwnedConstant>) -> Result<CtorId, LimitExceeded>,
    ) -> Result<Self, LimitExceeded> {
        let mut fields = Vec::new();
        let ctor = split(&mut fields)?;
        Ok(Self { ctor, fields })
    }
}

/// Locate a field's end before creating a view of exactly one value.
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
    /// Split it as [`Constant::parts`] does, except that a list's rest is
    /// shared with the list: matching a list costs its first element, not
    /// what follows it.
    pub(crate) fn parts(
        &self,
        types: TypeInfo<'_>,
        budget: &mut Budget,
    ) -> Result<DecodedConstructor, LimitExceeded> {
        DecodedConstructor::of(|fields| self.split(types, budget, |field| field, fields))
    }

    /// [`Self::parts`], each field pushed onto `out` as `hold` holds it.
    pub(crate) fn split<T>(
        &self,
        types: TypeInfo<'_>,
        budget: &mut Budget,
        hold: impl Fn(Self) -> T,
        out: &mut Vec<T>,
    ) -> Result<CtorId, LimitExceeded> {
        let Shape::Spine {
            nil,
            cons,
            recursive,
        } = shape(types, self.owner)
        else {
            return self.as_constant(types).split(budget, hold, out);
        };
        budget.share(self.encoded_len())?;
        let first = out.len();
        let element = (cons, recursive);
        if let Held::Shared(encoding) = &self.bytes
            && let Encoding::Linked { head, rest, .. } = &**encoding
        {
            Self::split_element(types, element, (head, 0), budget, |field| {
                out.push(hold(field));
            })?;
            let rest = Self::shared(self.owner, rest.clone());
            out.insert(first + recursive, hold(rest));
            return Ok(cons);
        }
        let (count, list, start) = self.elements_from();
        // A count past a word, as a large `Nat` has, is taken apart whole.
        let Some(count) = count else {
            return self.as_constant(types).split(budget, hold, out);
        };
        if count == 0 {
            return Ok(nil);
        }
        let bytes = list.map_or_else(|| self.encoded(), |list| list.encoded());
        let at = Self::split_element(types, element, (bytes, start), budget, |field| {
            out.push(hold(field));
        })?;
        let rest = self.rest(list, count - 1, at, budget)?;
        out.insert(first + recursive, hold(rest));
        Ok(cons)
    }

    /// A spine's count, where a word holds it; the whole encoding its
    /// elements are read from, unless it is this value's own; and where in
    /// that they start. Not for a linked spine.
    fn elements_from(&self) -> (Option<u64>, Option<&Rc<Encoding>>, usize) {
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

    /// The last `count` elements of this spine, which start at byte `at` of
    /// `list`, or of this value's own encoding where `list` is `None`:
    /// shared where they are long and copied where they are short.
    fn rest(
        &self,
        list: Option<&Rc<Encoding>>,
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
                whole: OnceCell::new(),
            };
            return Ok(Self::shared(self.owner, Rc::new(rest)));
        }
        let count = Number::of(count);
        let rest = [count.encoded(), &bytes[at..]];
        budget.bytes(rest[0].len() + rest[1].len())?;
        Ok(Self::joined(self.owner, rest.into_iter()))
    }

    /// Lend `field` each field but the rest of the spine element encoded
    /// in `bytes` from `at`, and answer where they end.
    fn split_element(
        types: TypeInfo<'_>,
        (cons, recursive): (CtorId, usize),
        (bytes, mut at): (&[u8], usize),
        budget: &mut Budget,
        mut field: impl FnMut(Self),
    ) -> Result<usize, LimitExceeded> {
        let owners = types.fields(cons);
        budget.spend(u64::try_from(owners.len()).map_err(|_| LimitExceeded::Work)?)?;
        for (index, &owner) in owners.iter().enumerate() {
            if index != recursive {
                let took = field_extent(types, owner, &bytes[at..], budget)?;
                budget.bytes(took)?;
                field(Self::copied(owner, &bytes[at..at + took]));
                at += took;
            }
        }
        Ok(at)
    }

    /// A spine's element on a rest long enough to share: the element's
    /// fields are written, and the rest is held rather than copied.
    fn linked<'a>(
        types: TypeInfo<'_>,
        ctor: CtorId,
        fields: impl Iterator<Item = &'a Self> + Clone,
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
        let Some(Held::Shared(rest)) = fields.clone().nth(recursive).map(|field| &field.bytes)
        else {
            return Ok(None);
        };
        let others = fields.enumerate().filter(|&(at, _)| at != recursive);
        let others = others.map(|(_, field)| field.encoded());
        let mut head = Vec::with_capacity(others.clone().map(<[u8]>::len).sum());
        others.for_each(|field| head.extend_from_slice(field));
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
            whole: OnceCell::new(),
        };
        Ok(Some(Self::shared(owner, Rc::new(linked))))
    }
}

impl OwnedConstant {
    pub(crate) fn as_constant<'a>(&'a self, types: TypeInfo<'a>) -> Constant<'a> {
        Constant::new(types, self.owner, self.encoded())
    }

    // Arithmetic recognition establishes this precondition. Public numeric
    // construction instead returns the validation error at the pool boundary.
    pub(crate) fn number(types: TypeInfo<'_>, owner: TypeId, n: &BigUint) -> Self {
        checked::natural(types, owner).expect("a proven natural type");
        Self::new(owner, natural_bytes(n))
    }

    pub(crate) fn build<'a>(
        types: TypeInfo<'_>,
        ctor: CtorId,
        fields: impl ExactSizeIterator<Item = &'a Self> + Clone,
        budget: &mut Budget,
    ) -> Result<Self, ConstructionError> {
        checked::fields(
            types,
            ctor,
            fields.len(),
            fields.clone().map(|value| Ok(value.owner())),
        )?;
        if let Some(linked) = Self::linked(types, ctor, fields.clone(), budget)? {
            return Ok(linked);
        }
        Ok(Self::assemble(
            types,
            ctor,
            fields.map(Self::encoded),
            budget,
        )?)
    }

    /// Its caller validates the fields, given as they are encoded, first.
    fn assemble<'a>(
        types: TypeInfo<'_>,
        ctor: CtorId,
        fields: impl Iterator<Item = &'a [u8]> + Clone,
        budget: &mut Budget,
    ) -> Result<Self, LimitExceeded> {
        let owner = types.ctor(ctor).owner;
        let shape = shape(types, owner);
        let spine = matches!(shape, Shape::Spine { .. });
        let overhead = if spine { 1 } else { 5 };
        budget.bytes(
            fields
                .clone()
                .try_fold(overhead, |n: usize, field| n.checked_add(field.len()))
                .ok_or(LimitExceeded::ValueSize)?,
        )?;
        let number;
        let large;
        // What comes before the fields, which of them is a spine's rest, and
        // what of the rest comes after the others.
        let (head, recursive, rest): (&[u8], _, &[u8]) = match shape {
            Shape::Spine { nil, .. } if ctor == nil => (&[0], None, &[]),
            Shape::Spine { recursive, .. } => {
                let tail = (fields.clone().nth(recursive)).expect("validated constructor arity");
                match read_u64(tail) {
                    (Some(count), took) if count < u64::MAX => {
                        number = Number::of(count + 1);
                        (number.encoded(), Some(recursive), &tail[took..])
                    }
                    _ => {
                        let (count, took) = read_natural(tail);
                        large = natural_bytes(&(count + BigUint::one()));
                        (&large, Some(recursive), &tail[took..])
                    }
                }
            }
            Shape::Tagged if types.ctors(owner).len() > 1 => {
                number = Number::of(u64::from(types.tag(ctor)));
                (number.encoded(), None, &[])
            }
            Shape::Tagged => (&[], None, &[]),
        };
        let others = fields
            .enumerate()
            .filter(|&(at, _)| recursive != Some(at))
            .map(|(_, field)| field);
        let parts = std::iter::once(head).chain(others).chain([rest]);
        Ok(Self::joined(owner, parts))
    }

    /// The value whose encoding is `parts`, one after another.
    fn joined<'a>(owner: TypeId, parts: impl Iterator<Item = &'a [u8]> + Clone) -> Self {
        let len = parts.clone().map(<[u8]>::len).sum();
        if len > INLINE {
            let mut bytes = Vec::with_capacity(len);
            parts.for_each(|part| bytes.extend_from_slice(part));
            return Self::new(owner, bytes);
        }
        let mut held = [0; INLINE];
        let mut at = 0;
        for part in parts {
            held[at..at + part.len()].copy_from_slice(part);
            at += part.len();
        }
        Self::copied(owner, &held[..at])
    }
}

/// A number as it is encoded, held in place.
struct Number {
    bytes: [u8; 10],
    len: usize,
}

impl Number {
    fn of(value: u64) -> Self {
        let mut number = Self {
            bytes: [0; 10],
            len: 0,
        };
        leb128(value, |byte| {
            number.bytes[number.len] = byte;
            number.len += 1;
        });
        number
    }

    fn encoded(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

fn natural_bytes(value: &BigUint) -> Vec<u8> {
    let mut bytes = Vec::new();
    write_natural(value, &mut bytes);
    bytes
}

pub(crate) fn natural_size(bits: u64) -> Result<usize, LimitExceeded> {
    usize::try_from(bits.div_ceil(7).max(1)).map_err(|_| LimitExceeded::ValueSize)
}
