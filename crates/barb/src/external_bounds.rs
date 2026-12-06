//! What a value from outside the program holds, as a target says.
//!
//! Range analysis works out what every value the program builds can be
//! from the code that builds it. A value nothing in the program builds --
//! what a declaration with no body answers, and what the entry is handed --
//! has no code to read, so what it can be is the target's to say, and it
//! says it here: a [`ExternalValueBounds`] shaped like the value's type, a bound wherever
//! the type holds a number.
//!
//! What it says is said only of the values that come in. A constructor's
//! fields are worked out from every place the program builds one and from
//! the values that come in holding one, and from nothing else, so a type a
//! program builds only as `10` holds only 10.

use super::model::{CtorId, TypeId};
use super::program::Program;
use super::ranges::slot;
use super::{Bounds, TypeShape, type_shape};

/// What a value of some type holds, where it comes from outside the program.
///
/// It follows the value's type: a number is a [`ExternalValueBounds::Natural`], a record
/// or a wrapper says what each of its fields holds, and a sequence what
/// each of its elements does. A wrapper may also be seen through, so that
/// what is said of what it wraps is said of it. Where nothing is said, the
/// value could be anything.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ExternalValueBounds {
    /// Nothing is said: every number it holds could be anything.
    #[default]
    Anything,
    /// A number within these bounds, or a type of bare tags with its tag
    /// within them, seen through any wrapper around it.
    Natural(Bounds),
    /// A type with one constructor, a record or a wrapper: what each of its
    /// fields holds, in order.
    Fields(Vec<Self>),
    /// A sequence, seen through any wrapper around it: what each of its
    /// elements holds.
    Elements(Box<Self>),
}

/// What the values from outside put in each constructor's fields, joined,
/// and what each such value is as a number.
pub(super) struct Seeds<'a> {
    program: &'a Program,
    slots: Vec<Option<Bounds>>,
    /// The types every field of which has been said to be anything.
    anything: Vec<bool>,
}

impl<'a> Seeds<'a> {
    pub(super) fn new(program: &'a Program) -> Self {
        Self {
            program,
            slots: vec![None; super::ranges::field_slots(program)],
            anything: vec![false; program.types().len()],
        }
    }

    /// What a value of `ty` that `holds` describes is as a number, having
    /// said of every field it reaches what it holds there. `source` names
    /// what handed it, for saying so where `holds` does not fit `ty`.
    ///
    /// # Panics
    /// Where `holds` is not shaped like `ty`: what a target says of a value
    /// and what the program declares it to be have drifted apart.
    pub(super) fn value(
        &mut self,
        ty: TypeId,
        description: &ExternalValueBounds,
        source: &str,
    ) -> Bounds {
        use ExternalValueBounds::{Anything, Elements, Fields, Natural};

        let program = self.program;
        let shape = type_shape(program, ty);
        match (description, shape) {
            (Anything, _) => {
                self.anything(ty);
                Bounds::ANY
            }
            // A wrapper is its field, and is seen through by anything but
            // what says what its one field holds.
            (Natural(_) | Elements(_), TypeShape::Wrapper { constructor, field }) => {
                let bounds = self.value(field, description, source);
                self.seed(slot(program, constructor, 0), bounds);
                bounds
            }
            (Natural(bounds), TypeShape::Natural { .. } | TypeShape::Enumeration) => *bounds,
            (
                Elements(element),
                TypeShape::Sequence {
                    element: of,
                    push,
                    recursive,
                    ..
                },
            ) => {
                let bounds = self.value(of, element, source);
                self.seed(slot(program, push, 1 - recursive), bounds);
                // The rest is read as a step of the length, not as what was
                // built there.
                self.seed(slot(program, push, recursive), Bounds::ANY);
                Bounds::ANY
            }
            (
                Fields(fields),
                TypeShape::Wrapper { constructor, .. } | TypeShape::Product { constructor },
            ) if fields.len() == program.fields(constructor).len() => {
                self.fields(constructor, fields, source)
            }
            (description, shape) => panic!(
                "what is said of `{source}`, {description:?}, does not fit its type `{}`, {shape:?}",
                program.name(program.type_(ty).name)
            ),
        }
    }

    /// What a value built by `constructor`, a record's or a wrapper's, is as
    /// a number, having said what each of its fields holds: a wrapper is its
    /// field, and a record is nothing a number says.
    fn fields(
        &mut self,
        constructor: CtorId,
        fields: &[ExternalValueBounds],
        source: &str,
    ) -> Bounds {
        let types = self.program.fields(constructor).to_vec();
        let mut value = Bounds::ANY;
        for (at, (&field, description)) in types.iter().zip(fields).enumerate() {
            let value_bounds = self.value(field, description, source);
            self.seed(slot(self.program, constructor, at), value_bounds);
            if types.len() == 1 {
                value = value_bounds;
            }
        }
        value
    }

    /// Say that every field a value of `ty` reaches could hold anything.
    pub(super) fn anything(&mut self, ty: TypeId) {
        let program = self.program;
        let mut waiting = vec![ty];
        while let Some(ty) = waiting.pop() {
            if std::mem::replace(&mut self.anything[ty.index()], true) {
                continue;
            }
            for ctor in program.ctors(ty) {
                for place in ctor.fields.range() {
                    self.seed(place, Bounds::ANY);
                }
                waiting.extend_from_slice(program.types_of(ctor.fields));
            }
        }
    }

    fn seed(&mut self, slot: usize, bounds: Bounds) {
        let entry = &mut self.slots[slot];
        *entry = Some(entry.map_or(bounds, |entry| entry.or(bounds)));
    }

    /// Each field something was said of, and what.
    pub(super) fn finish(self) -> Vec<(usize, Bounds)> {
        self.slots
            .into_iter()
            .enumerate()
            .filter_map(|(slot, bounds)| Some((slot, bounds?)))
            .collect()
    }
}
