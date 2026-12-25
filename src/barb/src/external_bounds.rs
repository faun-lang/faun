//! The bounds that a target gives for values from outside the program.
//!
//! A field's range combines these with the values that the program itself
//! stores in it.

use super::model::{CtorId, TypeId};
use super::numeric::SlotBounds;
use super::program::Program;
use super::ranges::slot;
use super::{Bounds, TypeShape, type_shape};

/// The bounds of an external value. They must match its type.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ExternalValueBounds {
    #[default]
    Anything,
    /// Bounds on a natural or on the tag of an enumeration. The type may be
    /// wrapped.
    Natural(Bounds),
    /// The bounds of each field, in order.
    Fields(Vec<Self>),
    /// The bounds of each element of a list. The type may be wrapped.
    Elements(Box<Self>),
}

pub(super) struct Seeds<'a> {
    program: &'a Program,
    slots: Vec<Option<Bounds>>,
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

    /// Records the bounds in `description` for a value of type `ty`.
    ///
    /// # Panics
    /// Panics if the description does not match the type.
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
            // Only `Fields` treats a wrapper as a constructor. The others look
            // through it.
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
                // A list's length may grow with each step, so no bound is given
                // for the rest.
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

    pub(super) fn finish(self) -> Vec<SlotBounds> {
        self.slots
            .into_iter()
            .enumerate()
            .filter_map(|(slot, bounds)| {
                Some(SlotBounds {
                    slot,
                    bounds: bounds?,
                })
            })
            .collect()
    }
}
