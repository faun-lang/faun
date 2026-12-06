use super::{
    Binary, BufferSlice, Carried, Class, Locals, LoweredValue, Lowering, Storage, ValueId, met,
    sequence_run, tagged,
};
use crate::ir::Builder;

impl Lowering<'_> {
    /// A tag is which constructor it is. A number's empty constructor is
    /// nought and its other one counts up -- which is not the same as its
    /// tag, since a program may write `Succ` before `Zero`. One that
    /// carries nothing builds nothing, and a product held flat is only its
    /// fields' values, so building one writes nothing either.
    pub(super) fn construct(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
    ) -> Option<LoweredValue> {
        let owner = self.barb.ctor(ctor).owner;
        if !self.carries[owner.index()].carried() {
            return None;
        }
        if barb::single_field(self.barb, owner).is_some() {
            let atom = self.barb.atoms(args)[0];
            return Some(
                locals[atom.0.index()]
                    .clone()
                    .expect("a transparent field to carry a value"),
            );
        }
        if self.carries[owner.index()] == Storage::Seq {
            return Some(self.construct_sequence(b, ctor, args, locals));
        }
        if let Storage::Tagged(run) = self.carries[owner.index()] {
            let mut fields = Vec::new();
            self.field_values(b, ctor, args, locals, &mut fields);
            return Some(self.tagged(b, ctor, run, &fields));
        }
        let class = match self.carried(owner, self.facts.expression_bounds(expr)) {
            Carried::Flat(leaves) => {
                let mut values = Vec::new();
                self.field_values(b, ctor, args, locals, &mut values);
                return Some(LoweredValue::Flat {
                    leaves,
                    values: values.into(),
                });
            }
            Carried::One(class) => class,
        };
        if class == Class::Cell {
            return Some(LoweredValue::One(self.object(b, ctor, args, locals)));
        }
        if tagged(self.barb, owner) {
            return Some(LoweredValue::One(
                b.constant(class, u64::from(self.barb.tag(ctor))),
            ));
        }
        Some(LoweredValue::One(self.count(b, class, args, locals)))
    }

    /// An object of `ctor` holding `args`, stored as its shape says.
    pub(super) fn object(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
    ) -> ValueId {
        let mut fields = Vec::new();
        self.field_values(b, ctor, args, locals, &mut fields);
        let shape = self.cell_shape(b, ctor);
        b.cell(self.barb.tag(ctor), shape, &fields)
    }

    /// A tagged union of `ctor`, whose fields' leaves are `fields`: its tag,
    /// then each leaf in its slot, with inactive slots safe to pass or discard.
    pub(super) fn tagged(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        run: barb::Range,
        fields: &[ValueId],
    ) -> LoweredValue {
        let classes = &self.leaves[run.range()];
        let mut values: Vec<Option<ValueId>> = vec![None; classes.len()];
        values[0] = Some(b.constant(classes[0], u64::from(self.barb.tag(ctor))));
        for (&slot, &value) in self.slots(ctor, run).iter().zip(fields) {
            values[slot] = Some(met(b, value, classes[slot]));
        }
        let values: Vec<_> = values
            .into_iter()
            .zip(classes)
            .map(|(value, &class)| {
                value.unwrap_or_else(|| {
                    if class == Class::Buffer {
                        let empty = b.shape(&[]);
                        b.buffer_empty(empty)
                    } else {
                        b.constant(class, 0)
                    }
                })
            })
            .collect();
        LoweredValue::Flat {
            leaves: run,
            values: values.into(),
        }
    }

    /// Where in a tagged union's run each leaf of `ctor`'s fields is held,
    /// in order: numbers a machine holds in the slots after the tag, and
    /// arbitrary-precision ones after those, and the optional buffer last.
    pub(super) fn slots(&self, ctor: barb::CtorId, run: barb::Range) -> Vec<usize> {
        let classes = &self.leaves[run.range()];
        let scalars = classes[1..]
            .iter()
            .take_while(|&&class| !matches!(class, Class::Natural | Class::Buffer))
            .count();
        let (mut scalar, mut natural) = (0, 0);
        let mut slots = Vec::new();
        for carried in self.fields_carried(ctor).flatten() {
            for &class in self.classes(&carried) {
                if class == Class::Buffer {
                    slots.push(classes.len() - 1);
                } else if class == Class::Natural {
                    slots.push(1 + scalars + natural);
                    natural += 1;
                } else {
                    slots.push(1 + scalar);
                    scalar += 1;
                }
            }
        }
        slots
    }

    /// An empty sequence is an empty buffer; a step pushes its element onto
    /// the rest's buffer, taking that buffer's claim, and counts one more.
    fn construct_sequence(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
    ) -> LoweredValue {
        let owner = self.barb.ctor(ctor).owner;
        let barb::TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence's constructor belongs to a sequence");
        };
        let values = if ctor == empty {
            let shape = self.element_shape(b, push, usize::from(recursive == 0));
            let none = b.constant(Class::Word, 0);
            [b.buffer_empty(shape), none, none]
        } else {
            self.pushed(b, (ctor, recursive), args, locals)
        };
        LoweredValue::Flat {
            leaves: sequence_run(),
            values: values.as_slice().into(),
        }
    }

    /// A sequence of `ctor`, which pushes its element before its rest,
    /// field `recursive`: the rest's buffer, taking its claim, where the
    /// longer sequence starts, and one more than it counted.
    pub(super) fn pushed(
        &self,
        b: &mut Builder,
        (ctor, recursive): (barb::CtorId, usize),
        args: barb::Range,
        locals: &Locals,
    ) -> [ValueId; 3] {
        let atoms = self.barb.atoms(args);
        let rest = locals[atoms[recursive].0.index()]
            .as_ref()
            .expect("a sequence's rest is carried");
        let &[buffer, first, len] = rest.values() else {
            unreachable!("sequence representation must be a buffer, start offset and length");
        };
        let element = usize::from(recursive == 0);
        let fields = self.element_leaves(b, (ctor, element), atoms[element], locals);
        let shape = self.element_shape(b, ctor, element);
        let [pushed, earlier] = b.buffer_push(BufferSlice::new(buffer, first, len), shape, &fields);
        let one = b.constant(Class::Word, 1);
        [
            pushed,
            earlier,
            b.binary_at(Class::Word, Binary::Add, len, one),
        ]
    }

    /// The leaves of `value`, an element of a sequence pushed by `ctor` as
    /// its field `element`, each at the class the element is laid out at:
    /// none where the element carries nothing.
    pub(super) fn element_leaves(
        &self,
        b: &mut Builder,
        (ctor, element): (barb::CtorId, usize),
        value: barb::Atom,
        locals: &Locals,
    ) -> Vec<ValueId> {
        let Some(carried) = self.field_carried(ctor, element) else {
            return Vec::new();
        };
        let lowered = locals[value.0.index()]
            .as_ref()
            .expect("a carried element carries a value");
        lowered
            .values()
            .iter()
            .zip(self.classes(&carried))
            .map(|(&value, &class)| met(b, value, class))
            .collect()
    }

    /// A number built from constructors: nought, or one more than its field.
    pub(super) fn count(
        &self,
        b: &mut Builder,
        class: Class,
        args: barb::Range,
        locals: &Locals,
    ) -> ValueId {
        let Some(&atom) = self.barb.atoms(args).first() else {
            return b.constant(class, 0);
        };
        let one = b.constant(class, 1);
        let lowered = Self::scalar(locals, atom);
        crate::ir::arithmetic::lower(b, barb::Operation::Add, class, lowered, one)
    }

    /// A constructor's fields, each as the values it is held in, at the
    /// classes its field type says.
    ///
    /// What a value was worked out as says how wide it needs to be, not
    /// where it is kept: storing a number where a projection expects an
    /// arbitrary-precision one and reading it back would read a count as
    /// though it were an address.
    fn field_values(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
        out: &mut Vec<ValueId>,
    ) {
        for (atom, carried) in self.barb.atoms(args).iter().zip(self.fields_carried(ctor)) {
            let Some(carried) = carried else {
                continue;
            };
            let lowered = locals[atom.0.index()]
                .as_ref()
                .expect("a carried field to carry a value");
            for (&value, &class) in lowered.values().iter().zip(self.classes(&carried)) {
                out.push(met(b, value, class));
            }
        }
    }
}
