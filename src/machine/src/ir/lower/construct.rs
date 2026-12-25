use super::{
    Binary, BufferSlice, COUNTED, Carried, Class, Locals, LoweredValue, Lowering, Storage, ValueId,
    counted, tagged,
};
use crate::ir::Builder;

impl Lowering<'_> {
    /// A tag is which constructor it is. A number's empty constructor is
    /// zero and its other one counts up -- which is not the same as its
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
        if self.is_sequence(owner) {
            return Some(self.construct_sequence(b, ctor, args, locals));
        }
        if let Storage::Tagged(run) | Storage::Signed(run) = self.carries[owner.index()] {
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
        if class.is_cell() {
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
        self.object_fields(b, ctor, args, locals, &mut fields);
        let shape = self.cell_shape(b, ctor);
        let ty = self.cells(self.barb.ctor(ctor).owner);
        b.cell(ty, self.barb.tag(ctor), shape, &fields)
    }

    /// A tagged union of `ctor`, whose fields' leaves are `fields`: its tag,
    /// then each leaf in its slot, with inactive slots safe to pass or discard.
    /// Or the one word that is both.
    pub(super) fn tagged(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        run: barb::Range,
        fields: &[ValueId],
    ) -> LoweredValue {
        if self.is_signed(ctor) {
            return self.signed(b, ctor, run, fields[0]);
        }
        let classes = &self.leaves[run.range()];
        let mut values: Vec<Option<ValueId>> = vec![None; classes.len()];
        values[0] = Some(b.constant(classes[0], u64::from(self.barb.tag(ctor))));
        for (&slot, &value) in self.slots(ctor, run).iter().zip(fields) {
            values[slot] = Some(Self::keep_local(b, value, classes[slot]));
        }
        let values: Vec<_> = values
            .into_iter()
            .zip(classes)
            .map(|(value, &class)| {
                value.unwrap_or_else(|| {
                    let empty = b.shape(&[]);
                    match class {
                        Class::Buffer(ty) => b.buffer_empty(b.built_type(ty), empty),
                        Class::Cell(ty) => b.cell(b.built_type(ty), 0, empty, &[]),
                        // A field this constructor lacks is a number of its
                        // class all the same, since packing reads it.
                        _ => b.constant(class, class.facts().map_or(0, |bounds| bounds.low)),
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
    /// in order: each class has its own slots, filled from the first.
    pub(super) fn slots(&self, ctor: barb::CtorId, run: barb::Range) -> Vec<usize> {
        if let Some(plan) = self.dense_tags.get(&self.barb.ctor(ctor).owner) {
            return plan.places[&ctor].clone();
        }
        let classes = &self.leaves[run.range()];
        let first = |kind| classes.iter().position(|&slot| counted(slot) == Some(kind));
        let mut next: [usize; COUNTED] =
            std::array::from_fn(|kind| first(kind).unwrap_or(classes.len()));
        let mut scalar = 1;
        let mut slots = Vec::new();
        for carried in self.fields_carried(ctor).flatten() {
            for &class in self.classes(&carried) {
                let slot = counted(class).map_or(&mut scalar, |kind| &mut next[kind]);
                slots.push(*slot);
                *slot += 1;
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
            BufferSlice::new(b.buffer_empty(self.buffer(owner), shape), none, none)
        } else {
            self.pushed(b, ctor, recursive, args, locals)
        };
        let Storage::Seq(leaves) = self.carries[owner.index()] else {
            unreachable!("a sequence is held as one");
        };
        LoweredValue::list(leaves, b.list_form(values.buffer), values)
    }

    /// A sequence of `ctor`, which pushes its element before its rest,
    /// field `recursive`: the rest's buffer, taking its claim, where the
    /// longer sequence starts, and one more than it counted.
    fn pushed(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        recursive: usize,
        args: barb::Range,
        locals: &Locals,
    ) -> BufferSlice {
        let atoms = self.barb.atoms(args);
        let rest = locals[atoms[recursive].0.index()]
            .as_ref()
            .expect("a sequence's rest is carried");
        let rest = b.list_slice(rest.values());
        let element = usize::from(recursive == 0);
        let fields = self.element_leaves(b, ctor, element, atoms[element], locals);
        let shape = self.element_shape(b, ctor, element);
        let [pushed, earlier] = b.buffer_push(rest, shape, &fields);
        let one = b.constant(Class::Word, 1);
        BufferSlice::new(
            pushed,
            earlier,
            b.binary_at(Class::Word, Binary::Add, rest.len, one),
        )
    }

    /// The leaves of `value`, an element of a sequence pushed by `ctor` as
    /// its field `element`, each at the class the element is laid out at:
    /// none where the element carries nothing.
    pub(super) fn element_leaves(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        element: usize,
        value: barb::Atom,
        locals: &Locals,
    ) -> Vec<ValueId> {
        let Some(carried) = self.field_carried(ctor, element) else {
            return Vec::new();
        };
        let lowered = locals[value.0.index()]
            .as_ref()
            .expect("a carried element carries a value");
        if self.stored.field(ctor, element).is_some() {
            let view = Self::byte_view(b, lowered);
            return vec![view.address, view.len];
        }
        let lowered = self.own_bytes(b, lowered.clone());
        self.encode_field(b, ctor, element, &lowered, carried)
    }

    /// A number built from constructors: zero, or one more than its field.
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
        let one = b.constant(class.down_to_zero(), 1);
        let lowered = Self::scalar(locals, atom);
        self.arithmetic()
            .lower(b, barb::Operation::Add, class, lowered, one)
    }

    /// A constructor's fields, each as the values it is held in, at the
    /// classes its field type says.
    ///
    /// What a value was evaluated as says how wide it needs to be, not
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
            let lowered = self.local_field(b, lowered.clone());
            for (&value, &class) in lowered.values().iter().zip(self.classes(&carried)) {
                out.push(Self::keep_local(b, value, class));
            }
        }
    }

    fn object_fields(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
        out: &mut Vec<ValueId>,
    ) {
        if !self.stored.has_bounded() {
            self.field_values(b, ctor, args, locals, out);
            return;
        }
        for (at, &atom) in self.barb.atoms(args).iter().enumerate() {
            out.extend(self.element_leaves(b, ctor, at, atom, locals));
        }
    }
}
