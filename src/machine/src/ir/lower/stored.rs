use barb::CtorId;

use super::demand::pushes;
use super::tagged_text::{Fields, TextSlot};
use super::{Callee, Carried, Class, Locals, LoweredValue, Lowering, Storage};
use crate::ir::data_layout::{ByteView, StoredList};
use crate::ir::packing::StoredField;
use crate::ir::{BufferPosition, Builder, Relation, ShapeId, TypeId, ValueId};

pub(super) struct OwnedArguments {
    pub(super) locals: Vec<Option<LoweredValue>>,
    pub(super) anchors: Vec<ValueId>,
}

#[derive(Clone, Copy)]
pub(super) struct ViewOwner {
    length: ValueId,
    buffer: TypeId,
}

impl Lowering<'_> {
    /// Returns whether every element that the program adds to a sequence with
    /// `ctor` is built with the first constructor of a sum. The tag then needs
    /// no storage. `at` is the element's field.
    pub(super) fn one_tag(&self, ctor: CtorId, at: usize) -> bool {
        let sum = self.barb.fields(ctor)[at];
        matches!(self.carries[sum.index()], Storage::Tagged(_))
            && pushes(self.barb, ctor)
            && self.facts.field_bounds(self.barb, ctor, at).high == Some(0)
    }

    pub(super) fn stored_shape(
        &self,
        b: &mut Builder,
        ctor: CtorId,
        range: std::ops::Range<usize>,
    ) -> ShapeId {
        let mut classes = Vec::new();
        let mut stored = Vec::new();
        for at in range {
            if let Some(form) = self.stored.field(ctor, at) {
                stored.push(StoredField {
                    index: classes.len(),
                    length: classes.len() + 1,
                    form,
                });
                classes.extend([Class::Address, Class::Word]);
            } else if let Some(carried) = self.field_carried(ctor, at) {
                let base = classes.len();
                classes.extend_from_slice(self.classes(&carried));
                if self.one_tag(ctor, at) {
                    classes[base] = Class::fixed(0);
                }
                for slot in self.nested_text(ctor, at) {
                    classes[base + slot.owner] = Class::Address;
                    classes[base + slot.start] = Class::fixed(0);
                    classes[base + slot.length] = Class::Word;
                    stored.push(StoredField {
                        index: base + slot.owner,
                        length: base + slot.length,
                        form: slot.form,
                    });
                }
            }
        }
        b.shape_storing(&classes, &stored)
    }

    pub(super) fn stores_field(&self, ctor: CtorId, at: usize) -> bool {
        self.stored.field(ctor, at).is_some() || !self.nested_text(ctor, at).is_empty()
    }

    pub(super) fn stores_text(&self, ctor: CtorId) -> bool {
        self.stored.has_bounded()
            && (0..self.barb.fields(ctor).len()).any(|at| self.stores_field(ctor, at))
    }

    fn nested_text(&self, ctor: CtorId, at: usize) -> Vec<TextSlot> {
        Fields {
            program: self.barb,
            facts: self.facts,
            carries: &self.carries,
            leaves: &self.leaves,
            stored: self.stored,
            tags: &self.dense_tags,
        }
        .nested(ctor, at)
    }

    pub(super) fn encode_field(
        &self,
        b: &mut Builder,
        ctor: CtorId,
        at: usize,
        lowered: &LoweredValue,
        carried: Carried,
    ) -> Vec<ValueId> {
        let layout = self.nested_text(ctor, at);
        let mut values = lowered.values().to_vec();
        for slot in &layout {
            let bytes = b.shape(&[Class::fixed(8)]);
            let data = b.buffer_at(
                BufferPosition::new(values[slot.owner], values[slot.start]),
                bytes,
            );
            values[slot.owner] = data;
            values[slot.start] = b.constant(Class::fixed(0), 0);
        }
        let one_tag = self.one_tag(ctor, at);
        if one_tag {
            values[0] = b.constant(Class::fixed(0), 0);
        }
        let classes = self.classes(&carried);
        for (index, value) in values.iter_mut().enumerate().skip(usize::from(one_tag)) {
            if !layout
                .iter()
                .any(|slot| slot.owner == index || slot.start == index)
            {
                *value = self.fit_owned(b, *value, classes[index]);
            }
        }
        values
    }

    pub(super) fn read_field(
        &self,
        b: &mut Builder,
        ctor: CtorId,
        at: usize,
        mut index: u32,
        mut read: impl FnMut(&mut Builder, Class, u32) -> ValueId,
    ) -> Option<LoweredValue> {
        let carried = self.field_carried(ctor, at)?;
        if let Some(form) = self.stored.field(ctor, at) {
            return Some(self.view_at(b, carried, read, index, form));
        }
        let layout = self.nested_text(ctor, at);
        let one_tag = self.one_tag(ctor, at);
        let classes = self.classes(&carried);
        let mut values = Vec::new();
        for (leaf, &class) in classes.iter().enumerate() {
            let value = if leaf == 0 && one_tag {
                b.constant(class, 0)
            } else if layout.iter().any(|slot| slot.owner == leaf) {
                read(b, Class::Address, index)
            } else if layout.iter().any(|slot| slot.start == leaf) {
                b.constant(Class::Word, 0)
            } else if let Some(len) = layout
                .iter()
                .find(|slot| slot.length == leaf)
                .and_then(|slot| slot.form.exact_length())
            {
                b.constant(Class::Word, len)
            } else {
                read(b, class, index)
            };
            values.push(value);
            index += 1;
        }
        for slot in layout {
            let Class::Buffer(buffer) = classes[slot.owner] else {
                unreachable!("text slice")
            };
            self.byte_views.borrow_mut().insert(
                values[slot.owner],
                ViewOwner {
                    length: values[slot.length],
                    buffer,
                },
            );
        }
        Some(LoweredValue::of(carried, &values))
    }

    pub(super) fn keep_local(b: &mut Builder, arg: ValueId, class: Class) -> ValueId {
        if b.class(arg) == Class::Address && matches!(class, Class::Buffer(_)) {
            arg
        } else {
            super::met(b, arg, class)
        }
    }

    pub(super) fn fit_owned(&self, b: &mut Builder, arg: ValueId, class: Class) -> ValueId {
        if b.class(arg) == Class::Address && matches!(class, Class::Buffer(_)) {
            let view = self.byte_views.borrow()[&arg];
            let routine = self.owner_routine(b, view.buffer);
            b.call_one(routine, &[arg, view.length])
        } else {
            super::met(b, arg, class)
        }
    }

    pub(super) fn byte_view(b: &mut Builder, value: &LoweredValue) -> ByteView {
        let slice = b.list_slice(value.values());
        let class = Class::fixed(8);
        let shape = b.shape(&[class]);
        ByteView {
            address: b.buffer_at(BufferPosition::new(slice.buffer, slice.start), shape),
            len: slice.len,
        }
    }

    fn view_at(
        &self,
        b: &mut Builder,
        carried: Carried,
        mut read: impl FnMut(&mut Builder, Class, u32) -> ValueId,
        index: u32,
        form: StoredList,
    ) -> LoweredValue {
        let data = read(b, Class::Address, index);
        let len = match form.exact_length() {
            Some(len) => b.constant(Class::Word, len),
            None => read(b, Class::Word, index + 1),
        };
        let zero = b.constant(Class::Word, 0);
        let Class::Buffer(buffer) = self.classes(&carried)[0] else {
            unreachable!("text slice")
        };
        self.byte_views.borrow_mut().insert(
            data,
            ViewOwner {
                length: len,
                buffer,
            },
        );
        LoweredValue::of(carried, &[data, zero, len])
    }

    pub(super) fn own_bytes(&self, b: &mut Builder, value: LoweredValue) -> LoweredValue {
        if value.is_byte_view(b) {
            return self.own_view(b, &value).0;
        }
        self.own_nested(b, value).0
    }

    fn has_nested_view(&self, value: &LoweredValue) -> bool {
        self.stored.has_bounded()
            && value
                .values()
                .iter()
                .any(|id| self.byte_views.borrow().contains_key(id))
    }

    fn own_nested(&self, b: &mut Builder, value: LoweredValue) -> (LoweredValue, Vec<ValueId>) {
        if !self.has_nested_view(&value) {
            return (value, Vec::new());
        }
        let run = value.leaves();
        let mut values = value.values().to_vec();
        let mut anchors = Vec::new();
        for (&class, value) in self.leaves[run.range()].iter().zip(&mut values) {
            if b.class(*value) == Class::Address && matches!(class, Class::Buffer(_)) {
                anchors.push(*value);
                *value = self.fit_owned(b, *value, class);
            }
        }
        (LoweredValue::of(Carried::Flat(run), &values), anchors)
    }

    pub(super) fn local_field(&self, b: &mut Builder, value: LoweredValue) -> LoweredValue {
        if let [data, start, length] = value.values()
            && value.is_byte_view(b)
            && !(b.known_number(*start) == Some(0)
                && self
                    .byte_views
                    .borrow()
                    .get(data)
                    .is_some_and(|view| view.length == *length))
        {
            return self.own_bytes(b, value);
        }
        value
    }

    fn own_view(&self, b: &mut Builder, value: &LoweredValue) -> (LoweredValue, ValueId) {
        let run = value.leaves();
        let Class::Buffer(ty) = self.leaves[run.range()][0] else {
            unreachable!("a view materializes as a byte slice");
        };
        let view = Self::byte_view(b, value);
        let owner = self.owner_routine(b, ty);
        let buffer = b.call_one(owner, &[view.address, view.len]);
        let zero = b.constant(Class::Word, 0);
        (
            LoweredValue::of(Carried::Flat(run), &[buffer, zero, view.len]),
            view.address,
        )
    }

    pub(super) fn arguments_with_owners(
        &self,
        b: &mut Builder,
        function: barb::FnId,
        arguments: barb::Range,
        locals: &Locals,
    ) -> Option<OwnedArguments> {
        let args = self.barb.atoms(arguments);
        let is_view = |atom: &barb::Atom| {
            locals[atom.0.index()]
                .as_ref()
                .is_some_and(|value| value.is_byte_view(b) || self.has_nested_view(value))
        };
        if !self.stored.has_bounded() || !args.iter().any(is_view) {
            return None;
        }
        let owned: Vec<_> = args
            .iter()
            .enumerate()
            .filter(|&(at, atom)| is_view(atom) && !self.accepts_view(function, at))
            .map(|(_, atom)| atom.0.index())
            .collect();
        if owned.is_empty() {
            return None;
        }
        let mut replaced = locals.to_vec();
        let mut anchors = Vec::new();
        for at in owned {
            let value = replaced[at].take().expect("the argument is carried");
            replaced[at] = Some(if value.is_byte_view(b) {
                let (value, anchor) = self.own_view(b, &value);
                anchors.push(anchor);
                value
            } else {
                let (value, nested) = self.own_nested(b, value);
                anchors.extend(nested);
                value
            });
        }
        Some(OwnedArguments {
            locals: replaced,
            anchors,
        })
    }

    fn accepts_view(&self, function: barb::FnId, at: usize) -> bool {
        use barb::SequenceOperation::{Append, Drop, Length, Replace, Take};
        match &self.callees[function.index()] {
            Callee::Sequence(Drop | Length | Take) => at == 0,
            Callee::Sequence(operation @ (Append | Replace)) => {
                let list = self.barb.params(function)[0];
                let Some(list) = super::peeled(self.barb, list) else {
                    return false;
                };
                let barb::TypeShape::Sequence {
                    push, recursive, ..
                } = barb::type_shape(self.barb, list)
                else {
                    return false;
                };
                let item = if *operation == Append { 1 } else { 2 };
                at == item && self.stores_field(push, 1 - recursive)
            }
            Callee::External { routine, .. } => routine.parameters.iter().all(|parameter| {
                matches!(
                    parameter,
                    crate::platform::Parameter::Scalar(_) | crate::platform::Parameter::Bytes
                )
            }),
            _ => false,
        }
    }

    fn owner_routine(&self, b: &mut Builder, ty: TypeId) -> crate::ir::FunctionId {
        *self.byte_owners.borrow_mut().entry(ty).or_insert_with(|| {
            let routine = b.define_routine(
                "bounded.own",
                &[Class::Address, Class::Word],
                &[Class::Buffer(ty)],
                |b, args| {
                    let view = ByteView {
                        address: args[0],
                        len: args[1],
                    };
                    own(b, ty, view);
                },
            );
            b.mark_bounded_copy(routine);
            routine
        })
    }
}

fn own(b: &mut Builder, ty: TypeId, view: ByteView) {
    let shape = b.shape(&[Class::fixed(8)]);
    let zero = b.constant(Class::Word, 0);
    let empty = b.compare(Relation::Equal, view.len, zero);
    b.if_(
        empty,
        &[],
        |b| {
            // The empty buffer is a constant in the image, so nothing is
            // written.
            let buffer = b.buffer_empty(ty, shape);
            b.ret(&[buffer]);
        },
        |b| {
            let fresh = b.buffer_room(ty, view.len, shape);
            let destination = b.buffer_at(BufferPosition::new(fresh, zero), shape);
            view.copy_to(b, destination);
            b.ret(&[fresh]);
        },
    );
}

impl LoweredValue {
    pub(super) fn is_byte_view(&self, b: &Builder) -> bool {
        matches!(self, Self::Flat { values, .. }
            if values.len() == 3 && b.class(values[0]) == Class::Address)
    }
}
