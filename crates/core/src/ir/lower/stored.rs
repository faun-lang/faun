use barb::CtorId;

use super::{Callee, Carried, Class, Locals, LoweredValue, Lowering};
use crate::ir::data_layout::ByteView;
use crate::ir::packing::StoredField;
use crate::ir::{BufferPosition, Builder, Relation, ShapeId, TypeId, ValueId};

pub(super) struct OwnedArguments {
    pub(super) locals: Vec<Option<LoweredValue>>,
    pub(super) anchors: Vec<ValueId>,
}

impl Lowering<'_> {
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
                    form,
                });
                classes.extend([Class::Address, Class::Word]);
            } else if let Some(carried) = self.field_carried(ctor, at) {
                classes.extend_from_slice(self.classes(&carried));
            }
        }
        b.shape_storing(&classes, &stored)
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

    pub(super) fn view_at(
        b: &mut Builder,
        carried: Carried,
        mut read: impl FnMut(&mut Builder, Class, u32) -> ValueId,
        index: &mut u32,
    ) -> LoweredValue {
        let data = read(b, Class::Address, *index);
        let len = read(b, Class::Word, *index + 1);
        *index += 2;
        let zero = b.constant(Class::Word, 0);
        LoweredValue::of(carried, &[data, zero, len])
    }

    pub(super) fn own_bytes(&self, b: &mut Builder, value: LoweredValue) -> LoweredValue {
        if !value.is_byte_view(b) {
            return value;
        }
        self.own_view(b, &value).0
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
                .is_some_and(|value| value.is_byte_view(b))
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
            if !value.is_byte_view(b) {
                replaced[at] = Some(value);
                continue;
            }
            let (value, anchor) = self.own_view(b, &value);
            replaced[at] = Some(value);
            anchors.push(anchor);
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
                at == item && self.stored.field(push, 1 - recursive).is_some()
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
            // An empty buffer is shared with the image. There is nothing to write.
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
