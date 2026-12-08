use super::{
    Binary, BufferPosition, CallSite, Class, Fact, FunctionId, Known, Locals, Lowering, Parameter,
    Relation, Returns, Routine, RoutineArgument, Storage, ValueId, byte_element, met,
};
use crate::ir::{Builder, Offset, Width};

struct ByteRun {
    address: ValueId,
    len: ValueId,
    buffer: Option<ValueId>,
}

impl Lowering<'_> {
    /// Call what the target provides, as its contract says. Bytes are passed where
    /// they lie, and a routine that returns some fills a buffer made for them.
    pub(super) fn outside(
        &self,
        b: &mut Builder,
        call: CallSite,
        locals: &Locals,
        statics: &[Option<Fact>],
        (id, routine): (FunctionId, &Routine),
    ) -> Vec<ValueId> {
        let mut args = Vec::new();
        let mut buffers = Vec::new();
        let carried = self.call_parameter_atoms(call);
        for (&RoutineArgument { atom, ty }, takes) in carried.iter().zip(&routine.parameters) {
            match takes {
                Parameter::Scalar(_) => args.push(Self::scalar(locals, atom)),
                Parameter::Bytes => {
                    let run = self.run(b, atom, locals, statics, self.byte_element(ty));
                    args.extend([run.address, run.len]);
                    buffers.extend(run.buffer);
                }
            }
        }
        let results = if matches!(routine.returns, Returns::Filled(_)) {
            let count = args.pop().expect("there is room for some bytes");
            let bytes = self.filled_element(self.barb.function(call.function).result);
            Self::filled(b, id, &args, count, bytes).to_vec()
        } else {
            b.call(id, &args)
        };
        // A buffer must stay live until the routine finishes reading.
        if routine.can_return() {
            for buffer in buffers {
                b.keep(buffer);
            }
        }
        results
    }

    /// The byte of an argument that its place in the arguments, and then a place in
    /// it, name, in the array of addresses that `array` returns.
    pub(super) fn argument(
        &self,
        b: &mut Builder,
        call: CallSite,
        locals: &Locals,
        array: FunctionId,
    ) -> ValueId {
        let [argument, place] = &self.call_parameter_atoms(call)[..] else {
            unreachable!("an argument's byte is named by two places");
        };
        let array = b.call_one(array, &[]);
        let argument = Self::scalar(locals, argument.atom);
        let argument = Self::element(b, array, argument, self.word_bytes);
        let start = b.load(Width::Word, argument, Offset::Bytes(0));
        let place = Self::element(b, start, Self::scalar(locals, place.atom), 1);
        b.load_as(Width::Byte, place, Offset::Bytes(0), Class::fixed(8))
    }

    /// The 16-bit unit at a place in the string that `string` returns.
    pub(super) fn command_unit(
        &self,
        b: &mut Builder,
        call: CallSite,
        locals: &Locals,
        string: FunctionId,
    ) -> ValueId {
        let [place] = &self.call_parameter_atoms(call)[..] else {
            unreachable!("a unit is named by its place");
        };
        let start = b.call_one(string, &[]);
        let place = Self::element(b, start, Self::scalar(locals, place.atom), 2);
        b.load_as(Width::Bits16, place, Offset::Bytes(0), Class::fixed(16))
    }

    /// The address of `place` from `start`, where each takes `bytes`.
    fn element(b: &mut Builder, start: ValueId, place: ValueId, bytes: u64) -> ValueId {
        let start = b.convert(Class::Word, start);
        let place = b.convert(Class::Word, place);
        let bytes = b.constant(Class::Word, bytes);
        let offset = b.binary(Binary::Mul, place, bytes);
        let at = b.binary(Binary::Add, start, offset);
        b.convert(Class::Address, at)
    }

    /// Erased arguments take no machine slots.
    fn call_parameter_atoms(
        &self,
        CallSite {
            function,
            arguments,
        }: CallSite,
    ) -> Vec<RoutineArgument> {
        self.barb
            .atoms(arguments)
            .iter()
            .zip(self.barb.params(function))
            .filter(|(_, ty)| self.carries[ty.index()] != Storage::Erased)
            .map(|(&atom, &ty)| RoutineArgument { atom, ty })
            .collect()
    }

    pub(super) fn byte_element(&self, ty: barb::TypeId) -> Class {
        byte_element(self.barb, self.facts, &self.carries, ty)
    }

    /// A byte string, as where it starts and how many bytes a primitive
    /// reads there, and the buffer holding them if one does: where it lies
    /// in data if it is known before the program runs, and otherwise where
    /// its bytes lie in the buffer holding them.
    fn run(
        &self,
        b: &mut Builder,
        atom: barb::Atom,
        locals: &Locals,
        statics: &[Option<Fact>],
        element: Class,
    ) -> ByteRun {
        if let Some(Known { value, skip }) = statics[atom.0.index()].as_ref().and_then(Fact::bytes)
        {
            let bytes = self.bytes(value);
            let known = u64::try_from(bytes.len()).expect("a length fits 64 bits");
            let data = b.data(&bytes);
            let at = b.address_of(data);
            let len = b.data_len(data);
            let [address, len] = skip.map_or([at, len], |count| {
                let skipped = Self::skipped(b, Self::scalar(locals, count), len, Some(known));
                let start = b.convert(Class::Word, at);
                let start = b.binary(Binary::Add, start, skipped);
                let rest = b.binary(Binary::Sub, len, skipped);
                [b.convert(Class::Address, start), rest]
            });
            return ByteRun {
                address,
                len,
                buffer: None,
            };
        }
        let lowered = locals[atom.0.index()]
            .as_ref()
            .expect("a string passed to a routine must have a representation");
        let [buffer, first, len] = lowered.values() else {
            unreachable!("a byte string must have sequence representation");
        };
        let bytes = b.shape(&[element]);
        let at = b.buffer_at(BufferPosition::new(*buffer, *first), bytes);
        ByteRun {
            address: at,
            len: *len,
            buffer: Some(*buffer),
        }
    }

    fn filled_element(&self, ty: barb::TypeId) -> Filled {
        let barb::TypeShape::Product { constructor } = barb::type_shape(self.barb, ty) else {
            unreachable!("a read routine must return a pair");
        };
        let bytes = self.barb.fields(constructor)[0];
        Filled {
            element: self.byte_element(bytes),
            buffer: self.buffer(bytes),
        }
    }

    /// The reported byte count exceeds the supplied capacity only on refusal.
    fn filled(
        b: &mut Builder,
        primitive: FunctionId,
        leading: &[ValueId],
        count: ValueId,
        Filled { element, buffer }: Filled,
    ) -> [ValueId; 4] {
        let count = met(b, count, Class::Word);
        let bytes = b.shape(&[element]);
        let room = b.buffer_room(buffer, count, bytes);
        let start = b.constant(Class::Word, 0);
        let at = b.buffer_at(BufferPosition::new(room, start), bytes);
        let mut args = leading.to_vec();
        args.extend([at, count]);
        let result = b.call_one(primitive, &args);
        let read_failed = b.compare(Relation::Less, count, result);
        let got = b.if_(
            read_failed,
            &[Class::Word],
            |b| {
                let none = b.constant(Class::Word, 0);
                b.yield_(&[none]);
            },
            |b| b.yield_(&[result]),
        )[0];
        [room, start, got, result]
    }

    /// Read a compile-time byte string's encoding.
    ///
    /// # Panics
    /// If the constant is not the byte string its declaration specified.
    pub(super) fn bytes(&self, literal: barb::ConstId) -> Vec<u8> {
        let value = barb::single_field_constant(self.barb, self.barb.constant(literal));
        let barb::ConstantView::Spine(string) = value.view() else {
            unreachable!("a byte string is spine encoded");
        };
        string
            .to_bytes()
            .expect("a byte string's elements are byte-wide naturals")
    }
}

/// The bytes a routine fills: what each is held as, and the type of the
/// buffer holding them.
#[derive(Clone, Copy)]
struct Filled {
    element: Class,
    buffer: crate::ir::TypeId,
}
