use super::{
    Binary, BufferPosition, BufferSlice, Built, BuiltRoutine, CallSite, Class, Fact, FunctionId,
    HostArgument, Known, Locals, Lowering, Parameter, Relation, Routine, RoutineArgument,
    SEQUENCE_LEAVES, Storage, ValueId, authority, byte_element, met,
};
use crate::ir::Builder;

pub(super) struct ExternalRoutine<'a> {
    pub(super) routine: &'a Routine,
    pub(super) arguments: &'a [HostArgument],
}

struct ByteRun {
    address: ValueId,
    len: ValueId,
    buffer: Option<ValueId>,
}

impl Lowering<'_> {
    /// The machine values a call to something outside hands over.
    ///
    /// A byte string is handed over where it lies: its bytes go in machine
    /// data and the routine reads the address and the length. Nothing about
    /// this is one routine's rule -- it is what the contract said the
    /// routine reads, so a second one taking a string needs nothing here.
    pub(super) fn outside_arguments(
        &self,
        b: &mut Builder,
        CallSite {
            function,
            arguments,
        }: CallSite,
        locals: &Locals,
        statics: &[Option<Fact>],
        ExternalRoutine {
            routine,
            arguments: host_args,
        }: ExternalRoutine<'_>,
    ) -> Vec<ValueId> {
        let mut args = Vec::with_capacity(host_args.len());
        let carried = self
            .barb
            .atoms(arguments)
            .iter()
            .zip(self.barb.params(function))
            .skip(authority(routine))
            .filter(|(_, ty)| self.carries[ty.index()] != Storage::Erased);
        for ((atom, _), host_arg) in carried.zip(host_args) {
            match host_arg {
                HostArgument::Value(_) => args.push(Self::scalar(locals, *atom)),
                HostArgument::Bytes => {
                    // Something outside reads bytes where they lie, which
                    // is somewhere only a value known before the program
                    // runs is. One worked out while it runs would have to
                    // be copied somewhere contiguous first, and nothing
                    // below here does that yet.
                    let whole = statics[atom.0.index()]
                        .as_ref()
                        .and_then(Fact::bytes)
                        .filter(|known| known.skip.is_none());
                    let bytes = whole.map(|known| known.value).map_or_else(
                        || {
                            self.record_error(format!(
                                "`{}` requires a byte string known at compile time, but this argument is computed at runtime",
                                self.barb.name(self.barb.function(function).name)
                            ));
                            Vec::new()
                        },
                        |literal| self.bytes(literal),
                    );
                    let data = b.data(&bytes);
                    args.push(b.address_of(data));
                    args.push(b.data_len(data));
                }
            }
        }
        args
    }

    /// A routine built here, called: what it answers.
    pub(super) fn built(
        &self,
        b: &mut Builder,
        call: CallSite,
        locals: &Locals,
        statics: &[Option<Fact>],
        built: BuiltRoutine<'_>,
    ) -> Vec<ValueId> {
        let carried = self.call_parameter_atoms(call, built.routine);
        match built.implementation {
            Built::Put(_) => {
                let mut args = Vec::with_capacity(carried.len() + 1);
                let mut buffers = Vec::new();
                for (&RoutineArgument { atom, ty }, takes) in
                    carried.iter().zip(&built.routine.parameters)
                {
                    match takes {
                        Parameter::Scalar(_) => args.push(Self::scalar(locals, atom)),
                        Parameter::StaticBytes | Parameter::Bytes | Parameter::Address => {
                            let bytes = self.byte_element(ty);
                            let run = self.run(b, atom, locals, statics, bytes);
                            // Where they start, and how many where it is asked.
                            args.extend([run.address, run.len].into_iter().take(takes.width()));
                            buffers.extend(run.buffer);
                        }
                    }
                }
                let result = b.call_one(built.primitive, &args);
                // The primitive read the bytes where they lie, so what holds
                // them goes only after it answers.
                for buffer in buffers {
                    b.keep(buffer);
                }
                vec![result]
            }
            Built::Read(_) => {
                let [leading @ .., RoutineArgument { atom: count, .. }] = &carried[..] else {
                    unreachable!("a read routine must take a byte count as its final argument");
                };
                let leading: Vec<_> = leading
                    .iter()
                    .map(|argument| Self::scalar(locals, argument.atom))
                    .collect();
                let bytes = self.filled_element(self.barb.function(call.function).result);
                let count = Self::scalar(locals, *count);
                Self::filled(b, built.primitive, &leading, count, bytes).to_vec()
            }
        }
    }

    /// The arguments a routine is called with past its authority, those
    /// carrying something, in order.
    fn call_parameter_atoms(
        &self,
        CallSite {
            function,
            arguments,
        }: CallSite,
        routine: &Routine,
    ) -> Vec<RoutineArgument> {
        self.barb
            .atoms(arguments)
            .iter()
            .zip(self.barb.params(function))
            .skip(authority(routine))
            .filter(|(_, ty)| self.carries[ty.index()] != Storage::Erased)
            .map(|(&atom, &ty)| RoutineArgument { atom, ty })
            .collect()
    }

    /// The class a byte string of type `ty` holds each byte at.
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

    /// The class the byte string a read answers holds each byte at: the
    /// first of the pair it answers.
    fn filled_element(&self, ty: barb::TypeId) -> Class {
        let barb::TypeShape::Product { constructor } = barb::type_shape(self.barb, ty) else {
            unreachable!("a read routine must return a pair");
        };
        self.byte_element(self.barb.fields(constructor)[0])
    }

    /// Room for `count` bytes, which the primitive fills, handed `leading`
    /// first: as many of them as it says it filled, and what it answered,
    /// which is more than `count` only where it refused.
    fn filled(
        b: &mut Builder,
        primitive: FunctionId,
        leading: &[ValueId],
        count: ValueId,
        element: Class,
    ) -> [ValueId; 4] {
        let count = met(b, count, Class::Word);
        let bytes = b.shape(&[element]);
        let room = b.buffer_room(count, bytes);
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

    /// The first `total` bytes where `data` lies, as a sequence of elements
    /// of `class`: pushed from the last, since a sequence grows at its front.
    pub(super) fn pushed_bytes(
        b: &mut Builder,
        start: ValueId,
        total: ValueId,
        class: Class,
    ) -> [ValueId; 3] {
        let bytes = b.shape(&[class]);
        let empty = b.buffer_empty(bytes);
        let none = b.constant(Class::Word, 0);
        let built = b.loop_(&[empty, none, none], &SEQUENCE_LEAVES, |b, state| {
            let (buffer, first, len) = (state[0], state[1], state[2]);
            let done = b.compare(Relation::Equal, len, total);
            b.exit_if(done, |b| b.break_(&[buffer, first, len]));
            let one = b.constant(Class::Word, 1);
            let rest = b.binary(Binary::Sub, total, len);
            let at = b.binary(Binary::Sub, rest, one);
            let base = b.convert(Class::Word, start);
            let place = b.binary(Binary::Add, base, at);
            let place = b.convert(Class::Address, place);
            let byte = b.load(crate::ir::Width::Byte, place, crate::ir::Offset::Bytes(0));
            let byte = b.convert(class, byte);
            let [longer, earlier] =
                b.buffer_push(BufferSlice::new(buffer, first, len), bytes, &[byte]);
            let more = b.binary(Binary::Add, len, one);
            b.continue_(&[longer, earlier, more]);
        });
        [built[0], built[1], built[2]]
    }

    /// The bytes a compile-time byte string holds, read off its encoding.
    ///
    /// # Panics
    /// If the constant is not the byte string its declaration said it is.
    pub(super) fn bytes(&self, literal: barb::ConstId) -> Vec<u8> {
        // A nominal string wraps its bytes; the bytes are what is handed over.
        let value = barb::single_field_constant(self.barb, self.barb.constant(literal));
        let barb::ConstantView::Spine(string) = value.view() else {
            unreachable!("a byte string is spine encoded");
        };
        string
            .to_bytes()
            .expect("a byte string's elements are byte-wide naturals")
    }
}
