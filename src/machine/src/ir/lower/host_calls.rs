use super::{
    Binary, BufferPosition, CallSite, Class, Fact, FunctionId, Known, Locals, Lowering, Parameter,
    Relation, Returns, Routine, RoutineArgument, Storage, ValueId, byte_element, met,
};
use crate::ir::data_layout::ByteView;
use crate::ir::{Alignment, BufferSlice, Builder, Offset, Width};
use crate::platform::PIECES;

struct ByteRun {
    address: ValueId,
    len: ValueId,
    buffer: Option<ValueId>,
}

impl Lowering<'_> {
    /// Calls a routine of the target. Byte strings are passed by address,
    /// without copying them. If the routine fills in bytes, they go to a new
    /// buffer, or after the bytes that it was given to fill onto.
    pub(super) fn outside(
        &self,
        b: &mut Builder,
        call: CallSite,
        locals: &Locals,
        statics: &[Option<Fact>],
        (id, routine): (FunctionId, &Routine),
    ) -> Vec<ValueId> {
        let Passed {
            mut args,
            buffers,
            onto,
        } = self.passed(b, call, locals, statics, routine);
        let results = if matches!(routine.returns, Returns::Filled(_)) {
            let count = args.pop().expect("there is room for some bytes");
            let bytes = self.filled_element(self.barb.function(call.function).result);
            let call = Fill {
                routine: id,
                leading: &args,
                count,
                bytes,
            };
            match onto {
                Some(sequence) => Self::filled_onto(b, &call, sequence),
                None => Self::filled(b, &call),
            }
        } else {
            b.call(id, &args)
        };
        if routine.can_return() {
            for buffer in buffers {
                b.keep(buffer);
            }
        }
        results
    }

    fn passed(
        &self,
        b: &mut Builder,
        call: CallSite,
        locals: &Locals,
        statics: &[Option<Fact>],
        routine: &Routine,
    ) -> Passed {
        let mut passed = Passed {
            args: Vec::new(),
            buffers: Vec::new(),
            onto: None,
        };
        let carried = self.call_parameter_atoms(call);
        for (&RoutineArgument { atom, ty }, takes) in carried.iter().zip(&routine.parameters) {
            let run = match takes {
                Parameter::Scalar(class) => {
                    passed
                        .args
                        .push(number(b, Self::scalar(locals, atom), *class));
                    continue;
                }
                Parameter::Onto => {
                    passed.onto = self.onto(b, atom, locals, statics);
                    continue;
                }
                Parameter::Bytes => self.run(b, atom, locals, statics, self.byte_element(ty)),
                Parameter::Pieces => self.pieces(b, atom, locals, ty),
            };
            passed.args.extend([run.address, run.len]);
            passed.buffers.extend(run.buffer);
        }
        passed
    }

    /// Returns the arguments of `call` that exist at run time. Erased ones
    /// aren't passed.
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

    /// Returns the address of a byte string, how many bytes it spans, and its
    /// buffer. If the string is known at compile time, the address points into
    /// the image's data and there is no buffer.
    fn run(
        &self,
        b: &mut Builder,
        atom: barb::Atom,
        locals: &Locals,
        statics: &[Option<Fact>],
        element: Class,
    ) -> ByteRun {
        // A known list of wider numbers lies in its buffer as any other does.
        let is_wide = element.width().is_some_and(|bits| bits > 8);
        let known = statics[atom.0.index()].as_ref().and_then(Fact::bytes);
        if !is_wide && let Some(known) = known {
            return self.known_run(b, known, locals);
        }
        let lowered = locals[atom.0.index()]
            .as_ref()
            .expect("a string passed to a routine must have a representation");
        let BufferSlice { buffer, start, len } = b.list_slice(lowered.values());
        let shape = b.shape(&[element]);
        let address = b.buffer_at(BufferPosition::new(buffer, start), shape);
        // The length of a list of wider numbers is passed in bytes: the
        // distance from its first element to its end.
        let len = if is_wide {
            let end = b.binary(Binary::Add, start, len);
            let end = b.buffer_at(BufferPosition::new(buffer, end), shape);
            let end = b.convert(Class::Word, end);
            let at = b.convert(Class::Word, address);
            b.binary(Binary::Sub, end, at)
        } else {
            len
        };
        ByteRun {
            address,
            len,
            buffer: Some(buffer),
        }
    }

    fn known_run(&self, b: &mut Builder, Known { value, skip }: Known, locals: &Locals) -> ByteRun {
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
        ByteRun {
            address,
            len,
            buffer: None,
        }
    }

    /// Returns the sequence that the routine fills onto. The result is `None`
    /// if it is known to be empty, because the bytes then go to a new buffer.
    fn onto(
        &self,
        b: &mut Builder,
        atom: barb::Atom,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> Option<BufferSlice> {
        let known = statics[atom.0.index()].as_ref().and_then(Fact::bytes);
        if known.is_some_and(|Known { value, .. }| self.constant_length(value) == 0) {
            return None;
        }
        let lowered = locals[atom.0.index()]
            .as_ref()
            .expect("a sequence filled onto must have a representation");
        let slice = b.list_slice(lowered.values());
        (b.known_number(slice.len) != Some(0)).then_some(slice)
    }

    /// Writes the addresses and lengths of the first [`PIECES`] byte strings in
    /// a list to an array in this function's frame. Returns the array and how
    /// many strings it holds.
    fn pieces(
        &self,
        b: &mut Builder,
        atom: barb::Atom,
        locals: &Locals,
        ty: barb::TypeId,
    ) -> ByteRun {
        let lowered = locals[atom.0.index()]
            .as_ref()
            .expect("byte strings passed to a routine must have a representation");
        let BufferSlice {
            buffer,
            start: first,
            len,
        } = b.list_slice(lowered.values());
        let piece = self.piece(b, ty);
        let word_bytes = u32::try_from(self.word_bytes).expect("a word of a few bytes");
        let align = Alignment::new(word_bytes).expect("a word is a power of two bytes");
        let pairs = b.frame(PIECES * 2 * word_bytes, align);
        let len = word(b, len);
        let most = b.constant(Class::Word, u64::from(PIECES));
        let fewer = b.compare(Relation::Less, len, most);
        let count = b.if_(
            fewer,
            &[Class::Word],
            |b| b.yield_(&[len]),
            |b| b.yield_(&[most]),
        )[0];
        let first = word(b, first);
        let zero = b.constant(Class::Word, 0);
        b.loop_(&[zero, pairs], &[], |b, state| {
            let [at, pair] = [state[0], state[1]];
            let more = b.compare(Relation::Less, at, count);
            b.exit_unless(more, |b| b.break_(&[]));
            let index = b.binary(Binary::Add, first, at);
            self.pair(b, &piece, BufferPosition::new(buffer, index), pair);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, at, one);
            let stride = b.constant(Class::Word, u64::from(2 * word_bytes));
            let following = b.binary(Binary::Add, pair, stride);
            b.continue_(&[next, following]);
        });
        ByteRun {
            address: pairs,
            len: count,
            buffer: Some(buffer),
        }
    }

    /// Writes the address and the length of the byte string at `place` to
    /// `pair`.
    fn pair(&self, b: &mut Builder, piece: &Piece, place: BufferPosition, pair: ValueId) {
        let held = self
            .read_field(b, piece.push, piece.at, 0, |b, class, leaf| {
                b.buffer_field(class, piece.shape, place, leaf)
            })
            .expect("a byte string is carried");
        // A short string may be stored inside the list's buffer. The caller
        // keeps that buffer live until the routine returns.
        let ByteView { address, len } = Self::byte_view(b, &held);
        let bytes = word(b, len);
        b.store(Width::Word, pair, Offset::Words(0), address);
        b.store(Width::Word, pair, Offset::Words(1), bytes);
    }

    /// Returns how a list of byte strings stores each string.
    fn piece(&self, b: &mut Builder, ty: barb::TypeId) -> Piece {
        let list = super::peeled(self.barb, ty).expect("a list is not cyclic");
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, list)
        else {
            unreachable!("byte strings are passed as a list of them");
        };
        let at = usize::from(recursive == 0);
        Piece {
            push,
            at,
            shape: self.stored_shape(b, push, at..at + 1),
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

    /// Calls a routine that fills a new buffer. A result greater than the
    /// capacity means that it failed.
    fn filled(b: &mut Builder, call: &Fill<'_>) -> Vec<ValueId> {
        let count = met(b, call.count, Class::Word);
        let bytes = b.shape(&[call.bytes.element]);
        let room = b.buffer_room(call.bytes.buffer, count, bytes);
        let start = b.constant(Class::Word, 0);
        let at = b.buffer_at(BufferPosition::new(room, start), bytes);
        let [result, got] = Self::fill(b, call, at, count);
        Self::filled_result(b, BufferSlice::new(room, start, got), result)
    }

    /// Calls a routine that adds bytes after `sequence`, whose claim this
    /// takes. If the buffer is unshared and has room, the bytes go into it, as
    /// with an append.
    fn filled_onto(b: &mut Builder, call: &Fill<'_>, sequence: BufferSlice) -> Vec<ValueId> {
        let count = met(b, call.count, Class::Word);
        let bytes = b.shape(&[call.bytes.element]);
        let [start, len] = [sequence.start, sequence.len].map(|value| word(b, value));
        let held = BufferSlice::new(sequence.buffer, start, len);
        let [room, start] = b.buffer_reserve(held, count, bytes);
        let end = b.binary(Binary::Add, start, len);
        let at = b.buffer_at(BufferPosition::new(room, end), bytes);
        let [result, got] = Self::fill(b, call, at, count);
        let longer = b.binary(Binary::Add, len, got);
        Self::filled_result(b, BufferSlice::new(room, start, longer), result)
    }

    fn filled_result(b: &Builder, slice: BufferSlice, status: ValueId) -> Vec<ValueId> {
        let form = b.list_form(slice.buffer);
        form.pack(slice.buffer, slice.start, slice.len)
            .iter()
            .copied()
            .chain([status])
            .collect()
    }

    /// Calls the routine with room for `count` bytes at `at`. Returns its
    /// result and how many bytes it filled, which is zero if it failed.
    fn fill(b: &mut Builder, call: &Fill<'_>, at: ValueId, count: ValueId) -> [ValueId; 2] {
        let mut args = call.leading.to_vec();
        args.extend([at, count]);
        let result = b.call_one(call.routine, &args);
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
        [result, got]
    }

    /// Returns how many elements a constant list of numbers has. The numbers
    /// may have any width.
    pub(super) fn constant_length(&self, literal: barb::ConstId) -> u64 {
        let value = barb::single_field_constant(self.barb, self.barb.constant(literal));
        let barb::ConstantView::Spine(list) = value.view() else {
            unreachable!("a list of numbers is spine encoded");
        };
        u64::try_from(list.length()).expect("a length fits 64 bits")
    }

    /// Returns the bytes of a constant byte string.
    ///
    /// # Panics
    /// If the constant isn't a byte string.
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

/// Converts a number to the `class` that a routine takes. Earlier checks proved
/// that it fits, but it may still be held as a natural.
fn number(b: &mut Builder, value: ValueId, class: Class) -> ValueId {
    if b.class(value) == Class::Natural {
        b.convert(class, value)
    } else {
        value
    }
}

fn word(b: &mut Builder, value: ValueId) -> ValueId {
    if b.class(value) == Class::Word {
        value
    } else {
        b.convert(Class::Word, value)
    }
}

/// The arguments of a routine, the buffers that must stay live until it
/// returns, and the sequence that it fills onto, if any.
struct Passed {
    args: Vec<ValueId>,
    buffers: Vec<ValueId>,
    onto: Option<BufferSlice>,
}

/// A call to a routine that fills in bytes. `leading` are the arguments before
/// the address of the room, and `count` is how many bytes there is room for.
struct Fill<'a> {
    routine: FunctionId,
    leading: &'a [ValueId],
    count: ValueId,
    bytes: Filled,
}

/// The place of the string in an element of a list: field `at` of the
/// constructor `push`, stored with `shape`.
struct Piece {
    push: barb::CtorId,
    at: usize,
    shape: crate::ir::ShapeId,
}

/// The class of a filled element, and the type of the buffer that holds them.
#[derive(Clone, Copy)]
struct Filled {
    element: Class,
    buffer: crate::ir::TypeId,
}
