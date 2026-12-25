use super::flow::LoopStart;
use super::{
    Binary, BufferSlice, CallSite, Callee, Carried, Class, Fact, FunctionId, Known, Locals,
    LoweredValue, Lowering, PrependOrder, Relation, ReturnValue, ValueId, below, bits_counted, met,
    width,
};
use crate::ir::Builder;

/// Where a dropped sequence starts if nothing is left of it.
#[derive(Clone, Copy)]
enum DroppedStart {
    /// Inside its buffer, since a push onto an empty sequence writes before
    /// where it starts.
    Held,
    /// Anywhere, since nothing reads an empty one's start.
    Unread,
}

impl Lowering<'_> {
    // A float instruction produces a full word. Keep any tighter
    // interval proved for its bit pattern without masking the result.
    fn float_result(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        result: ValueId,
    ) -> ReturnValue<LoweredValue> {
        let value = match self.width(expr) {
            class @ Class::Bounded(_) => b.fit_word(class, result),
            _ => result,
        };
        ReturnValue::Value(LoweredValue::One(value))
    }

    /// The value of the next local, `binding`, which the expressions of
    /// `later` may read.
    pub(super) fn bound(
        &self,
        b: &mut Builder,
        binding: barb::ExprId,
        mut later: impl Iterator<Item = barb::ExprId>,
        modular: Option<[barb::Atom; 3]>,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        if let Some(result) = self.byte_order_as_equality(b, binding, &mut later, locals) {
            return ReturnValue::Value(result);
        }
        if let barb::Expr::Call(function, arguments) = self.barb.expr(binding)
            && matches!(
                self.callees[function.index()],
                Callee::Sequence(barb::SequenceOperation::Drop)
            )
            && later.all(|expr| self.leaves_empty_unread(expr, locals.len()))
        {
            let dropped = self.dropped(b, binding, arguments, locals, DroppedStart::Unread);
            return ReturnValue::Value(dropped);
        }
        self.body_expr(b, binding, modular, locals, statics)
    }

    /// Whether `expr` reads where the sequence `local` starts only where it
    /// is not empty: it asks its length, or matches it and leaves it out of
    /// the empty arm.
    fn leaves_empty_unread(&self, expr: barb::ExprId, local: usize) -> bool {
        let is_local = |barb::Atom(read): barb::Atom| read.index() == local;
        match self.barb.expr(expr) {
            barb::Expr::Atom(atom) => !is_local(atom),
            barb::Expr::Static(_) => true,
            barb::Expr::Con(_, args) => !self.barb.atoms(args).iter().copied().any(is_local),
            barb::Expr::Call(function, args) => {
                matches!(
                    self.callees[function.index()],
                    Callee::Sequence(barb::SequenceOperation::Length)
                ) || !self.barb.atoms(args).iter().copied().any(is_local)
            }
            barb::Expr::Match(value, arms) => self.barb.arms(arms).iter().all(|arm| {
                let owner = self.barb.ctor(arm.ctor).owner;
                let holds_some = is_local(value)
                    && matches!(
                        barb::type_shape(self.barb, owner),
                        barb::TypeShape::Sequence { empty, .. } if empty != arm.ctor
                    );
                let bindings = self.barb.bindings(arm.body.bindings);
                holds_some
                    || bindings
                        .iter()
                        .chain([&arm.body.tail])
                        .all(|&inner| self.leaves_empty_unread(inner, local))
            }),
        }
    }

    /// Record the first thing this tier cannot lay out. Emission has no
    /// error channel of its own -- a region is built by callbacks that
    /// answer values -- so the failure is kept here and read back once the
    /// body is built, which is where lowering can still reject the program.
    pub(super) fn record_error(&self, why: String) {
        let mut error = self.error.borrow_mut();
        if error.is_none() {
            *error = Some(why);
        }
    }

    /// An instruction where the tier below has one, a platform routine where
    /// something outside answers, and a call otherwise. An argument that
    /// carries nothing is not passed.
    #[expect(
        clippy::too_many_lines,
        reason = "one dispatch over every kind of callee"
    )]
    pub(super) fn call(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        function: barb::FnId,
        arguments: barb::Range,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        if let Some(tag) = self.ascii_test(expr, function, arguments, statics) {
            return ReturnValue::Value(LoweredValue::One(
                b.constant(self.width(expr), u64::from(self.barb.tag(tag))),
            ));
        }
        if !self.is_loop_back_edge(expr)
            && !self.onward.borrow().contains(&expr)
            && self.width(expr) == Class::fixed(1)
            && let Some(result) = self.byte_limit_test(b, function, arguments, locals)
        {
            return ReturnValue::Value(result);
        }
        if let Some(result) = self.direct_byte_equality(b, expr, function, arguments, locals) {
            return ReturnValue::Value(result);
        }
        let call = CallSite {
            function,
            arguments,
        };
        if let Some(filled) = self.repetition(b, expr, call, locals) {
            return ReturnValue::Value(filled);
        }
        let owned = self.arguments_with_owners(b, function, arguments, locals);
        let locals = owned.as_ref().map_or(locals, |owned| &owned.locals);
        let (results, result_class) = match &self.callees[function.index()] {
            Callee::Instruction(operation) => {
                // An operand the enclosing branch bounds is read at the
                // width it is proven to have. Left a natural, it would be
                // read at the operation's width, which on a narrow word is
                // several words and a division to take them apart.
                let mut args = self.call_arguments(function, arguments, locals);
                for (value, &bound) in args.iter_mut().zip(self.facts.argument_bounds(expr)) {
                    if b.class(*value) == Class::Natural && width(bound) != Class::Natural {
                        *value = narrowed(b, *value, bound);
                    }
                }
                if matches!(operation, barb::Operation::Add | barb::Operation::Mul)
                    && let Some(affine) = self.facts.affine(expr)
                {
                    let atoms = self.barb.atoms(arguments);
                    let passed = (atoms.len() == args.len()).then(|| Passed {
                        atoms,
                        values: &args,
                    });
                    return ReturnValue::Value(LoweredValue::One(
                        self.affine(b, expr, affine, locals, passed),
                    ));
                }
                return ReturnValue::Value(LoweredValue::One(
                    self.instruction(b, expr, *operation, &args),
                ));
            }
            Callee::Rotation(rotation) => {
                let args = self.call_arguments(function, arguments, locals);
                let bits = b.constant(Class::fixed(7), u64::from(rotation.bits));
                let count = self.operation(
                    b,
                    barb::Operation::Mod,
                    Class::fixed(u16::try_from(rotation.bits.ilog2()).expect("rotation width")),
                    &[args[1], bits],
                );
                let two = b.constant(Class::fixed(2), 2);
                let factor = self.operation(
                    b,
                    barb::Operation::Pow,
                    Class::fixed(rotation.bits),
                    &[two, count],
                );
                let wide = if rotation.bits <= 32 {
                    Class::fixed(rotation.bits * 2)
                } else {
                    Class::Natural
                };
                let moved = self.operation(b, barb::Operation::Mul, wide, &[args[0], factor]);
                let modulus = if rotation.bits < 64 {
                    b.constant(Class::fixed(rotation.bits + 1), 1u64 << rotation.bits)
                } else {
                    b.natural(&(num_bigint::BigUint::from(1u8) << usize::from(rotation.bits)))
                };
                let low = self.operation(
                    b,
                    barb::Operation::Mod,
                    Class::fixed(rotation.bits),
                    &[moved, modulus],
                );
                let high = self.operation(
                    b,
                    barb::Operation::Div,
                    Class::fixed(rotation.bits),
                    &[moved, modulus],
                );
                let rotated = self.operation(
                    b,
                    barb::Operation::Add,
                    Class::fixed(rotation.bits),
                    &[low, high],
                );
                return ReturnValue::Value(LoweredValue::One(b.convert(self.width(expr), rotated)));
            }
            Callee::Float(float) => {
                let args = self.call_arguments(function, arguments, locals);
                let args = patterns(b, float.format, &args);
                let result = b.float(*float, &args);
                return self.float_result(b, expr, result);
            }
            &Callee::Detected { float, fallback } => {
                let pattern = Class::fixed(float.format.bits());
                let args = self.call_arguments(function, arguments, locals);
                let args = patterns(b, float.format, &args);
                let split =
                    self.splits
                        .exact_split(expr)
                        .map_or(super::fused::Split::Tested, |split| {
                            super::fused::Split::Proven {
                                product: split.product.and_then(|local| {
                                    match locals[local.index()].as_ref()?.values() {
                                        &[product] => Some(met(b, product, pattern)),
                                        _ => None,
                                    }
                                }),
                            }
                        });
                let result = super::fused::fused(b, float, &args, fallback, split);
                return ReturnValue::Value(LoweredValue::One(result));
            }
            &Callee::Truncation { format, fallback } => {
                let args = self.call_arguments(function, arguments, locals);
                let result = truncation(b, format, args[0], fallback, self.width(expr));
                return ReturnValue::Value(LoweredValue::One(result));
            }
            &Callee::WideFloat(routine) => {
                let mut args = self.call_arguments(function, arguments, locals);
                for (at, arg) in args.iter_mut().enumerate() {
                    let required = b.parameter_classes(routine)[at];
                    *arg = met(b, *arg, required);
                }
                let result = b.call(routine, &args)[0];
                return self.float_result(b, expr, result);
            }
            &Callee::Count(count, plan) => {
                let args = self.call_arguments(function, arguments, locals);
                // What is counted is below the count's width, which facts
                // proved before recognizing it, so reading it there takes
                // nothing off.
                let value = if b.class(args[0]).fits(Class::fixed(count.bits), b.word()) {
                    args[0]
                } else {
                    b.convert(Class::fixed(count.bits), args[0])
                };
                let counted = bits_counted(b, count, value, plan);
                return ReturnValue::Value(LoweredValue::One(b.convert(self.width(expr), counted)));
            }
            &Callee::Tags(conversion) => {
                let args = self.call_arguments(function, arguments, locals);
                if let barb::TagConversion::Same { yes, no } = conversion {
                    let equals = barb::Operation::Equals { yes, no };
                    let same = self.operation(b, equals, self.width(expr), &args);
                    return ReturnValue::Value(LoweredValue::One(same));
                }
                let converted =
                    converted_tag(self.arithmetic(), b, conversion, args[0], self.width(expr));
                return ReturnValue::Value(LoweredValue::One(converted));
            }
            Callee::Sequence(barb::SequenceOperation::Length) => {
                return ReturnValue::Value(LoweredValue::One(
                    self.length(b, expr, arguments, locals, statics),
                ));
            }
            Callee::Sequence(barb::SequenceOperation::Drop) => {
                return ReturnValue::Value(self.dropped(
                    b,
                    expr,
                    arguments,
                    locals,
                    DroppedStart::Held,
                ));
            }
            Callee::Sequence(barb::SequenceOperation::Take) => {
                return ReturnValue::Value(self.taken(b, arguments, locals));
            }
            Callee::Sequence(barb::SequenceOperation::Replace) => {
                let call = CallSite {
                    function,
                    arguments,
                };
                let kept = self.without_emptied(b, expr, call, locals);
                let locals = kept.as_deref().unwrap_or(locals);
                return ReturnValue::Value(self.replaced(b, expr, call, locals));
            }
            Callee::Sequence(barb::SequenceOperation::Append) => {
                let call = CallSite {
                    function,
                    arguments,
                };
                let kept = self.without_emptied(b, expr, call, locals);
                let locals = kept.as_deref().unwrap_or(locals);
                return ReturnValue::Value(self.appended(b, call, locals));
            }
            Callee::Sequence(
                operation @ (barb::SequenceOperation::ReverseOnto
                | barb::SequenceOperation::Prepend),
            ) => {
                let order = if *operation == barb::SequenceOperation::ReverseOnto {
                    PrependOrder::Reverse
                } else {
                    PrependOrder::Forward
                };
                return ReturnValue::Value(self.prepended(
                    b,
                    CallSite {
                        function,
                        arguments,
                    },
                    locals,
                    order,
                ));
            }
            Callee::External { id, routine } => {
                let call = CallSite {
                    function,
                    arguments,
                };
                let results = self.outside(b, call, locals, statics, (*id, routine));
                if !routine.can_return() {
                    return ReturnValue::Never;
                }
                (results, routine.result_class())
            }
            Callee::Inline { params, returns } => {
                let mut args = self.call_arguments(function, arguments, locals);
                // A held loop continuing to the next round of a held loop
                // holding it leaves for it.
                if self.onward.borrow().contains(&expr) {
                    for (arg, &required) in args.iter_mut().zip(params) {
                        *arg = met(b, *arg, required);
                    }
                    b.break_(&args);
                    return ReturnValue::Never;
                }
                if self.is_loop_back_edge(expr) {
                    for (arg, &required) in args.iter_mut().zip(params) {
                        *arg = met(b, *arg, required);
                    }
                    b.continue_(&args);
                    return ReturnValue::Never;
                }
                // The loop iterates at the classes its parameters are,
                // which is where it starts too, however narrow what starts
                // it is.
                self.fit_loop_args(b, expr, function, &mut args, params);
                if let Some(enclosing_loop) = self.enclosing_loop(function) {
                    self.lower_nested_loop(b, function, &args, enclosing_loop);
                    return ReturnValue::Never;
                }
                let Some(left) = self.inlined(
                    b,
                    function,
                    LoopStart {
                        held: params,
                        args: &args,
                    },
                    returns,
                ) else {
                    return ReturnValue::Never;
                };
                if let Some(owned) = owned {
                    for anchor in owned.anchors {
                        b.keep(anchor);
                    }
                }
                (left, None)
            }
            Callee::Function(callee) => {
                let callee = *callee;
                let reserve = self.reserve_builder(
                    b,
                    expr,
                    CallSite {
                        function,
                        arguments,
                    },
                    locals,
                );
                let mut args =
                    self.arguments_with_buffer(function, arguments, locals, reserve.as_ref());
                for (at, arg) in args.iter_mut().enumerate() {
                    let required = b.parameter_classes(callee)[at];
                    *arg = met(b, *arg, required);
                }
                if self.is_loop_back_edge(expr) {
                    b.continue_(&args);
                    return ReturnValue::Never;
                }
                // A held loop continuing to the next round of the function
                // holding it leaves for it.
                if self.onward.borrow().contains(&expr) {
                    b.break_(&args);
                    return ReturnValue::Never;
                }
                let results = b.call(callee, &args);
                if let Some(owned) = owned {
                    for anchor in owned.anchors {
                        b.keep(anchor);
                    }
                }
                (results, None)
            }
            &Callee::AsLength(checked) => {
                let args = self.call_arguments(function, arguments, locals);
                let number = args[0];
                let held = b.class(number);
                let within = |most| {
                    held.facts()
                        .and_then(|facts| facts.high)
                        .is_some_and(|high| high <= most)
                };
                if let Some((most, fail)) = checked.filter(|&(most, _)| !within(most)) {
                    // A number a word holds is compared as one.
                    let class = if held.fits(Class::Word, b.word()) {
                        Class::Word
                    } else {
                        Class::Natural
                    };
                    let lowered = b.constant(Class::Word, most);
                    let most = b.convert(class, lowered);
                    let number = if held == class {
                        number
                    } else {
                        b.convert(class, number)
                    };
                    let past = b.compare(Relation::Less, most, number);
                    b.fail_if(past, fail);
                }
                let class = self.width(expr);
                return ReturnValue::Value(LoweredValue::One(if b.class(number) == class {
                    number
                } else {
                    b.convert(class, number)
                }));
            }
            &(Callee::TooLong(fail) | Callee::NeverCalled(fail)) => {
                b.call(fail, &[]);
                return ReturnValue::Never;
            }
            Callee::Unreachable => unreachable!("a lowered call must have been demanded"),
        };
        self.lower_call_result(b, expr, function, &results, result_class)
    }

    /// One sequence's elements put before another's, in order or reversed:
    /// the buffer holding them, where in it they start, and how many.
    fn prepended(
        &self,
        b: &mut Builder,
        CallSite {
            function,
            arguments,
        }: CallSite,
        locals: &Locals,
        order: PrependOrder,
    ) -> LoweredValue {
        let &[from, onto] = self.barb.atoms(arguments) else {
            unreachable!("a prepend is of two sequences");
        };
        let sequence = self.barb.params(function)[0];
        let shape = self.sequence_shape(b, sequence);
        let leaves = locals[onto.0.index()]
            .as_ref()
            .expect("a prepended sequence is carried")
            .leaves();
        let lowered = |atom: barb::Atom| {
            locals[atom.0.index()]
                .as_ref()
                .expect("a prepended sequence is carried")
                .values()
        };
        let (from, onto) = (b.list_slice(lowered(from)), b.list_slice(lowered(onto)));
        let [buffer, first] = if order == PrependOrder::Reverse {
            b.buffer_prepend(onto, from, shape)
        } else {
            b.buffer_extend(from, onto, shape)
        };
        let len = b.binary_at(Class::Word, Binary::Add, onto.len, from.len);
        LoweredValue::list(
            leaves,
            b.list_form(buffer),
            BufferSlice::new(buffer, first, len),
        )
    }

    /// A sequence without as many of its first elements as a count says:
    /// the same buffer, from that many elements on.
    fn dropped(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        arguments: barb::Range,
        locals: &Locals,
        start: DroppedStart,
    ) -> LoweredValue {
        let &[sequence, count] = self.barb.atoms(arguments) else {
            unreachable!("a drop is of a sequence and a count");
        };
        let sequence = locals[sequence.0.index()]
            .as_ref()
            .expect("a dropped sequence is carried");
        let leaves = sequence.leaves();
        let BufferSlice {
            buffer,
            start: first,
            len,
        } = b.list_slice(sequence.values());
        let count = self.drop_count(b, expr, Self::scalar(locals, count));
        if b.class(count).fits(Class::Word, b.word()) {
            let rest = b.binary_at(Class::Word, Binary::Monus, len, count);
            let skipped = match start {
                DroppedStart::Held => b.binary_at(Class::Word, Binary::Sub, len, rest),
                DroppedStart::Unread => count,
            };
            let later = b.binary(Binary::Add, first, skipped);
            return LoweredValue::list(
                leaves,
                b.list_form(buffer),
                BufferSlice::new(buffer, later, rest),
            );
        }
        let bounded = self.bounded_length(b, expr, len);
        let skipped = Self::skipped(b, count, bounded, None);
        let later = b.binary(Binary::Add, first, skipped);
        let rest = b.binary_at(Class::Word, Binary::Sub, len, skipped);
        LoweredValue::list(
            leaves,
            b.list_form(buffer),
            BufferSlice::new(buffer, later, rest),
        )
    }

    /// A sequence's first elements: the same buffer from the same start,
    /// holding fewer, so nothing is copied.
    pub(super) fn taken(
        &self,
        b: &mut Builder,
        arguments: barb::Range,
        locals: &Locals,
    ) -> LoweredValue {
        let &[sequence, count] = self.barb.atoms(arguments) else {
            unreachable!("a take is of a sequence and a count");
        };
        let sequence = locals[sequence.0.index()]
            .as_ref()
            .expect("a taken sequence is carried");
        let leaves = sequence.leaves();
        let BufferSlice {
            buffer,
            start: first,
            len,
        } = b.list_slice(sequence.values());
        let kept = Self::take_count(b, Self::scalar(locals, count), len);
        LoweredValue::list(
            leaves,
            b.list_form(buffer),
            BufferSlice::new(buffer, first, kept),
        )
    }

    /// A sequence followed by one more element: written after its last,
    /// where nothing else holds its buffer and there is room.
    fn appended(
        &self,
        b: &mut Builder,
        CallSite {
            function,
            arguments,
        }: CallSite,
        locals: &Locals,
    ) -> LoweredValue {
        let &[sequence, value] = self.barb.atoms(arguments) else {
            unreachable!("an append is of a sequence and an element");
        };
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, self.barb.params(function)[0])
        else {
            unreachable!("an append is to a sequence");
        };
        let sequence = locals[sequence.0.index()]
            .as_ref()
            .expect("an appended sequence is carried");
        let leaves = sequence.leaves();
        let BufferSlice {
            buffer,
            start: first,
            len,
        } = b.list_slice(sequence.values());
        let element = usize::from(recursive == 0);
        let fields = self.element_leaves(b, push, element, value, locals);
        let shape = self.element_shape(b, push, element);
        let [written, start] =
            b.buffer_append(BufferSlice::new(buffer, first, len), shape, &fields);
        let one = b.constant(Class::Word, 1);
        let longer = b.binary_at(Class::Word, Binary::Add, len, one);
        LoweredValue::list(
            leaves,
            b.list_form(written),
            BufferSlice::new(written, start, longer),
        )
    }

    /// A sequence with the element a count reaches replaced by a value: the
    /// same buffer written where nothing else holds it, and the sequence
    /// unchanged where the count reaches past its last.
    fn replaced(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        call: CallSite,
        locals: &Locals,
    ) -> LoweredValue {
        let &[sequence, count, value] = self.barb.atoms(call.arguments) else {
            unreachable!("a replacement is of a sequence, a count and a value");
        };
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, self.barb.params(call.function)[0])
        else {
            unreachable!("a replacement is of a sequence");
        };
        let sequence = locals[sequence.0.index()]
            .as_ref()
            .expect("a replaced sequence is carried");
        let leaves = sequence.leaves();
        let BufferSlice {
            buffer,
            start: first,
            len,
        } = b.list_slice(sequence.values());
        let element = usize::from(recursive == 0);
        let fields = self.element_leaves(b, push, element, value, locals);
        let shape = self.element_shape(b, push, element);
        let count = Self::scalar(locals, count);
        let sequence = BufferSlice::new(buffer, first, len);
        let written = if self.facts.replacement_in_bounds(expr) || below(b, count, len) {
            let index = met(b, count, Class::Word);
            b.buffer_replace(sequence, index, shape, &fields).to_vec()
        } else {
            Self::checked_replace(b, sequence, count, shape, &fields)
        };
        LoweredValue::list(
            leaves,
            b.list_form(written[0]),
            BufferSlice::new(written[0], written[1], len),
        )
    }

    fn checked_replace(
        b: &mut Builder,
        sequence: BufferSlice,
        index: ValueId,
        shape: super::ShapeId,
        fields: &[ValueId],
    ) -> Vec<ValueId> {
        // Compare before narrowing. Clamping the index to the length
        // would leave this test unchanged, and a successful index fits.
        let within = b.word().compare(b, Relation::Less, index, sequence.len);
        let classes = [b.class(sequence.buffer), Class::Word];
        b.if_(
            within,
            &classes,
            |b| {
                let index = met(b, index, Class::Word);
                let written = b.buffer_replace(sequence, index, shape, fields);
                b.yield_(&written);
            },
            |b| b.yield_(&[sequence.buffer, sequence.start]),
        )
    }

    /// As many of `len` as `count` says, or all of them where it says more:
    /// a word, since it is no more than `len` is. Where `len` is `known`
    /// and `count` can be no more, it is `count`, and nothing is asked.
    pub(super) fn skipped(
        b: &mut Builder,
        count: ValueId,
        len: ValueId,
        known: Option<u64>,
    ) -> ValueId {
        if let Some(count) = Self::known_count(b, count, len, known) {
            return count;
        }
        let word = b.word();
        if let Class::Bounded(_) = b.class(count)
            && !b.class(count).fits(Class::Word, word)
        {
            let more = word.compare(b, Relation::Less, len, count);
            return b.if_(
                more,
                &[Class::Word],
                |b| b.yield_(&[len]),
                // No more than `len` here, so its low word is all of it.
                |b| {
                    let count = b.convert(Class::Word, count);
                    b.yield_(&[count]);
                },
            )[0];
        }
        if b.class(count) == Class::Natural {
            return Self::natural_skipped(b, count, len);
        }
        let class = Class::Word;
        let (wide_count, wide_len) = (met(b, count, class), met(b, len, class));
        let more = b.compare(Relation::Less, wide_len, wide_count);
        let skipped = b.if_(
            more,
            &[class],
            |b| b.yield_(&[wide_len]),
            |b| b.yield_(&[wide_count]),
        )[0];
        met(b, skipped, Class::Word)
    }

    fn take_count(b: &mut Builder, count: ValueId, len: ValueId) -> ValueId {
        let class = b.class(count);
        // A narrow result fits a subregister on a 64-bit target. The branch
        // can forward a whole word or materialize a single known count.
        if b.word().bits() != 64
            || class.width().is_none_or(|bits| bits > 32)
            || class
                .facts()
                .is_some_and(|bounds| bounds.high == Some(bounds.low))
        {
            return Self::skipped(b, count, len, None);
        }
        if let Some(count) = Self::known_count(b, count, len, None) {
            return count;
        }
        let count = met(b, count, Class::Word);
        let len = met(b, len, Class::Word);
        let shorter = b.compare(Relation::Less, len, count);
        let shorter = b.convert(Class::fixed(1), shorter);
        // A minimum is at most its count operand, even on the length arm.
        b.select_at(class.down_to_zero(), shorter, len, count)
    }

    /// The count a drop passes, as the number range analysis bounds it at
    /// where it is passed, such as a position below a length a guard
    /// compared, where a word holds that number.
    fn drop_count(&self, b: &mut Builder, expr: barb::ExprId, count: ValueId) -> ValueId {
        match self.facts.argument_bounds(expr).get(1) {
            Some(&bound)
                if b.class(count) == Class::Natural && width(bound).fits(Class::Word, b.word()) =>
            {
                narrowed(b, count, bound)
            }
            _ => count,
        }
    }

    /// As many of `len` as the natural `count` says, or all of them. Where
    /// the count is below the length it is a number, which a length held
    /// narrower than half a word proves small.
    fn natural_skipped(b: &mut Builder, count: ValueId, len: ValueId) -> ValueId {
        let wide_len = met(b, len, Class::Natural);
        let within = b.compare(Relation::Less, count, wide_len);
        b.if_(
            within,
            &[Class::Word],
            |b| {
                let count = b.convert(Class::Word, count);
                b.yield_(&[count]);
            },
            |b| {
                let len = met(b, len, Class::Word);
                b.yield_(&[len]);
            },
        )[0]
    }

    /// `len`, the length of the sequence a call's first argument is, held
    /// as narrow as range analysis bounds that argument where it is narrower
    /// than a word.
    fn bounded_length(&self, b: &mut Builder, expr: barb::ExprId, len: ValueId) -> ValueId {
        match self.facts.argument_bounds(expr).first() {
            Some(&bounds) if narrower_than_word(b, bounds) => {
                b.fit_word(Class::Bounded(bounds), len)
            }
            _ => len,
        }
    }

    fn known_count(
        b: &mut Builder,
        count: ValueId,
        len: ValueId,
        known: Option<u64>,
    ) -> Option<ValueId> {
        let most = b.class(count).facts()?.high?;
        let known = known.or_else(|| b.class(len).facts().map(|facts| facts.low))?;
        (most <= known).then(|| met(b, count, Class::Word))
    }

    /// How many elements a sequence holds, which is its length leaf.
    ///
    /// Known bytes are as many as they are, less as many as were dropped from
    /// the front of them, without asking the buffer they were built into.
    pub(super) fn length(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        arguments: barb::Range,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ValueId {
        let [sequence] = self.barb.atoms(arguments) else {
            unreachable!("a length is of one sequence");
        };
        let len = if let Some(Known { value, skip }) =
            statics[sequence.0.index()].as_ref().and_then(Fact::bytes)
        {
            let known = self.constant_length(value);
            let total = b.constant(Class::Word, known);
            skip.map_or(total, |count| {
                let skipped = Self::skipped(b, Self::scalar(locals, count), total, Some(known));
                b.binary(Binary::Sub, total, skipped)
            })
        } else {
            let values = locals[sequence.0.index()]
                .as_ref()
                .expect("a counted sequence is carried")
                .values();
            b.list_length(values)
        };
        // A length is held in a word, which is what the tier above was told
        // a length can be; only a class with no greatest number needs it
        // converted, and one narrower than a word is the bound range
        // analysis proved.
        let class = self.width(expr);
        match class {
            Class::Natural => b.convert(class, len),
            Class::Bounded(bounds) if narrower_than_word(b, bounds) => b.fit_word(class, len),
            _ => len,
        }
    }

    /// What a call answers: what its result type does, which is nothing
    /// ever where that type has no values -- and at the width the name it
    /// calls was declared at, which the caller may hold wider.
    fn lower_call_result(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        function: barb::FnId,
        results: &[ValueId],
        result_class: Option<Class>,
    ) -> ReturnValue<LoweredValue> {
        let result = self.barb.function(function).result;
        self.return_kind(result).map(|()| {
            let carried = self.carried(result, self.facts.expression_bounds(expr));
            let Carried::One(class) = carried else {
                return LoweredValue::of(carried, results);
            };
            let value = *results.first().expect("a result where a type carries one");
            LoweredValue::One(if result_class == Some(Class::Word) {
                value
            } else if result_class.is_some_and(|result_class| !result_class.fits(class, b.word())) {
                b.convert(class, value)
            } else {
                value
            })
        })
    }

    /// The machine values a call hands over: each carried argument's, end
    /// to end.
    fn call_arguments(
        &self,
        function: barb::FnId,
        args: barb::Range,
        locals: &Locals,
    ) -> Vec<ValueId> {
        self.arguments_with_buffer(function, args, locals, None)
    }

    fn arguments_with_buffer(
        &self,
        function: barb::FnId,
        args: barb::Range,
        locals: &Locals,
        reserve: Option<&(usize, LoweredValue)>,
    ) -> Vec<ValueId> {
        let mut values = Vec::new();
        for (at, ((atom, ty), &used)) in self
            .barb
            .atoms(args)
            .iter()
            .zip(self.barb.params(function))
            .zip(&self.takes[function.index()])
            .enumerate()
        {
            if !used || !self.carries[ty.index()].carried() {
                continue;
            }
            if let Some((index, slice)) = reserve
                && *index == at
            {
                values.extend_from_slice(slice.values());
            } else {
                let lowered = locals[atom.0.index()]
                    .as_ref()
                    .expect("a demanded call argument to carry a value");
                values.extend_from_slice(lowered.values());
            }
        }
        values
    }

    // A bounded countdown can start with its final buffer. Leave walks
    // over lists to in-place reuse, which may need no allocation at all.
    fn reserve_builder(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        call: CallSite,
        locals: &Locals,
    ) -> Option<(usize, LoweredValue)> {
        let (output, count) = self.facts.counted_builder(call.function)?;
        let bounds = self.facts.argument_bounds(expr);
        let params = self.barb.params(call.function);
        let list = params[output];
        // Avoid speculatively allocating a large result before the first step.
        if bounds.get(output)?.high != Some(0)
            || !matches!(bounds.get(count)?.high, Some(1..=255))
            || !self.takes[call.function.index()][output]
            || !matches!(
                barb::type_shape(self.barb, params[count]),
                barb::TypeShape::Natural { .. }
            )
        {
            return None;
        }
        let super::Storage::Seq(leaves) = self.carries[list.index()] else {
            return None;
        };
        let atom = self.barb.atoms(call.arguments)[count];
        let LoweredValue::One(len) = locals[atom.0.index()].as_ref()? else {
            return None;
        };
        let slice = self.initial_buffer(b, list, *len, None);
        Some((
            output,
            LoweredValue::list(leaves, b.list_form(slice.buffer), slice),
        ))
    }

    /// A value repeated onto a list known to be empty: a fresh buffer filled
    /// with it, where [`Self::repeated_byte`] finds that a fill writes it.
    fn repetition(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        call: CallSite,
        locals: &Locals,
    ) -> Option<LoweredValue> {
        let repeated = self.facts.repeated(call.function)?;
        let &[element, count, _] = self.barb.atoms(call.arguments) else {
            return None;
        };
        let &[_, _, list] = self.barb.params(call.function) else {
            return None;
        };
        let onto = self.facts.argument_bounds(expr).get(2)?;
        let super::Storage::Seq(leaves) = self.carries[list.index()] else {
            return None;
        };
        let &Some(LoweredValue::One(count)) = &locals[count.0.index()] else {
            return None;
        };
        if onto.high != Some(0) || !b.class(count).fits(Class::Word, b.word()) {
            return None;
        }
        let element = locals[element.0.index()].as_ref();
        let field = self.repeated_byte(b, call.function, repeated, element)?;
        let slice = self.initial_buffer(b, list, count, Some(field));
        Some(LoweredValue::list(leaves, b.list_form(slice.buffer), slice))
    }

    /// A fresh buffer of `count` elements that are `field`, or with room for
    /// as many and none in it.
    fn initial_buffer(
        &self,
        b: &mut Builder,
        list: barb::TypeId,
        count: ValueId,
        field: Option<ValueId>,
    ) -> BufferSlice {
        let shape = self.sequence_shape(b, list);
        let len = b.convert(Class::Word, count);
        let ty = self.buffer(list);
        let zero = b.constant(Class::Word, 0);
        let empty = b.compare(Relation::Equal, len, zero);
        let buffer = b.if_(
            empty,
            &[Class::Buffer(ty)],
            |b| {
                let buffer = b.buffer_empty(ty, shape);
                b.yield_(&[buffer]);
            },
            |b| {
                let buffer = match field {
                    Some(field) => b.buffer_repeat(ty, count, &[field], shape),
                    None => b.buffer_room(ty, len, shape),
                };
                b.yield_(&[buffer]);
            },
        )[0];
        BufferSlice::new(buffer, zero, if field.is_some() { len } else { zero })
    }

    fn fit_loop_args(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        function: barb::FnId,
        args: &mut [ValueId],
        required: &[Class],
    ) {
        if b.word().bits() != 32 {
            for (arg, &class) in args.iter_mut().zip(required) {
                *arg = b.convert(class, *arg);
            }
            return;
        }
        let bounds = self.facts.argument_bounds(expr);
        let mut next = 0;
        for (at, (&ty, &used)) in self
            .barb
            .params(function)
            .iter()
            .zip(&self.takes[function.index()])
            .enumerate()
        {
            if !used || !self.carries[ty.index()].carried() {
                continue;
            }
            let carried = self.carried(ty, barb::Bounds::ANY);
            for _ in self.classes(&carried) {
                let arg = args[next];
                let class = required[next];
                let fits = matches!(carried, Carried::One(_))
                    && matches!(b.class(arg), Class::Word | Class::Bounded(_))
                    && matches!(class, Class::Bounded(_))
                    && bounds
                        .get(at)
                        .is_some_and(|&bound| width(bound).fits(class, b.word()));
                args[next] = if fits {
                    b.fit_word(class, arg)
                } else {
                    b.convert(class, arg)
                };
                next += 1;
            }
        }
        debug_assert_eq!(next, args.len());
    }

    /// The one value a scalar local is held in.
    pub(super) fn scalar(locals: &Locals, atom: barb::Atom) -> ValueId {
        locals[atom.0.index()]
            .as_ref()
            .expect("a scalar local to carry a value")
            .one()
    }

    /// Materialize a target-independent affine summary as machine arithmetic.
    /// Earlier bindings may still have emitted their source operations; the
    fn instruction(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        operation: barb::Operation,
        args: &[ValueId],
    ) -> ValueId {
        let class = self.width(expr);
        let word = self.arithmetic();
        if matches!(operation, barb::Operation::Div | barb::Operation::Mod)
            && self.facts.divides_by_more(expr)
        {
            return if operation == barb::Operation::Mod {
                b.convert(class, args[0])
            } else if class == Class::Natural {
                b.natural(&num_bigint::BigUint::ZERO)
            } else {
                b.constant(class, 0)
            };
        }
        if operation == barb::Operation::Monus
            && self.facts.is_exact_difference(expr)
            && word.bits() >= 32
            && class.fits(Class::Word, word)
            && args.iter().all(|&value| b.class(value).fits(class, word))
        {
            b.binary_at(class, Binary::Sub, args[0], args[1])
        } else {
            self.operation(b, operation, class, args)
        }
    }

    /// machine optimizer removes those when this expression bypasses them.
    fn affine(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        affine: &barb::Affine,
        locals: &Locals,
        passed: Option<Passed<'_>>,
    ) -> ValueId {
        let class = self.width(expr);
        let mut steps = Steps::of(affine, class);
        let mut result = None;
        let scalar = |atom: barb::Atom| {
            passed
                .and_then(|passed| passed.value(atom))
                .unwrap_or_else(|| Self::scalar(locals, atom))
        };
        for terms in coefficient_runs(&affine.terms, class) {
            let term = self.affine_term(b, &scalar, terms, &mut steps);
            result = Some(result.map_or(term, |lowered| {
                let class = steps.next_of(b, barb::Operation::Add, [lowered, term]);
                self.arithmetic()
                    .lower(b, barb::Operation::Add, class, lowered, term)
            }));
        }
        if affine.constant != 0 || result.is_none() {
            let constant = b.constant(width(barb::Bounds::at(affine.constant)), affine.constant);
            result = Some(result.map_or(constant, |lowered| {
                self.arithmetic()
                    .lower(b, barb::Operation::Add, steps.next(), lowered, constant)
            }));
        }
        met(
            b,
            result.expect("an affine form has a term or constant"),
            class,
        )
    }

    fn affine_term(
        &self,
        b: &mut Builder,
        scalar: &impl Fn(barb::Atom) -> ValueId,
        terms: &[barb::AffineTerm],
        steps: &mut Steps,
    ) -> ValueId {
        let [first, rest @ ..] = terms else {
            unreachable!("an affine term group is nonempty")
        };
        let arithmetic = self.arithmetic();
        let mut value = scalar(first.atom);
        for term in rest {
            let addend = scalar(term.atom);
            let class = steps.next_of(b, barb::Operation::Add, [value, addend]);
            value = arithmetic.lower(b, barb::Operation::Add, class, value, addend);
        }
        match first.coefficient {
            1 => value,
            // Preserve the primitive operation already present in x+x.
            // Machine simplification can make fixed-width doubling a
            // shift, while runtime naturals retain their cheaper add.
            2 => {
                let class = steps.next_of(b, barb::Operation::Add, [value, value]);
                arithmetic.lower(b, barb::Operation::Add, class, value, value)
            }
            scale => {
                let coefficient = b.constant(width(barb::Bounds::at(scale)), scale);
                let class = steps.next_of(b, barb::Operation::Mul, [value, coefficient]);
                arithmetic.lower(b, barb::Operation::Mul, class, value, coefficient)
            }
        }
    }
}

/// The atoms a call passes and the values it reads them as, which may be
/// narrower than the locals they name.
#[derive(Clone, Copy)]
struct Passed<'a> {
    atoms: &'a [barb::Atom],
    values: &'a [ValueId],
}

impl Passed<'_> {
    fn value(self, atom: barb::Atom) -> Option<ValueId> {
        let at = self.atoms.iter().position(|&passed| passed == atom)?;
        Some(self.values[at])
    }
}

/// Whether a number within `bounds` takes fewer bits than a word.
fn narrower_than_word(b: &Builder, bounds: barb::Bounds) -> bool {
    bounds.width().is_some_and(|bits| bits < b.word().bits())
}

/// A natural read at the width range analysis proved it has where it is
/// read. Proved below half a word, it is a number and never an object, and
/// the conversion only says so.
fn narrowed(b: &mut Builder, value: ValueId, bound: barb::Bounds) -> ValueId {
    let class = width(bound);
    let half = crate::ir::natural::half(b.word().bits());
    if bound.high.is_some_and(|high| high < half) {
        b.fit_word(class, value)
    } else {
        b.convert(class, value)
    }
}

fn coefficient_runs(
    terms: &[barb::AffineTerm],
    class: Class,
) -> impl Iterator<Item = &[barb::AffineTerm]> {
    terms.chunk_by(move |left, right| {
        matches!(class, Class::Bounded(_))
            && class.width().is_some_and(|bits| bits <= 32)
            && left.coefficient > 1
            && left.coefficient == right.coefficient
    })
}

#[cfg(test)]
#[test]
fn equal_scales_share_a_product_only_in_bounded_arithmetic() {
    let terms = [1, 2, 2, 4, 2].map(|coefficient| barb::AffineTerm {
        atom: barb::Atom(barb::Local::at(0)),
        coefficient,
    });
    let groups = |class| {
        coefficient_runs(&terms, class)
            .map(<[_]>::len)
            .collect::<Vec<_>>()
    };
    assert_eq!(groups(Class::Bounded(barb::Bounds::at(255))), [1, 2, 1, 1]);
    assert_eq!(groups(Class::fixed(48)), [1, 1, 1, 1, 1]);
    assert_eq!(groups(Class::Natural), [1, 1, 1, 1, 1]);
}

/// The class of each operation an affine form is lowered to, in order. A
/// term or a sum short of the last is at most the whole, but may be below
/// its least: only the last operation is the whole.
struct Steps {
    left: usize,
    whole: Class,
}

impl Steps {
    fn of(affine: &barb::Affine, whole: Class) -> Self {
        let parts = affine.terms.len() + usize::from(affine.constant != 0);
        let products = coefficient_runs(&affine.terms, whole)
            .filter(|terms| terms[0].coefficient != 1)
            .count();
        Self {
            left: parts.saturating_sub(1) + products,
            whole,
        }
    }

    const fn next(&mut self) -> Class {
        self.left -= 1;
        if self.left == 0 {
            self.whole
        } else {
            self.whole.down_to_zero()
        }
    }

    /// The next class, or below it where `op` of `args` is at most `high`
    /// short of the last.
    fn next_of(&mut self, b: &Builder, op: barb::Operation, args: [ValueId; 2]) -> Class {
        let class = self.next();
        if self.left == 0 {
            return class;
        }
        let [x, y] = args.map(|value| b.class(value).facts().and_then(|facts| facts.high));
        let high = match op {
            barb::Operation::Add => x.zip(y).and_then(|(x, y)| x.checked_add(y)),
            barb::Operation::Mul => x.zip(y).and_then(|(x, y)| x.checked_mul(y)),
            _ => None,
        };
        match (class, high) {
            (Class::Bounded(bounds), Some(high)) if bounds.high.is_some_and(|most| high < most) => {
                Class::Bounded(barb::Bounds {
                    low: 0,
                    high: Some(high),
                })
            }
            _ => class,
        }
    }
}

impl Lowering<'_> {
    pub(super) fn operation(
        &self,
        b: &mut Builder,
        operation: barb::Operation,
        class: Class,
        args: &[ValueId],
    ) -> ValueId {
        match operation {
            barb::Operation::Equals { yes, no } | barb::Operation::LessThan { yes, no } => {
                if let Class::Bounded(bounds) = class
                    && bounds.high == Some(bounds.low)
                {
                    return b.constant(class, bounds.low);
                }
                let relation = if matches!(operation, barb::Operation::Equals { .. }) {
                    Relation::Equal
                } else {
                    Relation::Less
                };
                let yes = u64::from(self.barb.tag(yes));
                let no = u64::from(self.barb.tag(no));
                let yes_class = width(barb::Bounds::at(yes));
                let no_class = width(barb::Bounds::at(no));
                // Both emitted arms must fit the join, even if range analysis
                // proves only the zero tag reachable. Narrow after the join
                // in that case, rather than truncating the other arm's tag.
                let word = self.arithmetic();
                let join = word.widest(class, word.widest(yes_class, no_class));
                let test = word.compare(b, relation, args[0], args[1]);
                let result = b.if_(
                    test,
                    &[join],
                    |b| {
                        let value = b.constant(yes_class, yes);
                        let value = met(b, value, join);
                        b.yield_(&[value]);
                    },
                    |b| {
                        let value = b.constant(no_class, no);
                        let value = met(b, value, join);
                        b.yield_(&[value]);
                    },
                )[0];
                met(b, result, class)
            }
            operation => self
                .arithmetic()
                .lower(b, operation, class, args[0], args[1]),
        }
    }
}

/// A constructor is held as its place, so only a number past those named
/// is anything but what was passed.
fn converted_tag(
    word: crate::ir::WordWidth,
    b: &mut Builder,
    conversion: barb::TagConversion,
    passed: ValueId,
    class: Class,
) -> ValueId {
    let barb::TagConversion::Constructor { named, past } = conversion else {
        return met(b, passed, class);
    };
    let most = b.class(passed).facts().and_then(|facts| facts.high);
    if most.is_some_and(|most| most < u64::from(named)) {
        return met(b, passed, class);
    }
    // Both arms must fit the join, even where ranges prove only one taken.
    let last = width(barb::Bounds::at(past.into()));
    let join = word.widest(class, last);
    let limit = b.constant(width(barb::Bounds::at(named.into())), named.into());
    let is_named = word.compare(b, Relation::Less, passed, limit);
    let tag = b.if_(
        is_named,
        &[join],
        |b| {
            let tag = met(b, passed, join);
            b.yield_(&[tag]);
        },
        |b| {
            let tag = b.constant(join, past.into());
            b.yield_(&[tag]);
        },
    )[0];
    met(b, tag, class)
}

/// `args` at the class of a `format` pattern. Range analysis bounds nothing
/// in code it proves unreachable, which leaves a pattern there a natural.
fn patterns(b: &mut Builder, format: barb::float::Format, args: &[ValueId]) -> Vec<ValueId> {
    let class = Class::fixed(format.bits());
    args.iter().map(|&arg| met(b, arg, class)).collect()
}

/// The magnitude of the integer part of `pattern`, a pattern of `format`:
/// the instruction's where that is below 2^63, which leaves out every
/// infinity and NaN, and otherwise what the definition `fallback` answers.
fn truncation(
    b: &mut Builder,
    format: barb::float::Format,
    pattern: ValueId,
    fallback: FunctionId,
    class: Class,
) -> ValueId {
    let bits = Class::fixed(format.bits());
    let pattern = met(b, pattern, bits);
    let unsigned = b.constant(bits, format.sign() - 1);
    let magnitude = b.binary_at(bits, Binary::And, pattern, unsigned);
    let limit = b.constant(bits, format.power_of_two(63));
    let small = b.compare(Relation::Less, magnitude, limit);
    b.if_(
        small,
        &[class],
        |b| {
            let whole = b.truncate(format, magnitude);
            let whole = met(b, whole, class);
            b.yield_(&[whole]);
        },
        |b| {
            let required = b.parameter_classes(fallback)[0];
            let pattern = met(b, pattern, required);
            let whole = b.call(fallback, &[pattern])[0];
            let whole = met(b, whole, class);
            b.yield_(&[whole]);
        },
    )[0]
}

#[test]
fn checks_a_replacement_once_before_narrowing_the_index() {
    use crate::ir::test_support::{self, BUFFERS};
    use crate::ir::{BufferPosition, Op, validate};
    use num_bigint::BigUint;

    for index in [None, Some(0usize), Some(1), Some(64)] {
        let (mut program, main) = test_support::program("main");
        program.define(main, |b, _| {
            let shape = b.shape(&[Class::Word]);
            let [zero, one] = [0, 1].map(|n| b.constant(Class::Word, n));
            let empty = b.buffer_empty(BUFFERS, shape);
            let [buffer, start] =
                b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[zero]);
            let at = index.map_or(zero, |bits| b.natural(&(BigUint::from(1u8) << bits)));
            let written = Lowering::checked_replace(
                b,
                BufferSlice::new(buffer, start, one),
                at,
                shape,
                &[one],
            );
            let value = b.buffer_field(
                Class::Word,
                shape,
                BufferPosition::new(written[0], written[1]),
                0,
            );
            b.ret(&[value]);
        });
        validate(&program).unwrap();
        let body = program.function(main).body().unwrap();
        let tests = program.every(body).filter(|op| matches!(op, Op::If { .. }));
        assert_eq!(tests.count(), 1);
        assert_eq!(
            test_support::returned(&program, main),
            [BigUint::from(u8::from(index.is_none()))]
        );
    }
}
