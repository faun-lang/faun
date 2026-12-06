use super::{
    BTreeMap, BufferSlice, Callee, Carried, Class, Fact, Formed, Known, Locals, LoweredValue,
    Lowering, Rc, ReturnValue, Storage, ValueId, byte_shaped, counted, known_object, peeled,
    tagged, width,
};
use crate::ir::{Builder, KnownLeaf, KnownLeaves};

pub(super) struct BindingValue {
    pub(super) fact: Option<Fact>,
    pub(super) build: BuildAt,
}

pub(super) enum BuildAt {
    Binding,
    FirstRead,
}

impl Lowering<'_> {
    /// What is known of `binding` before the program runs, and whether it
    /// is built only where something first reads it: a value known outright
    /// held as more than one number is, and so is one formed of known parts,
    /// laid out whole there, what it is formed of never built.
    pub(super) fn settled(
        &self,
        b: &mut Builder,
        binding: barb::ExprId,
        statics: &[Option<Fact>],
    ) -> BindingValue {
        let formed = self.formed(b, binding, statics);
        let defer =
            self.aggregate_static(binding) || formed.is_some() && self.formed_aggregate(binding);
        let fact = self
            .propagate_static(binding, statics)
            .or_else(|| formed.map(Fact::Formed));
        let build = if defer {
            BuildAt::FirstRead
        } else {
            BuildAt::Binding
        };
        BindingValue { fact, build }
    }

    /// Whether `expr` is a value known outright held as a cell or a buffer:
    /// one worth building only where it is read. A number costs nothing to
    /// hold where it is bound.
    fn aggregate_static(&self, expr: barb::ExprId) -> bool {
        matches!(self.barb.expr(expr), barb::Expr::Static(_)) && self.aggregate(expr)
    }

    /// Whether `ty` holds bytes: a sequence, under any wrappers, held as a
    /// buffer, whose element is carried in at most eight bits. What it is
    /// called, and whether its bytes spell text, does not matter: a row
    /// stores its length apart from its bytes.
    pub(super) fn is_byte_sequence(&self, ty: barb::TypeId) -> bool {
        if self.carries[ty.index()] != Storage::Seq {
            return false;
        }
        let Some(list) = peeled(self.barb, ty) else {
            return false;
        };
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, list)
        else {
            return false;
        };
        matches!(
            self.field_carried(push, 1 - recursive),
            Some(Carried::One(byte)) if byte.width().is_some_and(|bits| (1..=8).contains(&bits))
        )
    }

    /// What a body answers, where it answers a value formed of known parts,
    /// laid out whole.
    pub(super) fn formed_tail(
        &self,
        b: &mut Builder,
        tail: barb::ExprId,
        statics: &[Option<Fact>],
    ) -> Option<LoweredValue> {
        if !self.formed_aggregate(tail) {
            return None;
        }
        let formed = self.formed(b, tail, statics)?;
        self.lower_formed_value(b, tail, &formed)
    }

    /// Whether `expr` builds a value held as a cell or a buffer, or as more
    /// than one value: one worth laying out whole where it is formed of
    /// known parts.
    fn formed_aggregate(&self, expr: barb::ExprId) -> bool {
        matches!(
            self.barb.expr(expr),
            barb::Expr::Con(..) | barb::Expr::Call(..)
        ) && self.aggregate(expr)
    }

    /// Whether `expr` is held as a cell or a buffer, or as more than one
    /// value, rather than as one number.
    pub(super) fn aggregate(&self, expr: barb::ExprId) -> bool {
        let Some(id) = self.owner(expr) else {
            return false;
        };
        self.carries[id.index()].carried()
            && !matches!(
                self.carried(id, self.facts.expression_bounds(expr)),
                Carried::One(Class::Bounded(_) | Class::Natural | Class::Word)
            )
    }

    /// The type of a value known outright, or of one a constructor or a
    /// constant's call writes.
    pub(super) fn owner(&self, expr: barb::ExprId) -> Option<barb::TypeId> {
        match self.barb.expr(expr) {
            barb::Expr::Static(value) => Some(self.barb.constant(value).owner()),
            barb::Expr::Con(ctor, _) => Some(self.barb.ctor(ctor).owner),
            barb::Expr::Call(function, _) => Some(self.barb.function(function).result),
            _ => None,
        }
    }

    /// What `expr` is formed of, where it is formed of known parts alone: a
    /// value the tier above worked out, a constant's, or a constructor of
    /// such values, wherever it is written.
    pub(super) fn formed(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        statics: &[Option<Fact>],
    ) -> Option<Rc<Formed>> {
        match self.barb.expr(expr) {
            barb::Expr::Static(value) => Some(Rc::new(Formed::Constant(value))),
            barb::Expr::Atom(atom) => Self::formed_of(atom, statics),
            barb::Expr::Call(function, args) if self.barb.atoms(args).is_empty() => {
                self.formed_call(b, function)
            }
            barb::Expr::Con(ctor, args) => {
                self.formed_con(b, expr, ctor, self.barb.atoms(args), statics)
            }
            _ => None,
        }
    }

    /// What a constant answers, where it answers a value formed of known
    /// parts: worked out once for each, however many call it.
    fn formed_call(&self, b: &mut Builder, function: barb::FnId) -> Option<Rc<Formed>> {
        if let Some(formed) = self.formed_calls.borrow().get(&function) {
            return formed.clone();
        }
        let body = self
            .barb
            .function(function)
            .body()
            .filter(|_| self.barb.params(function).is_empty());
        let formed = body.and_then(|body| {
            let mut statics: Vec<Option<Fact>> = Vec::new();
            for &binding in self.barb.bindings(body.bindings) {
                let formed = self.formed(b, binding, &statics);
                statics.push(formed.map(Fact::Formed));
            }
            self.formed(b, body.tail, &statics)
        });
        self.formed_calls
            .borrow_mut()
            .insert(function, formed.clone());
        formed
    }

    /// What the function `id`'s `body` answers, handed `params`. A
    /// constant formed of known parts answers it laid out, as what calls it
    /// would read it.
    pub(super) fn lower_function_result(
        &self,
        b: &mut Builder,
        id: barb::FnId,
        body: barb::Body,
        params: &[ValueId],
    ) -> ReturnValue<LoweredValue> {
        if let Some(lowered) = self.formed_constant(b, id, body) {
            return ReturnValue::Value(lowered);
        }
        let mut locals = self.parameters(b, id, params);
        let mut statics = vec![None; locals.len()];
        self.body(b, body, &mut locals, &mut statics)
    }

    /// What the constant `id` answers held as its type is, where it is
    /// formed of known parts and held as more than one number.
    fn formed_constant(
        &self,
        b: &mut Builder,
        id: barb::FnId,
        body: barb::Body,
    ) -> Option<LoweredValue> {
        let constant = id != self.barb.entry() && self.barb.params(id).is_empty();
        if !constant || !self.formed_aggregate(body.tail) {
            return None;
        }
        let formed = self.formed_call(b, id)?;
        self.lower_formed_value(b, body.tail, &formed)
    }

    fn formed_of(atom: barb::Atom, statics: &[Option<Fact>]) -> Option<Rc<Formed>> {
        match statics[atom.0.index()].as_ref()? {
            Fact::Formed(formed) => Some(formed.clone()),
            Fact::Bytes(Known { value, skip: None }) => Some(Rc::new(Formed::Constant(*value))),
            Fact::Bytes(_) => None,
        }
    }

    /// A constructor of values formed of known parts, as such a value.
    fn formed_con(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        ctor: barb::CtorId,
        atoms: &[barb::Atom],
        statics: &[Option<Fact>],
    ) -> Option<Rc<Formed>> {
        let owner = self.barb.ctor(ctor).owner;
        if !self.carries[owner.index()].carried() {
            return None;
        }
        if barb::single_field(self.barb, owner).is_some() {
            return Self::formed_of(atoms[0], statics);
        }
        let leaves = |leaves: Vec<KnownLeaf>| Some(Rc::new(Formed::Leaves(leaves.into())));
        if self.carries[owner.index()] == Storage::Seq {
            return self.formed_sequence(b, ctor, atoms, statics);
        }
        let mut fields = Vec::new();
        for (&atom, carried) in atoms.iter().zip(self.fields_carried(ctor)) {
            if let Some(carried) = carried {
                let formed = Self::formed_of(atom, statics)?;
                fields.extend(self.formed_leaves(b, &formed, carried)?);
            }
        }
        if let Storage::Tagged(run) = self.carries[owner.index()] {
            return leaves(self.known_tagged(b, ctor, run, fields));
        }
        match self.carried(owner, self.facts.expression_bounds(expr)) {
            Carried::Flat(_) => leaves(fields),
            Carried::One(Class::Cell) => {
                let shape = self.cell_shape(b, ctor);
                let id = b.known_object(crate::ir::Known {
                    tag: Some(self.barb.tag(ctor)),
                    shape,
                    count: 1,
                    leaves: KnownLeaves::new(fields),
                });
                leaves(vec![KnownLeaf::Object(id)])
            }
            Carried::One(_) if tagged(self.barb, owner) => {
                leaves(vec![KnownLeaf::Number(u64::from(self.barb.tag(ctor)))])
            }
            Carried::One(_) => None,
        }
    }

    /// A sequence's constructor of values formed of known parts: an empty
    /// one laid out, or one element before a formed rest.
    fn formed_sequence(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        atoms: &[barb::Atom],
        statics: &[Option<Fact>],
    ) -> Option<Rc<Formed>> {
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
        let element = usize::from(recursive == 0);
        if ctor == empty {
            let shape = self.element_shape(b, push, element);
            let none = b.known_object(crate::ir::Known {
                tag: None,
                shape,
                count: 0,
                leaves: KnownLeaves::new(Vec::new()),
            });
            return Some(Rc::new(Formed::Leaves(Rc::from(vec![
                KnownLeaf::Object(none),
                KnownLeaf::Number(0),
                KnownLeaf::Number(0),
            ]))));
        }
        let rest = Self::formed_of(atoms[recursive], statics)?;
        let len = self.formed_len(&rest)? + 1;
        let element = match self.field_carried(ctor, element) {
            Some(carried) => {
                let formed = Self::formed_of(atoms[element], statics)?;
                self.formed_leaves(b, &formed, carried)?
            }
            None => Vec::new(),
        };
        Some(Rc::new(Formed::Pushed { element, rest, len }))
    }

    /// How long a formed sequence is.
    fn formed_len(&self, formed: &Formed) -> Option<u64> {
        match formed {
            Formed::Constant(value) => {
                let value = barb::single_field_constant(self.barb, self.barb.constant(*value));
                let barb::ConstantView::Spine(spine) = value.view() else {
                    return None;
                };
                u64::try_from(spine.elements().len()).ok()
            }
            Formed::Leaves(leaves) => match leaves.get(2) {
                Some(KnownLeaf::Number(len)) => Some(*len),
                _ => None,
            },
            Formed::Pushed { len, .. } => Some(*len),
        }
    }

    /// The leaves a formed value is carried in, as `carried` says, each
    /// object it holds laid out.
    fn formed_leaves(
        &self,
        b: &mut Builder,
        formed: &Formed,
        carried: Carried,
    ) -> Option<Vec<KnownLeaf>> {
        match formed {
            Formed::Constant(value) => {
                let value = self.barb.constant(*value);
                match carried {
                    Carried::One(class) => Some(vec![self.known_value(b, class, value)?]),
                    Carried::Flat(_) => {
                        let mut out = Vec::new();
                        self.known_leaves(b, value, &mut out)?;
                        Some(out)
                    }
                }
            }
            Formed::Leaves(leaves) => Some(leaves.to_vec()),
            Formed::Pushed { .. } => self.formed_pushed(b, formed, carried),
        }
    }

    /// A formed sequence of elements pushed onto a known rest, laid out as
    /// one buffer: the elements, then the rest's.
    fn formed_pushed(
        &self,
        b: &mut Builder,
        formed: &Formed,
        carried: Carried,
    ) -> Option<Vec<KnownLeaf>> {
        let mut elements: Vec<&[KnownLeaf]> = Vec::new();
        let mut at = formed;
        while let Formed::Pushed { element, rest, .. } = at {
            elements.push(element);
            at = rest;
        }
        let base = self.formed_leaves(b, at, carried)?;
        let Some(&KnownLeaf::Object(base)) = base.first() else {
            return None;
        };
        let base = b.known_of(base).clone();
        let mut leaves: Vec<KnownLeaf> = elements.concat();
        leaves.extend(base.leaves.iter());
        let count = u32::try_from(elements.len()).ok()? + base.count;
        let id = b.known_object(crate::ir::Known {
            tag: None,
            shape: base.shape,
            count,
            leaves: KnownLeaves::new(leaves),
        });
        Some(vec![
            KnownLeaf::Object(id),
            KnownLeaf::Number(0),
            KnownLeaf::Number(u64::from(count)),
        ])
    }

    /// A formed value, held as its type is: each object it holds laid out
    /// in the image, and each number written as it is.
    fn lower_formed_value(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        formed: &Formed,
    ) -> Option<LoweredValue> {
        let owner = self.owner(expr).expect("a formed value has a type");
        let carried = self.carried(owner, self.facts.expression_bounds(expr));
        let leaves = self.formed_leaves(b, formed, carried)?;
        let classes = self.classes(&carried).to_vec();
        let values: Vec<ValueId> = leaves
            .iter()
            .zip(&classes)
            .map(|(leaf, &class)| match leaf {
                KnownLeaf::Number(n) => b.constant(class, *n),
                KnownLeaf::Natural(magnitude) => {
                    b.natural(&num_bigint::BigUint::from_bytes_le(magnitude))
                }
                KnownLeaf::Object(id) => known_object(b, *id, class),
            })
            .collect();
        Some(match carried {
            Carried::One(_) => LoweredValue::One(values[0]),
            Carried::Flat(leaves) => LoweredValue::Flat {
                leaves,
                values: values.into(),
            },
        })
    }

    /// Build each value known outright, of those `deferred`, that `expr`
    /// reads, inside the arms of a match too, or that `inputs` name, where
    /// it is bound, and no longer defer it.
    pub(super) fn build_read(
        &self,
        b: &mut Builder,
        (expr, inputs): (barb::ExprId, &[barb::Atom]),
        deferred: &mut BTreeMap<usize, barb::ExprId>,
        locals: &mut [Option<LoweredValue>],
        statics: &[Option<Fact>],
    ) {
        let mut read: Vec<usize> = inputs.iter().map(|atom| atom.0.index()).collect();
        self.reads(expr, &mut read);
        read.sort_unstable();
        for local in read {
            let Some(binding) = deferred.remove(&local) else {
                continue;
            };
            let formed = match (&statics[local], self.barb.expr(binding)) {
                (Some(Fact::Formed(formed)), barb::Expr::Con(..) | barb::Expr::Call(..)) => {
                    Some(formed.clone())
                }
                _ => None,
            };
            let value = match formed {
                Some(formed) => self
                    .lower_formed_value(b, binding, &formed)
                    .map_or(ReturnValue::Nothing, ReturnValue::Value),
                None => self.expr(b, binding, locals, statics),
            };
            if let ReturnValue::Value(value) = value {
                locals[local] = Some(counted(b, value, self.facts.expression_bounds(binding)));
            }
        }
    }

    /// Add to `out` each local `expr` reads, inside the arms of a match too.
    pub(super) fn reads(&self, expr: barb::ExprId, out: &mut Vec<usize>) {
        let mut read = |barb::Atom(local): barb::Atom| {
            if !out.contains(&local.index()) {
                out.push(local.index());
            }
        };
        match self.barb.expr(expr) {
            barb::Expr::Atom(atom) => read(atom),
            barb::Expr::Static(_) => {}
            barb::Expr::Con(_, args) | barb::Expr::Call(_, args) => {
                self.barb.atoms(args).iter().for_each(|&atom| read(atom));
            }
            barb::Expr::Match(value, arms) => {
                read(value);
                for arm in self.barb.arms(arms) {
                    let body = arm.body;
                    for &inner in self.barb.bindings(body.bindings).iter().chain([&body.tail]) {
                        self.reads(inner, out);
                    }
                }
            }
        }
    }

    pub(super) fn body_expr(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        modular: Option<[barb::Atom; 3]>,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        if let Some(inputs) = modular {
            let [base, exp, modulus] = inputs.map(|atom| Self::scalar(locals, atom));
            return ReturnValue::Value(LoweredValue::One(crate::ir::arithmetic::power_mod(
                b,
                self.width(expr),
                base,
                exp,
                modulus,
            )));
        }
        self.expr(b, expr, locals, statics)
    }

    fn propagate_static(&self, expr: barb::ExprId, statics: &[Option<Fact>]) -> Option<Fact> {
        match self.barb.expr(expr) {
            // Only a run of bytes is worth following: it is the one thing
            // something outside reads where it lies rather than as a value.
            barb::Expr::Static(value)
                if byte_shaped(self.barb, self.barb.constant(value).owner()) =>
            {
                Some(Fact::Bytes(Known { value, skip: None }))
            }
            barb::Expr::Atom(atom) => statics[atom.0.index()].clone(),
            // Known bytes less some of their first are still where they lie,
            // that much further on.
            barb::Expr::Call(function, args)
                if matches!(
                    self.callees[function.index()],
                    Callee::Sequence(barb::SequenceOperation::Drop)
                ) =>
            {
                let &[bytes, count] = self.barb.atoms(args) else {
                    unreachable!("a drop is of a sequence and a count");
                };
                match statics[bytes.0.index()].as_ref().and_then(Fact::bytes) {
                    Some(Known { value, skip: None }) => Some(Fact::Bytes(Known {
                        value,
                        skip: Some(count),
                    })),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn float_comparison(
        &self,
        b: &mut Builder,
        comparison: barb::FloatComparison,
        locals: &Locals,
    ) -> ValueId {
        let left = Self::scalar(locals, comparison.left);
        let right = Self::scalar(locals, comparison.right);
        let condition = if self.floats {
            b.float_not_above(comparison.format, right, left)
        } else {
            b.float_not_above_in_bits(comparison.format, right, left)
        };
        let yes = u64::from(self.barb.tag(comparison.yes));
        let no = u64::from(self.barb.tag(comparison.no));
        let class = width(barb::Bounds::at(yes).or(barb::Bounds::at(no)));
        b.if_(
            condition,
            &[class],
            |b| {
                let value = b.constant(class, yes);
                b.yield_(&[value]);
            },
            |b| {
                let value = b.constant(class, no);
                b.yield_(&[value]);
            },
        )[0]
    }

    pub(super) fn expr(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        if let Some(comparison) = self.facts.float_comparison(expr) {
            let result = self.float_comparison(b, comparison, locals);
            return ReturnValue::Value(LoweredValue::One(b.convert(self.width(expr), result)));
        }
        match self.barb.expr(expr) {
            barb::Expr::Atom(atom) => {
                let lowered = locals[atom.0.index()].clone();
                // A natural held where its type's values are, a field of
                // one built anywhere, read where it is known to be less:
                // read as what it is known to be.
                if let Some(LoweredValue::One(value)) = &lowered
                    && b.class(*value) == Class::Natural
                {
                    let class = self.width(expr);
                    if class != Class::Natural {
                        return ReturnValue::Value(LoweredValue::One(b.convert(class, *value)));
                    }
                }
                lowered.into()
            }
            // A value the tier above worked out, as the word it lowers to:
            // which constructor for a tag, and what it counts to for a
            // number. One that carries nothing is nothing to carry.
            barb::Expr::Static(value) => {
                let value = self.barb.constant(value);
                let id = value.owner();
                if !self.carries[id.index()].carried() {
                    return ReturnValue::Nothing;
                }
                let carried = self.carried(id, self.facts.expression_bounds(expr));
                ReturnValue::Value(self.lower_static_value(b, carried, value))
            }
            barb::Expr::Con(ctor, args) => self.construct(b, expr, ctor, args, locals).into(),
            barb::Expr::Call(function, args) => self.call(b, expr, function, args, locals, statics),
            // A value of a type with one inhabitant says nothing by being
            // itself, so it is not held and there is nothing to test: the
            // one arm runs. Asking for a value here would refuse a match
            // that is already decided.
            barb::Expr::Match(scrutinee, arms) => self.branch(
                b,
                locals[scrutinee.0.index()].as_ref(),
                arms,
                locals,
                statics,
                self.facts.scrutinee_bounds(expr),
            ),
        }
    }

    /// A known value, held as its type is.
    pub(super) fn lower_static_value(
        &self,
        b: &mut Builder,
        carried: Carried,
        value: barb::Constant<'_>,
    ) -> LoweredValue {
        match carried {
            Carried::One(class) => LoweredValue::One(self.static_value(b, class, value)),
            Carried::Flat(leaves) => {
                let mut values = Vec::new();
                self.static_leaves(b, value, &mut values);
                LoweredValue::Flat {
                    leaves,
                    values: values.into(),
                }
            }
        }
    }

    pub(super) fn static_value(
        &self,
        b: &mut Builder,
        class: Class,
        value: barb::Constant<'_>,
    ) -> ValueId {
        let value = barb::single_field_constant(self.barb, value);
        match value.view() {
            barb::ConstantView::Constructor(ctor) if class == Class::Cell => {
                self.static_cell(b, ctor)
            }
            barb::ConstantView::Constructor(ctor) => {
                b.constant(class, u64::from(self.barb.tag(ctor.constructor())))
            }
            barb::ConstantView::Natural(number) => match number.try_u64() {
                Ok(lowered) => b.constant(class, lowered),
                Err(barb::TooWide) => b.natural(&number.to_biguint()),
            },
            // A sequence is held as two values and never reaches here; a
            // spine with wider steps is a cell nothing builds from bytes.
            barb::ConstantView::Spine(_) => {
                self.record_error(format!(
                    "`{}` is a known spine of wide steps, which this tier cannot lay out yet",
                    self.barb.name(self.barb.type_(value.owner()).name)
                ));
                b.constant(Class::Word, 0)
            }
        }
    }

    /// The fields of one known constructor, each as the values it is held
    /// in, end to end.
    fn static_fields(
        &self,
        b: &mut Builder,
        ctor: barb::ConstructorView<'_>,
        out: &mut Vec<ValueId>,
    ) {
        let values = ctor.fields();
        for (carried, value) in self.fields_carried(ctor.constructor()).zip(values) {
            match carried {
                Some(Carried::One(class)) => out.push(self.static_value(b, class, value)),
                Some(Carried::Flat(_)) => self.static_leaves(b, value, out),
                None => {}
            }
        }
    }

    /// A known product's leaves, or a known sequence's buffer and length.
    fn static_leaves(&self, b: &mut Builder, value: barb::Constant<'_>, out: &mut Vec<ValueId>) {
        if self.carries[value.owner().index()] == Storage::Seq {
            out.extend(self.static_sequence(b, value));
            return;
        }
        let storage = self.carries[value.owner().index()];
        let value = barb::single_field_constant(self.barb, value);
        let barb::ConstantView::Constructor(ctor) = value.view() else {
            unreachable!("a product constant is a constructor");
        };
        if let Storage::Tagged(run) = storage {
            let mut fields = Vec::new();
            self.static_fields(b, ctor, &mut fields);
            let lowered = self.tagged(b, ctor.constructor(), run, &fields);
            out.extend_from_slice(lowered.values());
            return;
        }
        self.static_fields(b, ctor, out);
    }

    /// Build one known object, its fields at the classes the cell says:
    /// laid out in the image where every part of it can be, and otherwise
    /// built as the program runs.
    fn static_cell(&self, b: &mut Builder, ctor: barb::ConstructorView<'_>) -> ValueId {
        if let Some(id) = self.known_cell(b, ctor) {
            return known_object(b, id, Class::Cell);
        }
        let mut fields = Vec::new();
        self.static_fields(b, ctor, &mut fields);
        let shape = self.cell_shape(b, ctor.constructor());
        b.cell(self.barb.tag(ctor.constructor()), shape, &fields)
    }

    /// A known object of `ctor`, every field laid out in the image, where
    /// every part of it can be.
    fn known_cell(
        &self,
        b: &mut Builder,
        ctor: barb::ConstructorView<'_>,
    ) -> Option<crate::ir::KnownId> {
        let mut leaves = Vec::new();
        self.known_fields(b, ctor, &mut leaves)?;
        let shape = self.cell_shape(b, ctor.constructor());
        Some(b.known_object(crate::ir::Known {
            tag: Some(self.barb.tag(ctor.constructor())),
            shape,
            count: 1,
            leaves: KnownLeaves::new(leaves),
        }))
    }

    /// A known value as a leaf of a known object of `class` holds it.
    fn known_value(
        &self,
        b: &mut Builder,
        class: Class,
        value: barb::Constant<'_>,
    ) -> Option<KnownLeaf> {
        let value = barb::single_field_constant(self.barb, value);
        Some(match value.view() {
            barb::ConstantView::Constructor(ctor) if class == Class::Cell => {
                KnownLeaf::Object(self.known_cell(b, ctor)?)
            }
            barb::ConstantView::Constructor(ctor) => {
                KnownLeaf::Number(u64::from(self.barb.tag(ctor.constructor())))
            }
            barb::ConstantView::Natural(number) => match number.try_u64() {
                Ok(lowered) => KnownLeaf::Number(lowered),
                Err(barb::TooWide) => KnownLeaf::Natural(number.to_biguint().to_bytes_le().into()),
            },
            barb::ConstantView::Spine(_) => return None,
        })
    }

    /// The leaves of one known constructor's fields, end to end.
    fn known_fields(
        &self,
        b: &mut Builder,
        ctor: barb::ConstructorView<'_>,
        out: &mut Vec<KnownLeaf>,
    ) -> Option<()> {
        let values = ctor.fields();
        for (carried, value) in self.fields_carried(ctor.constructor()).zip(values) {
            match carried {
                Some(Carried::One(class)) => out.push(self.known_value(b, class, value)?),
                Some(Carried::Flat(_)) => self.known_leaves(b, value, out)?,
                None => {}
            }
        }
        Some(())
    }

    /// A known product's leaves, or a known sequence's buffer, start and
    /// length, as a known object holds them.
    fn known_leaves(
        &self,
        b: &mut Builder,
        value: barb::Constant<'_>,
        out: &mut Vec<KnownLeaf>,
    ) -> Option<()> {
        let storage = self.carries[value.owner().index()];
        if storage == Storage::Seq {
            out.extend(self.known_sequence(b, value)?);
            return Some(());
        }
        let value = barb::single_field_constant(self.barb, value);
        let barb::ConstantView::Constructor(ctor) = value.view() else {
            unreachable!("a product constant is a constructor");
        };
        if let Storage::Tagged(run) = storage {
            let mut fields = Vec::new();
            self.known_fields(b, ctor, &mut fields)?;
            out.extend(self.known_tagged(b, ctor.constructor(), run, fields));
            return Some(());
        }
        self.known_fields(b, ctor, out)
    }

    /// A tagged union's leaves, as a known object holds them: its tag, each
    /// of `fields` in its slot, and nought or an empty buffer in the rest.
    fn known_tagged(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        run: barb::Range,
        fields: Vec<KnownLeaf>,
    ) -> Vec<KnownLeaf> {
        let mut out = Vec::new();
        {
            let classes = &self.leaves[run.range()];
            let mut leaves: Vec<Option<KnownLeaf>> = vec![None; classes.len()];
            leaves[0] = Some(KnownLeaf::Number(u64::from(self.barb.tag(ctor))));
            for (&slot, field) in self.slots(ctor, run).iter().zip(fields) {
                leaves[slot] = Some(field);
            }
            for (leaf, &class) in leaves.into_iter().zip(classes) {
                out.push(match leaf {
                    Some(leaf) => leaf,
                    None if class == Class::Buffer => {
                        let empty = b.shape(&[]);
                        KnownLeaf::Object(b.known_object(crate::ir::Known {
                            tag: None,
                            shape: empty,
                            count: 0,
                            leaves: KnownLeaves::new(Vec::new()),
                        }))
                    }
                    None => KnownLeaf::Number(0),
                });
            }
        }
        out
    }

    /// A known sequence as a known buffer, from its first element, and its
    /// length.
    fn known_sequence(&self, b: &mut Builder, value: barb::Constant<'_>) -> Option<[KnownLeaf; 3]> {
        let owner = peeled(self.barb, value.owner()).expect("a sequence is not cyclic");
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence constant has a sequence type");
        };
        let value = barb::single_field_constant(self.barb, value);
        let barb::ConstantView::Spine(spine) = value.view() else {
            unreachable!("a sequence constant is a spine");
        };
        let element = usize::from(recursive == 0);
        let shape = self.element_shape(b, push, element);
        let (leaves, count) = self.known_elements(b, spine, (push, recursive))?;
        let count = u32::try_from(count).ok()?;
        let buffer = b.known_object(crate::ir::Known {
            tag: None,
            shape,
            count,
            leaves: KnownLeaves::new(leaves),
        });
        Some([
            KnownLeaf::Object(buffer),
            KnownLeaf::Number(0),
            KnownLeaf::Number(u64::from(count)),
        ])
    }

    /// Every leaf of every element of a known sequence pushed by `push`,
    /// its rest field `recursive`, element after element, and how many
    /// elements there are.
    fn known_elements(
        &self,
        b: &mut Builder,
        spine: barb::SpineView<'_>,
        (push, recursive): (barb::CtorId, usize),
    ) -> Option<(Vec<KnownLeaf>, usize)> {
        let element = usize::from(recursive == 0);
        let mut leaves = Vec::new();
        let count = if let Some(bytes) = spine.to_bytes() {
            if let Some(carried) = self.field_carried(push, element) {
                let Carried::One(class) = carried else {
                    unreachable!("a byte is not a product");
                };
                if matches!(class, Class::Cell | Class::Buffer) {
                    return None;
                }
                leaves.extend(bytes.iter().map(|&byte| KnownLeaf::Number(u64::from(byte))));
            }
            bytes.len()
        } else {
            let elements = spine.elements();
            for fields in &elements {
                for (at, &field) in fields.iter().enumerate() {
                    let at = if at >= recursive { at + 1 } else { at };
                    match self.field_carried(push, at) {
                        Some(Carried::One(class)) => {
                            leaves.push(self.known_value(b, class, field)?);
                        }
                        Some(Carried::Flat(_)) => self.known_leaves(b, field, &mut leaves)?,
                        None => {}
                    }
                }
            }
            elements.len()
        };
        Some((leaves, count))
    }

    /// Build a known sequence by pushing its elements, from its end back:
    /// the buffer is nothing else's, so each push writes in place.
    fn static_sequence(&self, b: &mut Builder, value: barb::Constant<'_>) -> [ValueId; 3] {
        let owner = peeled(self.barb, value.owner()).expect("a sequence is not cyclic");
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence constant has a sequence type");
        };
        let value = barb::single_field_constant(self.barb, value);
        // An empty sequence lays nothing out, whatever it would hold.
        let bytes = match value.view() {
            barb::ConstantView::Spine(spine) if spine.length() == 0u8.into() => Some(Vec::new()),
            barb::ConstantView::Spine(spine) => spine.to_bytes(),
            _ => None,
        };
        let Some(bytes) = bytes else {
            let barb::ConstantView::Spine(spine) = value.view() else {
                unreachable!("a sequence constant is a spine");
            };
            return self.static_elements(b, (value, spine), push, recursive);
        };
        if bytes.is_empty() {
            let shape = self.element_shape(b, push, usize::from(recursive == 0));
            let none = b.constant(Class::Word, 0);
            return [b.buffer_empty(shape), none, none];
        }
        // Laid out before the program runs, however long: nothing is built,
        // and its size is its bytes.
        let known = self.lower_known_sequence(b, value);
        known.expect("a nonempty constant byte sequence must have a static layout")
    }

    /// A known sequence laid out in the image whole, where every part of it
    /// can be: its buffer, from its first element, and its length.
    fn lower_known_sequence(
        &self,
        b: &mut Builder,
        value: barb::Constant<'_>,
    ) -> Option<[ValueId; 3]> {
        let [KnownLeaf::Object(buffer), _, KnownLeaf::Number(len)] =
            self.known_sequence(b, value)?
        else {
            unreachable!("a known sequence is a buffer, a start and a length");
        };
        let buffer = b.push_known(buffer, Class::Buffer);
        let start = b.constant(Class::Word, 0);
        Some([buffer, start, b.constant(Class::Word, len)])
    }

    /// Known elements of any kind pushed one at a time, from the last, each
    /// as the values its fields are held in.
    fn static_elements(
        &self,
        b: &mut Builder,
        (value, spine): (barb::Constant<'_>, barb::SpineView<'_>),
        push: barb::CtorId,
        recursive: usize,
    ) -> [ValueId; 3] {
        let elements = spine.elements();
        let shape = self.element_shape(b, push, usize::from(recursive == 0));
        let len = u64::try_from(elements.len()).expect("a length fits 64 bits");
        if let Some(sequence) = self.lower_known_sequence(b, value) {
            return sequence;
        }
        // Each element built just before it is pushed, from the last, so
        // what it is built from is held no longer than its push: built all
        // first, a list of six hundred records held seven thousand values
        // across every push.
        let mut buffer = b.buffer_empty(shape);
        let mut first = b.constant(Class::Word, 0);
        for (len, fields) in elements.iter().rev().enumerate() {
            let values = self.static_element(b, fields, (push, recursive));
            let len = b.constant(
                Class::Word,
                u64::try_from(len).expect("a length fits 64 bits"),
            );
            [buffer, first] = b.buffer_push(BufferSlice::new(buffer, first, len), shape, &values);
        }
        [buffer, first, b.constant(Class::Word, len)]
    }

    /// One known element's fields, each as the values it is held in.
    fn static_element(
        &self,
        b: &mut Builder,
        fields: &[barb::Constant<'_>],
        (push, recursive): (barb::CtorId, usize),
    ) -> Vec<ValueId> {
        let mut values = Vec::new();
        for (at, &field) in fields.iter().enumerate() {
            let at = if at >= recursive { at + 1 } else { at };
            match self.field_carried(push, at) {
                Some(Carried::One(class)) => values.push(self.static_value(b, class, field)),
                Some(Carried::Flat(_)) => self.static_leaves(b, field, &mut values),
                None => {}
            }
        }
        values
    }
}
