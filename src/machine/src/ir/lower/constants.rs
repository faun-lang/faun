use super::{
    BTreeMap, BufferSlice, Callee, Carried, Class, Fact, Formed, Known, Locals, LoweredValue,
    Lowering, Rc, ReturnValue, Storage, ValueId, byte_shaped, known_object, peeled, tagged, width,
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

#[derive(Clone, Copy)]
struct SequenceShape {
    push: barb::CtorId,
    recursive: usize,
}

struct KnownElements {
    leaves: Vec<KnownLeaf>,
    count: usize,
}

impl Lowering<'_> {
    /// Keep enough information to defer constructing known values until use.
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
            .or_else(|| formed.map(Fact::Formed))
            .or_else(|| self.ascii_built(binding, statics).then_some(Fact::Ascii));
        let build = if defer {
            BuildAt::FirstRead
        } else {
            BuildAt::Binding
        };
        BindingValue { fact, build }
    }

    fn aggregate_static(&self, expr: barb::ExprId) -> bool {
        matches!(self.barb.expr(expr), barb::Expr::Static(_)) && self.aggregate(expr)
    }

    pub(super) fn is_byte_sequence(&self, ty: barb::TypeId) -> bool {
        self.is_sequence(ty) && super::byte_stored(self.barb, self.facts, &self.carries, ty)
    }

    /// A body is known only when every required value is known.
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

    /// Cells, buffers, and multiple leaves are worth deferring.
    fn formed_aggregate(&self, expr: barb::ExprId) -> bool {
        matches!(
            self.barb.expr(expr),
            barb::Expr::Con(..) | barb::Expr::Call(..)
        ) && self.aggregate(expr)
    }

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

    pub(super) fn owner(&self, expr: barb::ExprId) -> Option<barb::TypeId> {
        match self.barb.expr(expr) {
            barb::Expr::Static(value) => Some(self.barb.constant(value).owner()),
            barb::Expr::Con(ctor, _) => Some(self.barb.ctor(ctor).owner),
            barb::Expr::Call(function, _) => Some(self.barb.function(function).result),
            _ => None,
        }
    }

    /// Every operand must be known to form a value.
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

    fn formed_call(&self, b: &mut Builder, function: barb::FnId) -> Option<Rc<Formed>> {
        if let Some(formed) = self.formed_calls.borrow().get(&function) {
            return formed.clone();
        }
        // A value that needs itself is not formed in advance.
        self.formed_calls.borrow_mut().insert(function, None);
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

    /// The parameters must already be available as known values.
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
            Fact::Bytes(_) | Fact::Ascii => None,
        }
    }

    fn formed_con(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        ctor: barb::CtorId,
        atoms: &[barb::Atom],
        statics: &[Option<Fact>],
    ) -> Option<Rc<Formed>> {
        let owner = self.barb.ctor(ctor).owner;
        if self.stores_text(ctor) || !self.carries[owner.index()].carried() {
            return None;
        }
        if barb::single_field(self.barb, owner).is_some() {
            return Self::formed_of(atoms[0], statics);
        }
        let leaves = |leaves: Vec<KnownLeaf>| Some(Rc::new(Formed::Leaves(leaves.into())));
        if self.is_sequence(owner) {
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
            Carried::One(Class::Cell(_)) => {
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

    /// A known sequence can be empty or extend an already known tail.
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
            let form = b.buffer_form(self.buffer(owner));
            let empty = form.pack(
                KnownLeaf::Object(none),
                KnownLeaf::Number(0),
                KnownLeaf::Number(0),
            );
            return Some(Rc::new(Formed::Leaves(empty)));
        }
        let rest = Self::formed_of(atoms[recursive], statics)?;
        let len = self.formed_len(&rest, b.buffer_form(self.buffer(owner)))? + 1;
        let element = match self.field_carried(ctor, element) {
            Some(carried) => {
                let formed = Self::formed_of(atoms[element], statics)?;
                self.formed_leaves(b, &formed, carried)?
            }
            None => Vec::new(),
        };
        Some(Rc::new(Formed::Pushed { element, rest, len }))
    }

    fn formed_len(&self, formed: &Formed, form: crate::ir::ListForm) -> Option<u64> {
        match formed {
            Formed::Constant(value) => {
                let value = barb::single_field_constant(self.barb, self.barb.constant(*value));
                let barb::ConstantView::Spine(spine) = value.view() else {
                    return None;
                };
                u64::try_from(spine.elements().len()).ok()
            }
            Formed::Leaves(leaves)
                if leaves.len()
                    == usize::try_from(form.words()).expect("a list has a few leaves") =>
            {
                match form.length(leaves) {
                    KnownLeaf::Number(len) => Some(*len),
                    _ => None,
                }
            }
            Formed::Pushed { len, .. } => Some(*len),
            Formed::Leaves(_) => None,
        }
    }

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

    /// A known sequence can be laid out without runtime construction.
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
        let Class::Buffer(buffer_type) = self.classes(&carried)[0] else {
            return None;
        };
        let form = b.buffer_form(buffer_type);
        let &KnownLeaf::Object(base) = form.buffer(&base) else {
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
        Some(
            form.pack(
                KnownLeaf::Object(id),
                KnownLeaf::Number(0),
                KnownLeaf::Number(u64::from(count)),
            )
            .to_vec(),
        )
    }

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

    /// Build only the deferred locals that the expression uses.
    pub(super) fn build_read(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        inputs: &[barb::Atom],
        deferred: &mut BTreeMap<usize, barb::ExprId>,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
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
                locals[local] = Some(self.binding_length(b, binding, value));
            }
        }
    }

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
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        if let Some(inputs) = modular {
            let [base, exp, modulus] = inputs.map(|atom| Self::scalar(locals, atom));
            return ReturnValue::Value(LoweredValue::One(self.arithmetic().power_mod(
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
            // Only byte sequences benefit from following the static suffix.
            barb::Expr::Static(value)
                if byte_shaped(self.barb, self.barb.constant(value).owner()) =>
            {
                Some(Fact::Bytes(Known { value, skip: None }))
            }
            barb::Expr::Atom(atom) => statics[atom.0.index()].clone(),
            // A suffix of static bytes remains within the original allocation.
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
        let wide = u64::from(comparison.format.bits()) > self.word_bytes * 8;
        let condition = match self.wide_not_above {
            Some(routine) if wide => {
                let pattern = Class::fixed(comparison.format.bits());
                let patterns = [b.convert(pattern, right), b.convert(pattern, left)];
                b.call(routine, &patterns)[0]
            }
            _ if self.floats && !wide => b.float_not_above(comparison.format, right, left),
            _ => b.float_not_above_in_bits(comparison.format, right, left),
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
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        let line = self.barb.expression_path(expr).map(|(file, line)| {
            b.site(file, u32::try_from(line).expect("a line number in 32 bits"))
        });
        let outer = b.write_at(line);
        let lowered = self.lowered(b, expr, locals, statics);
        b.resume(outer);
        lowered
    }

    fn lowered(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        if let Some(comparison) = self.facts.float_comparison(expr) {
            let result = self.float_comparison(b, comparison, locals);
            return ReturnValue::Value(LoweredValue::One(b.convert(self.width(expr), result)));
        }
        if let Some(sum) = self.signed_sum(b, expr, locals) {
            return ReturnValue::Value(sum);
        }
        match self.barb.expr(expr) {
            barb::Expr::Atom(atom) => {
                let lowered = locals[atom.0.index()].clone();
                // A natural field can occupy a machine word when the value
                // fits.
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
            // Use the same word value as ordinary lowering.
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
            barb::Expr::Match(scrutinee, arms) => {
                self.lower_match(b, expr, (scrutinee, arms), locals, statics)
            }
        }
    }

    fn lower_match(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        (scrutinee, arms): (barb::Atom, barb::Range),
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        // The single inhabitant needs no machine value.
        let on = locals[scrutinee.0.index()].clone();
        let bounds = self.facts.scrutinee_bounds(expr);
        if self.facts.signed_sum(expr).is_some() {
            let (mut inner, mut inner_statics) = (locals.clone(), statics.clone());
            let sum = self.small_signed_sum(b, expr, locals, |b| {
                let (locals, statics) = (&mut inner, &mut inner_statics);
                self.branch(b, on.as_ref(), arms, locals, statics, bounds)
            });
            if let Some(sum) = sum {
                return ReturnValue::Value(sum);
            }
        }
        self.branch(b, on.as_ref(), arms, locals, statics, bounds)
    }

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
            barb::ConstantView::Constructor(ctor) if class.is_cell() => self.static_cell(b, ctor),
            barb::ConstantView::Constructor(ctor) => {
                b.constant(class, u64::from(self.barb.tag(ctor.constructor())))
            }
            barb::ConstantView::Natural(number) => match number.try_u64() {
                Ok(lowered) => b.constant(class, lowered),
                Err(barb::TooWide) => b.natural(&number.to_biguint()),
            },
            barb::ConstantView::Spine(spine) => self.static_spine(b, value.owner(), spine),
        }
    }

    /// A spine whose step holds several fields is a chain of cells, the
    /// last step made first so each holds the rest already built.
    fn static_spine(
        &self,
        b: &mut Builder,
        owner: barb::TypeId,
        spine: barb::SpineView<'_>,
    ) -> ValueId {
        if let Some(id) = self.known_spine(b, owner, spine) {
            return known_object(b, id, Class::Cell(self.cells(owner)));
        }
        let ty = self.cells(owner);
        let barb::TypeShape::Spine {
            empty,
            push,
            recursive,
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a spine constant held as one value has a wide step");
        };
        let shape = self.cell_shape(b, empty);
        let mut rest = b.cell(ty, self.barb.tag(empty), shape, &[]);
        let shape = self.cell_shape(b, push);
        for fields in spine.elements().iter().rev() {
            let mut values = Vec::new();
            for at in 0..=fields.len() {
                if at == recursive {
                    values.push(rest);
                    continue;
                }
                let field = fields[at - usize::from(at > recursive)];
                self.stored_constant(b, push, at, field, &mut values);
            }
            rest = b.cell(ty, self.barb.tag(push), shape, &values);
        }
        rest
    }

    /// The same chain as image objects, where every field of every step
    /// has a static layout.
    fn known_spine(
        &self,
        b: &mut Builder,
        owner: barb::TypeId,
        spine: barb::SpineView<'_>,
    ) -> Option<crate::ir::KnownId> {
        let barb::TypeShape::Spine {
            empty,
            push,
            recursive,
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a spine constant held as one value has a wide step");
        };
        if self.stores_text(push) && !spine.elements().is_empty() {
            return None;
        }
        let shape = self.cell_shape(b, empty);
        let mut rest = b.known_object(crate::ir::Known {
            tag: Some(self.barb.tag(empty)),
            shape,
            count: 1,
            leaves: KnownLeaves::new(Vec::new()),
        });
        let shape = self.cell_shape(b, push);
        for fields in spine.elements().iter().rev() {
            let leaves =
                self.known_spine_fields(b, SequenceShape { push, recursive }, fields, rest)?;
            rest = b.known_object(crate::ir::Known {
                tag: Some(self.barb.tag(push)),
                shape,
                count: 1,
                leaves: KnownLeaves::new(leaves),
            });
        }
        Some(rest)
    }

    fn known_spine_fields(
        &self,
        b: &mut Builder,
        SequenceShape { push, recursive }: SequenceShape,
        fields: &[barb::Constant<'_>],
        rest: crate::ir::KnownId,
    ) -> Option<Vec<KnownLeaf>> {
        let mut leaves = Vec::new();
        for at in 0..=fields.len() {
            if at == recursive {
                leaves.push(KnownLeaf::Object(rest));
                continue;
            }
            let field = fields[at - usize::from(at > recursive)];
            match self.field_carried(push, at) {
                Some(Carried::One(class)) => leaves.push(self.known_value(b, class, field)?),
                Some(Carried::Flat(_)) => self.known_leaves(b, field, &mut leaves)?,
                None => {}
            }
        }
        Some(leaves)
    }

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

    fn static_leaves(&self, b: &mut Builder, value: barb::Constant<'_>, out: &mut Vec<ValueId>) {
        if self.is_sequence(value.owner()) {
            out.extend(self.static_sequence(b, value).iter().copied());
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

    /// An image object must fit the cell's field classes.
    fn static_cell(&self, b: &mut Builder, ctor: barb::ConstructorView<'_>) -> ValueId {
        let ty = self.cells(self.barb.ctor(ctor.constructor()).owner);
        if let Some(id) = self.known_cell(b, ctor) {
            return known_object(b, id, Class::Cell(ty));
        }
        let mut fields = Vec::new();
        if self.stores_text(ctor.constructor()) {
            for (at, value) in ctor.fields().into_iter().enumerate() {
                self.stored_constant(b, ctor.constructor(), at, value, &mut fields);
            }
        } else {
            self.static_fields(b, ctor, &mut fields);
        }
        let shape = self.cell_shape(b, ctor.constructor());
        b.cell(ty, self.barb.tag(ctor.constructor()), shape, &fields)
    }

    /// Static layout requires every field to fit its target layout.
    fn known_cell(
        &self,
        b: &mut Builder,
        ctor: barb::ConstructorView<'_>,
    ) -> Option<crate::ir::KnownId> {
        if self.stores_text(ctor.constructor()) {
            return None;
        }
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

    fn known_value(
        &self,
        b: &mut Builder,
        class: Class,
        value: barb::Constant<'_>,
    ) -> Option<KnownLeaf> {
        let value = barb::single_field_constant(self.barb, value);
        Some(match value.view() {
            barb::ConstantView::Constructor(ctor) if class.is_cell() => {
                KnownLeaf::Object(self.known_cell(b, ctor)?)
            }
            barb::ConstantView::Constructor(ctor) => {
                KnownLeaf::Number(u64::from(self.barb.tag(ctor.constructor())))
            }
            barb::ConstantView::Natural(number) => match number.try_u64() {
                Ok(lowered) => KnownLeaf::Number(lowered),
                Err(barb::TooWide) => KnownLeaf::Natural(number.to_biguint().to_bytes_le().into()),
            },
            barb::ConstantView::Spine(spine) => {
                KnownLeaf::Object(self.known_spine(b, value.owner(), spine)?)
            }
        })
    }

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

    fn known_leaves(
        &self,
        b: &mut Builder,
        value: barb::Constant<'_>,
        out: &mut Vec<KnownLeaf>,
    ) -> Option<()> {
        let storage = self.carries[value.owner().index()];
        if matches!(storage, Storage::Seq(_)) {
            out.extend(self.known_sequence(b, value)?.iter().cloned());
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
                    None if class.is_object() => {
                        let empty = b.shape(&[]);
                        KnownLeaf::Object(b.known_object(crate::ir::Known {
                            tag: class.is_cell().then_some(0),
                            shape: empty,
                            count: u32::from(class.is_cell()),
                            leaves: KnownLeaves::new(Vec::new()),
                        }))
                    }
                    // As for a value built at run time: packing reads it.
                    None => KnownLeaf::Number(class.facts().map_or(0, |bounds| bounds.low)),
                });
            }
        }
        out
    }

    fn known_sequence(
        &self,
        b: &mut Builder,
        value: barb::Constant<'_>,
    ) -> Option<Rc<[KnownLeaf]>> {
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
        if self.stores_field(push, element) && !spine.elements().is_empty() {
            return None;
        }
        let shape = self.element_shape(b, push, element);
        let KnownElements { leaves, count } =
            self.known_elements(b, spine, SequenceShape { push, recursive })?;
        let count = u32::try_from(count).ok()?;
        let buffer = b.known_object(crate::ir::Known {
            tag: None,
            shape,
            count,
            leaves: KnownLeaves::new(leaves),
        });
        let form = b.buffer_form(self.buffer(owner));
        Some(form.pack(
            KnownLeaf::Object(buffer),
            KnownLeaf::Number(0),
            KnownLeaf::Number(u64::from(count)),
        ))
    }

    fn known_elements(
        &self,
        b: &mut Builder,
        spine: barb::SpineView<'_>,
        SequenceShape { push, recursive }: SequenceShape,
    ) -> Option<KnownElements> {
        let element = usize::from(recursive == 0);
        let mut leaves = Vec::new();
        let count = if let Some(bytes) = spine.to_bytes() {
            if let Some(carried) = self.field_carried(push, element) {
                let Carried::One(class) = carried else {
                    unreachable!("a byte is not a product");
                };
                if class.is_object() {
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
        Some(KnownElements { leaves, count })
    }

    /// Push elements from the end because the sequence grows at the front.
    fn static_sequence(&self, b: &mut Builder, value: barb::Constant<'_>) -> Rc<[ValueId]> {
        let owner = peeled(self.barb, value.owner()).expect("a sequence is not cyclic");
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence constant has a sequence type");
        };
        let value = barb::single_field_constant(self.barb, value);
        let bytes = match value.view() {
            barb::ConstantView::Spine(spine) if spine.length() == 0u8.into() => Some(Vec::new()),
            barb::ConstantView::Spine(spine) => spine.to_bytes(),
            _ => None,
        };
        let Some(bytes) = bytes else {
            let barb::ConstantView::Spine(spine) = value.view() else {
                unreachable!("a sequence constant is a spine");
            };
            return self.static_elements(b, value, spine, SequenceShape { push, recursive });
        };
        if bytes.is_empty() {
            let shape = self.element_shape(b, push, usize::from(recursive == 0));
            let none = b.constant(Class::Word, 0);
            let buffer = b.buffer_empty(self.buffer(value.owner()), shape);
            return b.list_form(buffer).pack(buffer, none, none);
        }
        let known = self.lower_known_sequence(b, value);
        known.expect("a nonempty constant byte sequence must have a static layout")
    }

    fn lower_known_sequence(
        &self,
        b: &mut Builder,
        value: barb::Constant<'_>,
    ) -> Option<Rc<[ValueId]>> {
        let ty = self.buffer(value.owner());
        let form = b.buffer_form(ty);
        let known = self.known_sequence(b, value)?;
        let (&KnownLeaf::Object(buffer), &KnownLeaf::Number(len)) =
            (form.buffer(&known), form.length(&known))
        else {
            unreachable!("a known sequence has a constant buffer and length");
        };
        let buffer = b.push_known(buffer, Class::Buffer(ty));
        let start = b.constant(Class::Word, 0);
        Some(form.pack(buffer, start, b.constant(Class::Word, len)))
    }

    /// This path handles known elements that still need runtime construction.
    fn static_elements(
        &self,
        b: &mut Builder,
        value: barb::Constant<'_>,
        spine: barb::SpineView<'_>,
        sequence: SequenceShape,
    ) -> Rc<[ValueId]> {
        let elements = spine.elements();
        let shape = self.element_shape(b, sequence.push, usize::from(sequence.recursive == 0));
        let len = u64::try_from(elements.len()).expect("a length fits 64 bits");
        if let Some(sequence) = self.lower_known_sequence(b, value) {
            return sequence;
        }
        // Build each element just before its push to limit liveness.
        let mut buffer = b.buffer_empty(self.buffer(value.owner()), shape);
        let mut first = b.constant(Class::Word, 0);
        for (len, fields) in elements.iter().rev().enumerate() {
            let values = self.static_element(b, fields, sequence);
            let len = b.constant(
                Class::Word,
                u64::try_from(len).expect("a length fits 64 bits"),
            );
            [buffer, first] = b.buffer_push(BufferSlice::new(buffer, first, len), shape, &values);
        }
        b.list_form(buffer)
            .pack(buffer, first, b.constant(Class::Word, len))
    }

    fn static_element(
        &self,
        b: &mut Builder,
        fields: &[barb::Constant<'_>],
        SequenceShape { push, recursive }: SequenceShape,
    ) -> Vec<ValueId> {
        let mut values = Vec::new();
        for (at, &field) in fields.iter().enumerate() {
            let at = if at >= recursive { at + 1 } else { at };
            self.stored_constant(b, push, at, field, &mut values);
        }
        values
    }

    fn stored_constant(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        at: usize,
        field: barb::Constant<'_>,
        out: &mut Vec<ValueId>,
    ) {
        let Some(carried) = self.field_carried(ctor, at) else {
            return;
        };
        let from = out.len();
        match carried {
            Carried::One(class) => out.push(self.static_value(b, class, field)),
            Carried::Flat(_) => self.static_leaves(b, field, out),
        }
        if !self.stores_field(ctor, at) {
            return;
        }
        let lowered = LoweredValue::of(carried, &out[from..]);
        out.truncate(from);
        if self.stored.field(ctor, at).is_some() {
            let view = Self::byte_view(b, &lowered);
            out.extend([view.address, view.len]);
        } else {
            out.extend(self.encode_field(b, ctor, at, &lowered, carried));
        }
    }
}
