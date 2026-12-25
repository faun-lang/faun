use crate::ir::data_layout::{Aggregate, Cause, aggregate, by_value_sum, flat_product, represent};
use barb::flow::reachable;

use super::tagged_text::{DenseTag, DenseTags, Fields, TextSlot, ordered_leaves};
use super::typing::{Declared, Typing};
use super::{
    COUNTED, Carried, Class, HostArgument, NamedParameter, Parameter, Routine, Routines, Storage,
    append_range, byte_element, byte_shaped, classes, counted, declared_bounds,
    describe_host_arguments, describe_parameters, is_intrinsic, leaf_names, number,
    numbers_element, peeled, pieces_shaped, tagged, uninhabited, width,
};

/// The narrowest word that a sum of two numbers is held in as a signed one: a
/// smaller machine works on a word of its own registers at more than one
/// instruction.
const NARROWEST_SIGNED: u16 = 32;

pub(super) struct Signature {
    pub(super) params: Vec<Class>,
    pub(super) returns: Vec<Class>,
}

/// Demand discovery and emission must follow the same reachable paths.
pub(in crate::ir) struct Demand<'a> {
    pub(in crate::ir) program: &'a barb::Program,
    pub(in crate::ir) facts: &'a barb::Facts,
    pub(super) routines: &'a Routines,
    pub(super) reached: Vec<bool>,
    waiting: Vec<barb::FnId>,
    pub(super) takes: Vec<Vec<bool>>,
    // Every lowered introduction must demand its type before use.
    pub(in crate::ir) carries: Vec<Storage>,
    pub(in crate::ir) leaves: Vec<Class>,
    pub(super) dense_tags: DenseTags,
    stored: Option<&'a crate::ir::data_layout::StoredLists>,
    typing: Typing,
    /// The products being laid out, outermost first.
    flattening: Vec<barb::TypeId>,
    /// Products to lay out after those, whose layout they repeat.
    later: Vec<barb::TypeId>,
    /// The leaves of the sequences of each type of buffer, one run each.
    pub(super) sequences: std::collections::BTreeMap<crate::ir::TypeId, barb::Range>,
    /// The types of cells and buffers, once every type is demanded.
    pub(super) types: Vec<Declared>,
    /// Which types a routine reads as the elements of a sequence, at their
    /// full width.
    exact: Vec<bool>,
    pub(in crate::ir) rejected: Option<Vec<Option<(Aggregate, Cause)>>>,
}

#[derive(Default)]
struct SumSlots {
    scalars: Vec<Class>,
    slots: [Vec<Vec<Class>>; COUNTED],
}

struct ArmSlots<'a> {
    joined: &'a mut SumSlots,
    scalar: usize,
    managed: [usize; COUNTED],
    word: crate::ir::WordWidth,
}

impl ArmSlots<'_> {
    fn place(&mut self, class: Class) -> Result<(), Cause> {
        if let Some(kind) = counted(class) {
            let slots = &mut self.joined.slots[kind];
            match slots.get_mut(self.managed[kind]) {
                Some(slot) => slot.push(class),
                None => slots.push(vec![class]),
            }
            self.managed[kind] += 1;
            return Ok(());
        }
        // An address has no safe inactive value.
        if !matches!(class, Class::Bounded(_) | Class::Word) {
            return Err(Cause::InactiveAddress);
        }
        let scalars = &mut self.joined.scalars;
        match scalars.get_mut(self.scalar) {
            Some(slot) => *slot = self.word.widest(*slot, class),
            None => scalars.push(class),
        }
        self.scalar += 1;
        Ok(())
    }
}

impl<'a> Demand<'a> {
    pub(super) fn discover(
        program: &'a barb::Program,
        facts: &'a barb::Facts,
        routines: &'a Routines,
        entry: barb::FnId,
        reporting: bool,
    ) -> Result<Self, String> {
        Self::with_storage(program, facts, routines, entry, reporting, None)
    }

    pub(super) fn with_bounded_fields(
        self,
        stored: &'a crate::ir::data_layout::StoredLists,
    ) -> Result<Self, String> {
        if !stored.has_flat(self.program, &self.carries) {
            return Ok(self);
        }
        Self::with_storage(
            self.program,
            self.facts,
            self.routines,
            self.program.entry(),
            self.rejected.is_some(),
            Some(stored),
        )
    }

    fn with_storage(
        program: &'a barb::Program,
        facts: &'a barb::Facts,
        routines: &'a Routines,
        entry: barb::FnId,
        reporting: bool,
        stored: Option<&'a crate::ir::data_layout::StoredLists>,
    ) -> Result<Self, String> {
        let mut demand = Self {
            program,
            facts,
            routines,
            reached: vec![false; program.functions().len()],
            waiting: vec![entry],
            takes: read_before_walking(program, facts, routines),
            carries: vec![Storage::Undemanded; program.types().len()],
            leaves: Vec::new(),
            dense_tags: DenseTags::new(),
            stored,
            typing: Typing::new(program),
            flattening: Vec::new(),
            later: Vec::new(),
            sequences: std::collections::BTreeMap::new(),
            types: Vec::new(),
            exact: read_by_routines(program),
            rejected: reporting.then(|| vec![None; program.types().len()]),
        };
        while let Some(id) = demand.waiting.pop() {
            if std::mem::replace(&mut demand.reached[id.index()], true) {
                continue;
            }
            let function = program.function(id);
            demand.type_(function.result)?;
            if !is_intrinsic(facts, routines, id)
                && let Some(body) = function.body()
            {
                demand.body(body)?;
            }
        }
        demand.discover_parameters();
        demand.represent_parameters()?;
        demand.types = std::mem::take(&mut demand.typing.declared);
        Ok(demand)
    }

    fn represent_parameters(&mut self) -> Result<(), String> {
        for id in self.program.function_ids() {
            let at = id.index();
            if !self.reached[at] {
                continue;
            }
            let types: Vec<_> = self
                .program
                .params(id)
                .iter()
                .zip(&self.takes[at])
                .filter_map(|(&ty, &used)| used.then_some(ty))
                .collect();
            for ty in types {
                self.type_(ty)?;
            }
        }
        Ok(())
    }

    fn discover_parameters(&mut self) {
        loop {
            let previous = self.takes.clone();
            let mut changed = false;
            for id in self.program.function_ids() {
                let at = id.index();
                if !self.reached[at] || is_intrinsic(self.facts, self.routines, id) {
                    continue;
                }
                let Some(body) = self.program.function(id).body() else {
                    continue;
                };
                let mut found = vec![false; self.program.params(id).len()];
                self.demanded_parameters(body, &previous, &mut found);
                for (is_read, found) in self.takes[at].iter_mut().zip(found) {
                    if found && !*is_read {
                        *is_read = true;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Flattening a product creates one machine slot per leaf.
    pub(super) fn named_params(&self, id: barb::FnId) -> Vec<NamedParameter> {
        let mut named = Vec::new();
        for (source, (((name, ty), bounds), _)) in self
            .program
            .parameter_names(id)
            .zip(self.program.params(id))
            .zip(self.facts.parameter_bounds(id))
            .zip(&self.takes[id.index()])
            .enumerate()
            .filter(|(_, (((_, ty), _), used))| **used && self.carries[ty.index()].carried())
        {
            let carried = self.carries[ty.index()]
                .representation(*bounds)
                .expect("a carried parameter has a class");
            let leaves = leaf_names(self, *ty, carried, name);
            named.extend(
                leaves
                    .into_iter()
                    .zip(classes(&self.leaves, &carried).iter().copied())
                    .map(|(name, class)| NamedParameter {
                        name,
                        class,
                        source,
                    }),
            );
        }
        named
    }

    /// External arguments follow the provider contract.
    fn carried_sentence(&self, carried: &[(&barb::TypeId, &barb::Bounds)]) -> String {
        if carried.is_empty() {
            return "nothing".to_owned();
        }
        carried
            .iter()
            .map(
                |(ty, bounds)| match self.carries[ty.index()].representation(**bounds) {
                    Some(Carried::One(Class::Cell(_))) => {
                        describe_host_arguments(&[HostArgument::Bytes])
                    }
                    Some(Carried::One(class)) => {
                        describe_host_arguments(&[HostArgument::Value(class)])
                    }
                    Some(Carried::Flat(_))
                        if matches!(self.carries[ty.index()], Storage::Seq(_)) =>
                    {
                        describe_host_arguments(&[HostArgument::Bytes])
                    }
                    Some(Carried::Flat(_)) => "a product".to_owned(),
                    None => unreachable!("a passed argument must have a representation"),
                },
            )
            .collect::<Vec<_>>()
            .join(" and ")
    }

    fn read_by(&self, id: barb::FnId) -> Vec<(&barb::TypeId, &barb::Bounds)> {
        self.program
            .params(id)
            .iter()
            .zip(self.facts.parameter_bounds(id))
            .filter(|(ty, _)| self.carries[ty.index()] != Storage::Erased)
            .collect()
    }

    pub(super) fn host_arguments(
        &self,
        id: barb::FnId,
        required: &Routine,
    ) -> Result<Vec<HostArgument>, String> {
        let name = required.name.as_str();
        let carried = self.read_by(id);
        // Validate a converted argument against the provider's accepted class.
        if carried.len() != required.parameters.len() {
            return Err(format!(
                "`{name}` requires {}, but receives {}",
                describe_parameters(&required.parameters),
                self.carried_sentence(&carried),
            ));
        }
        carried
            .into_iter()
            .zip(&required.parameters)
            .map(|((ty, bounds), takes)| self.host_argument(name, *ty, *bounds, *takes))
            .collect()
    }

    /// What a routine named `name` is passed for a parameter of type `ty`,
    /// where it takes `takes`.
    fn host_argument(
        &self,
        name: &str,
        ty: barb::TypeId,
        bounds: barb::Bounds,
        takes: Parameter,
    ) -> Result<HostArgument, String> {
        let type_name = || self.program.name(self.program.type_(ty).name);
        match takes {
            Parameter::Pieces if pieces_shaped(self.program, ty) => Ok(HostArgument::Pieces),
            Parameter::Pieces => Err(format!(
                "`{name}` reads byte strings, and `{}` is not a list of them",
                type_name()
            )),
            Parameter::Bytes | Parameter::Onto => {
                // The provider reads a contiguous run of numbers, each as
                // wide as its type, or a byte where it is a natural.
                let stored = byte_element(self.program, self.facts, &self.carries, ty).width();
                let wide = numbers_element(self.program, ty)
                    .and_then(|element| number(self.program, element).flatten())
                    .filter(|&bits| bits > 8);
                let read = wide.map_or_else(
                    || stored.is_some_and(|bits| (1..=8).contains(&bits)),
                    |bits| takes == Parameter::Bytes && stored == Some(bits),
                );
                if byte_shaped(self.program, ty) && read {
                    Ok(HostArgument::Bytes)
                } else {
                    Err(format!(
                        "`{name}` reads a byte string, and `{}` is not one",
                        type_name()
                    ))
                }
            }
            Parameter::Scalar(_) => match self.carries[ty.index()].representation(bounds) {
                Some(Carried::One(class)) => Ok(HostArgument::Value(class)),
                _ => Err(format!(
                    "`{name}` reads {}, and `{}` is a product",
                    describe_parameters(std::slice::from_ref(&takes)),
                    type_name()
                )),
            },
        }
    }

    pub(super) fn host_parameter_names(&self, id: barb::FnId) -> Vec<String> {
        self.program
            .parameter_names(id)
            .zip(self.program.params(id))
            .filter(|(_, ty)| self.carries[ty.index()] != Storage::Erased)
            .map(|(name, _)| name.to_owned())
            .collect()
    }

    /// Erased and unused parameters take no machine slot.
    pub(super) fn signature(&self, id: barb::FnId) -> Signature {
        let mut params = Vec::new();
        for ((ty, bounds), _) in self
            .program
            .params(id)
            .iter()
            .zip(self.facts.parameter_bounds(id))
            .zip(&self.takes[id.index()])
            .filter(|((ty, _), used)| **used && self.carries[ty.index()].carried())
        {
            let carried = self.carries[ty.index()]
                .representation(*bounds)
                .expect("a carried parameter has a class");
            params.extend_from_slice(classes(&self.leaves, &carried));
        }
        let result = self.program.function(id).result;
        let returns = self.carries[result.index()]
            .representation(self.facts.result_bounds(id))
            .map_or_else(Vec::new, |carried| classes(&self.leaves, &carried).to_vec());
        Signature { params, returns }
    }

    pub(super) fn type_(&mut self, ty: barb::TypeId) -> Result<(), String> {
        if self.carries[ty.index()] != Storage::Undemanded {
            return Ok(());
        }
        let storage = match represent(self.program, ty)? {
            Storage::Scalar if self.exact[ty.index()] => Storage::Exact,
            storage => storage,
        };
        // A representation is assumed boxed until flat storage has been
        // established. Only a type that refers to itself reads that, and
        // such a type is flat only if it does so through a list or a cell,
        // where `flatten` waits. So its type of cells is named later.
        self.carries[ty.index()] = storage;
        if let Storage::Cell(_) = storage
            && let Some(aggregate) = aggregate(self.program, ty)
        {
            match self.aggregate(ty, aggregate)? {
                Ok(carried) => {
                    self.carries[ty.index()] = carried;
                    return self.lay_out_later();
                }
                Err(cause) => {
                    if let Some(rejected) = &mut self.rejected {
                        rejected[ty.index()] = Some((aggregate, cause));
                    }
                }
            }
        }
        match storage {
            Storage::Cell(_) => {
                let cells = self.typing.cells(self.program, ty);
                self.carries[ty.index()] = Storage::Cell(cells);
                self.type_fields(ty)
            }
            Storage::Seq(_) => {
                let run = self.sequence_leaves(ty);
                self.carries[ty.index()] = Storage::Seq(run);
                self.type_fields(ty)
            }
            _ => Ok(()),
        }
    }

    /// Lay out the products that waited, once none is being laid out.
    fn lay_out_later(&mut self) -> Result<(), String> {
        while self.flattening.is_empty()
            && let Some(ty) = self.later.pop()
        {
            self.type_(ty)?;
        }
        Ok(())
    }

    fn aggregate(
        &mut self,
        ty: barb::TypeId,
        aggregate: Aggregate,
    ) -> Result<Result<Storage, Cause>, String> {
        let inner = match aggregate.candidate(self.program) {
            Ok(inner) => inner,
            Err(cause) => return Ok(Err(cause)),
        };
        let Aggregate::Product(_) = aggregate else {
            return self.tag(ty, inner);
        };
        self.flattening.push(ty);
        let storage = self.flatten(ty, inner)?;
        self.flattening.pop();
        if storage == Ok(Storage::Undemanded) {
            self.later.push(ty);
        }
        Ok(storage)
    }

    /// Whether the layout of `ty` is still being worked out: a product may
    /// hold a list of products that hold it.
    fn is_unsettled(&self, ty: barb::TypeId) -> bool {
        self.carries[ty.index()] == Storage::Undemanded || self.flattening.contains(&ty)
    }

    /// The leaves a sequence of type `ty` is held as: a buffer of its
    /// elements' type, where in it the sequence starts, and its length.
    fn sequence_leaves(&mut self, ty: barb::TypeId) -> barb::Range {
        let barb::TypeShape::Sequence { element, .. } =
            barb::type_shape(self.program, peeled(self.program, ty).unwrap_or(ty))
        else {
            unreachable!("a sequence's type is of a sequence");
        };
        let (buffer, form) = self.typing.elements(self.program, element);
        let leaves = &mut self.leaves;
        *self
            .sequences
            .entry(buffer)
            .or_insert_with(|| form.declare(buffer, leaves))
    }

    /// Product layout depends on all field representations having been
    /// demanded. The product stays undemanded where one is unsettled.
    pub(super) fn flatten(
        &mut self,
        ty: barb::TypeId,
        product: barb::TypeId,
    ) -> Result<Result<Storage, Cause>, String> {
        if product != ty {
            self.type_(product)?;
            if self.is_unsettled(product) {
                return Ok(Ok(Storage::Undemanded));
            }
            let inner = self.carries[product.index()];
            return Ok(matches!(inner, Storage::Flat(_) | Storage::Erased)
                .then_some(inner)
                .ok_or(Cause::WrappedCell));
        }
        let barb::TypeShape::Product { constructor } = barb::type_shape(self.program, ty) else {
            unreachable!("a flattened type is a product");
        };
        let fields = self.program.fields(constructor).to_vec();
        for &field in &fields {
            self.type_(field)?;
        }
        if fields.iter().any(|&field| self.is_unsettled(field)) {
            return Ok(Ok(Storage::Undemanded));
        }
        let mut leaves = Vec::new();
        for at in 0..fields.len() {
            let carried = field_carried(self.program, self.facts, &self.carries, constructor, at);
            if let Some(carried) = carried {
                leaves.extend_from_slice(classes(&self.leaves, &carried));
            }
        }
        Ok(flat_product(leaves.len()).map(|()| {
            if leaves.is_empty() {
                Storage::Erased
            } else {
                Storage::Flat(append_range(&mut self.leaves, &leaves))
            }
        }))
    }

    /// A sum's layout by value where it is narrow enough: its tag, then a slot
    /// for each leaf of its widest constructor, class by class.
    pub(super) fn tag(
        &mut self,
        ty: barb::TypeId,
        sum: barb::TypeId,
    ) -> Result<Result<Storage, Cause>, String> {
        if sum != ty {
            self.type_(sum)?;
            let inner = self.carries[sum.index()];
            return Ok(matches!(inner, Storage::Tagged(_) | Storage::Signed(_))
                .then_some(inner)
                .ok_or(Cause::WrappedCell));
        }
        let ctors: Vec<_> = (0..self.program.ctors(ty).len())
            .map(|tag| {
                self.program
                    .ctor_at(ty, u32::try_from(tag).expect("a sane tag"))
            })
            .collect();
        for &ctor in &ctors {
            for field in self.program.fields(ctor).to_vec() {
                self.type_(field)?;
            }
        }
        Ok(self.tag_layout(ty, &ctors))
    }

    fn tag_layout(&mut self, ty: barb::TypeId, ctors: &[barb::CtorId]) -> Result<Storage, Cause> {
        if self.fits_signed(ctors) {
            return Ok(Storage::Signed(append_range(
                &mut self.leaves,
                &[Class::Word],
            )));
        }
        let layouts = self.text_fields().map_or_else(Vec::new, |fields| {
            ctors.iter().map(|&ctor| fields.arm(ctor)).collect()
        });
        let text = layouts.iter().map(Vec::len).sum::<usize>();
        let SumSlots { scalars, slots } =
            self.sum_slots(ctors, if text == 0 { &[] } else { &layouts })?;
        by_value_sum(1 + scalars.len() + slots.iter().map(Vec::len).sum::<usize>() + 3 * text)?;
        let most = u64::try_from(ctors.len() - 1).expect("a sane constructor count");
        let mut leaves = vec![Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(most),
        })];
        leaves.extend(scalars);
        for carried in slots.iter().flatten() {
            leaves.push(match carried[0] {
                Class::Natural => Class::Natural,
                _ => self.typing.slot(carried),
            });
        }
        if text != 0 {
            let fields = self.text_fields().expect("dense text is enabled");
            let plan = DenseTag::place(&fields, ctors, &layouts, &mut leaves);
            self.dense_tags.insert(ty, plan);
        }
        Ok(Storage::Tagged(append_range(&mut self.leaves, &leaves)))
    }

    /// Whether a sum of `ctors` is held in one word, whose top bit is its tag.
    fn fits_signed(&self, ctors: &[barb::CtorId]) -> bool {
        let word = self.routines.word();
        let magnitude = |&ctor: &barb::CtorId| {
            let &[field] = self.program.fields(ctor) else {
                return false;
            };
            let natural = matches!(
                barb::type_shape(self.program, field),
                barb::TypeShape::Natural { .. }
            );
            let carried = field_carried(self.program, self.facts, &self.carries, ctor, 0);
            natural
                && matches!(carried, Some(Carried::One(class @ Class::Bounded(_)))
                    if class.width().is_some_and(|bits| bits < word))
        };
        word >= NARROWEST_SIGNED && ctors.len() == 2 && ctors.iter().all(magnitude)
    }

    fn text_fields(&self) -> Option<Fields<'_>> {
        Some(Fields {
            program: self.program,
            facts: self.facts,
            carries: &self.carries,
            leaves: &self.leaves,
            stored: self.stored?,
            tags: &self.dense_tags,
        })
    }

    fn sum_slots(
        &self,
        ctors: &[barb::CtorId],
        layouts: &[Vec<TextSlot>],
    ) -> Result<SumSlots, Cause> {
        let word = crate::ir::WordWidth::new(self.routines.word());
        // What each constructor holds in each slot of each kind holding a
        // claim.
        let mut joined = SumSlots::default();
        for (arm, &ctor) in ctors.iter().enumerate() {
            let mut next = ArmSlots {
                joined: &mut joined,
                scalar: 0,
                managed: [0; COUNTED],
                word,
            };
            if let Some(layout) = layouts.get(arm) {
                let fields = self.text_fields().expect("dense text is enabled");
                for (_, class) in ordered_leaves(&fields.leaf_classes(ctor), layout) {
                    next.place(class)?;
                }
                continue;
            }
            for at in 0..self.program.fields(ctor).len() {
                if let Some(carried) =
                    field_carried(self.program, self.facts, &self.carries, ctor, at)
                {
                    for &class in classes(&self.leaves, &carried) {
                        next.place(class)?;
                    }
                }
            }
        }
        Ok(joined)
    }

    fn type_fields(&mut self, ty: barb::TypeId) -> Result<(), String> {
        let fields: Vec<_> = self
            .program
            .ctors(ty)
            .iter()
            .flat_map(|ctor| self.program.types_of(ctor.fields))
            .copied()
            .collect();
        for field in fields {
            self.type_(field)?;
        }
        Ok(())
    }

    /// Unreachable reads cannot force a parameter into the signature.
    fn demanded_parameters(
        &self,
        body: barb::Body,
        takes: &[Vec<bool>],
        found: &mut [bool],
    ) -> bool {
        for &expr in self
            .program
            .bindings(body.bindings)
            .iter()
            .chain([&body.tail])
        {
            match self.program.expr(expr) {
                barb::Expr::Atom(atom) => mark_parameter(atom, found),
                barb::Expr::Static(_) => {}
                barb::Expr::Con(_, args) => {
                    for &atom in self.program.atoms(args) {
                        mark_parameter(atom, found);
                    }
                }
                barb::Expr::Call(called, args) => {
                    for (&atom, &needed) in
                        self.program.atoms(args).iter().zip(&takes[called.index()])
                    {
                        if needed {
                            mark_parameter(atom, found);
                        }
                    }
                    if uninhabited(self.program, self.program.function(called).result) {
                        return false;
                    }
                }
                barb::Expr::Match(scrutinee, arms) => {
                    mark_parameter(scrutinee, found);
                    let mut returns = false;
                    for arm in reachable(self.program, arms, self.facts.scrutinee_bounds(expr)) {
                        returns |= self.demanded_parameters(arm.body, takes, found);
                    }
                    if !returns {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// This reachability decision must match body lowering.
    pub(super) fn body(&mut self, body: barb::Body) -> Result<bool, String> {
        for &expr in self
            .program
            .bindings(body.bindings)
            .iter()
            .chain([&body.tail])
        {
            if !self.expr(expr)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn expr(&mut self, expr: barb::ExprId) -> Result<bool, String> {
        match self.program.expr(expr) {
            barb::Expr::Atom(_) => {}
            barb::Expr::Static(value) => self.type_(self.program.constant(value).owner())?,
            barb::Expr::Con(ctor, _) => self.type_(self.program.ctor(ctor).owner)?,
            barb::Expr::Call(id, _) => {
                self.waiting.push(id);
                return Ok(!uninhabited(self.program, self.program.function(id).result));
            }
            barb::Expr::Match(_, arms) => {
                let mut returns = false;
                for arm in reachable(self.program, arms, self.facts.scrutinee_bounds(expr)) {
                    for &ty in self.program.fields(arm.ctor) {
                        self.type_(ty)?;
                    }
                    // Every reachable arm can demand a representation.
                    returns |= self.body(arm.body)?;
                }
                return Ok(returns);
            }
        }
        Ok(true)
    }
}

fn mark_parameter(atom: barb::Atom, found: &mut [bool]) {
    if let Some(used) = found.get_mut(atom.0.index()) {
        *used = true;
    }
}

pub(super) fn field_carried(
    program: &barb::Program,
    facts: &barb::Facts,
    carries: &[Storage],
    ctor: barb::CtorId,
    at: usize,
) -> Option<Carried> {
    let ty = program.fields(ctor)[at];
    // The ranges can be wider than the type, as for a rotation's sum of its
    // two halves, and a list of bytes must still be held a byte to an element.
    let bounds = facts
        .field_bounds(program, ctor, at)
        .and(declared_bounds(program, ty));
    match carries[ty.index()] {
        Storage::Cell(ty) => Some(Carried::One(Class::Cell(ty))),
        Storage::Exact if pushes(program, ctor) => {
            Some(Carried::One(width(declared_bounds(program, ty))))
        }
        Storage::Scalar | Storage::Exact if bounds.width().is_none() && tagged(program, ty) => {
            Some(Carried::One(Class::Word))
        }
        Storage::Scalar | Storage::Exact => Some(Carried::One(width(bounds))),
        Storage::Flat(run) | Storage::Tagged(run) | Storage::Signed(run) | Storage::Seq(run) => {
            Some(Carried::Flat(run))
        }
        Storage::Erased => None,
        Storage::Undemanded => panic!("a bound field type must have been demanded"),
    }
}

/// Whether `ctor` adds an element to a sequence.
pub(super) fn pushes(program: &barb::Program, ctor: barb::CtorId) -> bool {
    matches!(
        barb::type_shape(program, program.ctor(ctor).owner),
        barb::TypeShape::Sequence { push, .. } if push == ctor
    )
}

/// Which types are numbers that a routine reads as the elements of a
/// sequence, wider than a byte: a list of them is held at their full
/// width, as the routine reads it.
fn read_by_routines(program: &barb::Program) -> Vec<bool> {
    let mut exact = vec![false; program.types().len()];
    let routines = program
        .function_ids()
        .filter(|&id| program.function(id).provider().is_some());
    for id in routines {
        for &ty in program.params(id) {
            if let Some(element) = numbers_element(program, ty)
                && number(program, element)
                    .flatten()
                    .is_some_and(|bits| bits > 8)
            {
                exact[element.index()] = true;
            }
        }
    }
    exact
}

/// External signatures must be established before walking internal bodies.
fn read_before_walking(
    program: &barb::Program,
    facts: &barb::Facts,
    routines: &Routines,
) -> Vec<Vec<bool>> {
    program
        .function_ids()
        .zip(program.functions())
        .map(|(id, function)| {
            let external = function.body().is_none() || is_intrinsic(facts, routines, id);
            vec![external; program.params(id).len()]
        })
        .collect()
}
