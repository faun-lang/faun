use super::typing::{Declared, Typing};
use super::{
    COUNTED, Carried, Class, FLAT_LEAVES, HostArgument, NamedParameter, Parameter, Routine,
    Routines, Storage, TAGGED_LEAVES, append_range, byte_element, byte_shaped, classes, counted,
    declared_bounds, describe_host_arguments, describe_parameters, is_intrinsic, leaf_names,
    peeled, pieces_shaped, tagged, uninhabited, width,
};

pub(super) struct Signature {
    pub(super) params: Vec<Class>,
    pub(super) returns: Vec<Class>,
}

/// Demand discovery and emission must follow the same reachable paths.
pub(super) struct Demand<'a> {
    pub(super) program: &'a barb::Program,
    pub(super) facts: &'a barb::Facts,
    pub(super) routines: &'a Routines,
    pub(super) reached: Vec<bool>,
    waiting: Vec<barb::FnId>,
    pub(super) takes: Vec<Vec<bool>>,
    // Every lowered introduction must demand its type before use.
    pub(super) carries: Vec<Storage>,
    pub(super) leaves: Vec<Class>,
    typing: Typing,
    /// The leaves of the sequences of each type of buffer, one run each.
    pub(super) sequences: std::collections::BTreeMap<crate::ir::TypeId, barb::Range>,
    /// The types of cells and buffers, joined once every type is demanded.
    pub(super) types: Vec<Declared>,
}

impl<'a> Demand<'a> {
    pub(super) fn discover(
        program: &'a barb::Program,
        facts: &'a barb::Facts,
        routines: &'a Routines,
        entry: barb::FnId,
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
            typing: Typing::new(program),
            sequences: std::collections::BTreeMap::new(),
            types: Vec::new(),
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
        demand.finish_types();
        Ok(demand)
    }

    /// Number the types as joined, in every class written so far.
    fn finish_types(&mut self) {
        let finished = std::mem::take(&mut self.typing).finish();
        for class in &mut self.leaves {
            *class = finished.class(*class);
        }
        for storage in &mut self.carries {
            if let Storage::Cell(ty) = *storage {
                *storage = match finished.class(Class::Cell(ty)) {
                    Class::Cell(ty) => Storage::Cell(ty),
                    _ => unreachable!("a cell's type is of cells"),
                };
            }
        }
        self.types = finished.declared;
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
        for (((name, ty), bounds), _) in self
            .program
            .parameter_names(id)
            .zip(self.program.params(id))
            .zip(self.facts.parameter_bounds(id))
            .zip(&self.takes[id.index()])
            .filter(|(((_, ty), _), used)| **used && self.carries[ty.index()].carried())
        {
            let carried = self.carries[ty.index()]
                .representation(*bounds)
                .expect("a carried parameter has a class");
            let leaves = leaf_names(self, *ty, carried, name);
            named.extend(
                leaves
                    .into_iter()
                    .zip(classes(&self.leaves, &carried).iter().copied())
                    .map(|(name, class)| NamedParameter { name, class }),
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
                // The provider reads a contiguous run of bytes.
                let one_byte = byte_element(self.program, self.facts, &self.carries, ty)
                    .width()
                    .is_some_and(|bits| (1..=8).contains(&bits));
                if byte_shaped(self.program, ty) && one_byte {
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
        let storage = represent(self.program, ty)?;
        // A representation is assumed boxed until flat storage has been
        // established. Only a type that refers to itself reads that, and
        // such a type is never flat, so its type of cells is named later.
        self.carries[ty.index()] = storage;
        if let Storage::Cell(_) = storage
            && let Some(product) = flattened(self.program, ty)
            && let Some(flat) = self.flatten(ty, product)?
        {
            self.carries[ty.index()] = flat;
            return Ok(());
        }
        if let Storage::Cell(_) = storage
            && let Some(sum) = summed(self.program, ty)
            && let Some(tagged) = self.tag(ty, sum)?
        {
            self.carries[ty.index()] = tagged;
            return Ok(());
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

    /// The leaves a sequence of type `ty` is held as: a buffer of its
    /// elements' type, where in it the sequence starts, and its length.
    fn sequence_leaves(&mut self, ty: barb::TypeId) -> barb::Range {
        let barb::TypeShape::Sequence { element, .. } =
            barb::type_shape(self.program, peeled(self.program, ty).unwrap_or(ty))
        else {
            unreachable!("a sequence's type is of a sequence");
        };
        let buffer = self.typing.elements(self.program, element);
        let leaves = &mut self.leaves;
        *self.sequences.entry(buffer).or_insert_with(|| {
            append_range(leaves, &[Class::Buffer(buffer), Class::Word, Class::Word])
        })
    }

    /// Product layout depends on all field representations having been
    /// demanded.
    pub(super) fn flatten(
        &mut self,
        ty: barb::TypeId,
        product: barb::TypeId,
    ) -> Result<Option<Storage>, String> {
        if product != ty {
            self.type_(product)?;
            let inner = self.carries[product.index()];
            return Ok(matches!(inner, Storage::Flat(_) | Storage::Erased).then_some(inner));
        }
        let barb::TypeShape::Product { constructor } = barb::type_shape(self.program, ty) else {
            unreachable!("a flattened type is a product");
        };
        let fields = self.program.fields(constructor).to_vec();
        for &field in &fields {
            self.type_(field)?;
        }
        let mut leaves = Vec::new();
        for at in 0..fields.len() {
            let carried = field_carried(self.program, self.facts, &self.carries, constructor, at);
            if let Some(carried) = carried {
                leaves.extend_from_slice(classes(&self.leaves, &carried));
            }
        }
        Ok((leaves.len() <= FLAT_LEAVES).then(|| {
            if leaves.is_empty() {
                Storage::Erased
            } else {
                Storage::Flat(append_range(&mut self.leaves, &leaves))
            }
        }))
    }

    /// A sum's layout by value where it is narrow enough: its tag, then a slot
    /// for each leaf of its widest constructor, class by class.
    #[expect(
        clippy::too_many_lines,
        reason = "demanding the fields and laying out their slots are one decision"
    )]
    pub(super) fn tag(
        &mut self,
        ty: barb::TypeId,
        sum: barb::TypeId,
    ) -> Result<Option<Storage>, String> {
        if sum != ty {
            self.type_(sum)?;
            let inner = self.carries[sum.index()];
            return Ok(matches!(inner, Storage::Tagged(_)).then_some(inner));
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
        let word = crate::ir::WordWidth::new(self.routines.word());
        let mut scalars: Vec<Class> = Vec::new();
        // Each slot of each kind holding a claim, and the objects two
        // constructors hold in one slot, whose types the slot joins.
        let mut slots: [Vec<Class>; COUNTED] = Default::default();
        let mut shared = Vec::new();
        for &ctor in &ctors {
            let mut scalar = 0;
            let mut here = [0; COUNTED];
            for at in 0..self.program.fields(ctor).len() {
                let Some(carried) =
                    field_carried(self.program, self.facts, &self.carries, ctor, at)
                else {
                    continue;
                };
                for &class in classes(&self.leaves, &carried) {
                    if let Some(kind) = counted(class) {
                        match slots[kind].get(here[kind]) {
                            Some(&slot) if slot != class => shared.push((slot, class)),
                            Some(_) => {}
                            None => slots[kind].push(class),
                        }
                        here[kind] += 1;
                        continue;
                    }
                    match class {
                        Class::Bounded(_) | Class::Word => {
                            match scalars.get_mut(scalar) {
                                Some(slot) => *slot = word.widest(*slot, class),
                                None => scalars.push(class),
                            }
                            scalar += 1;
                        }
                        // An address has no safe inactive value.
                        _ => return Ok(None),
                    }
                }
            }
        }
        if 1 + scalars.len() + slots.iter().map(Vec::len).sum::<usize>() > TAGGED_LEAVES {
            return Ok(None);
        }
        for (slot, class) in shared {
            self.typing.join(slot, class);
        }
        let most = u64::try_from(ctors.len() - 1).expect("a sane constructor count");
        let mut leaves = vec![Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(most),
        })];
        leaves.extend(scalars);
        leaves.extend(slots.into_iter().flatten());
        Ok(Some(Storage::Tagged(append_range(
            &mut self.leaves,
            &leaves,
        ))))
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

/// Demand, result analysis, and emission must agree about refined types.
pub(super) fn reachable(
    program: &barb::Program,
    arms: barb::Range,
    bounds: barb::Bounds,
) -> impl Iterator<Item = barb::Arm> + '_ {
    program.arms(arms).iter().copied().filter(move |arm| {
        match barb::type_shape(program, program.ctor(arm.ctor).owner) {
            // Numeric bounds constrain values. Sequence bounds constrain
            // length.
            barb::TypeShape::Natural { empty, .. } | barb::TypeShape::Sequence { empty, .. }
                if arm.ctor == empty =>
            {
                bounds.low == 0
            }
            barb::TypeShape::Natural { .. } | barb::TypeShape::Sequence { .. } => {
                bounds.high != Some(0)
            }
            barb::TypeShape::Enumeration | barb::TypeShape::Sum => {
                let tag = u64::from(program.tag(arm.ctor));
                tag >= bounds.low && bounds.high.is_none_or(|high| tag <= high)
            }
            barb::TypeShape::Uninhabited
            | barb::TypeShape::Unit { .. }
            | barb::TypeShape::Wrapper { .. }
            | barb::TypeShape::Product { .. }
            | barb::TypeShape::Spine { .. } => true,
        }
    })
}

fn represent(program: &barb::Program, id: barb::TypeId) -> Result<Storage, String> {
    let name = program.name(program.type_(id).name);
    let mut represented = id;
    for _ in 0..program.types().len() {
        match barb::type_shape(program, represented) {
            barb::TypeShape::Uninhabited | barb::TypeShape::Unit { .. } => {
                return Ok(Storage::Erased);
            }
            barb::TypeShape::Enumeration => return Ok(Storage::Scalar),
            barb::TypeShape::Wrapper { field, .. } => represented = field,
            barb::TypeShape::Natural { .. } => {
                // The value's bounds, not just its type, determine its width.
                return Ok(Storage::Scalar);
            }
            barb::TypeShape::Sequence { .. } => return Ok(Storage::Seq(barb::Range::EMPTY)),
            barb::TypeShape::Spine { .. }
            | barb::TypeShape::Product { .. }
            | barb::TypeShape::Sum => {
                return Ok(Storage::Cell(crate::ir::TypeId::ERASED));
            }
        }
    }
    Err(format!("`{name}` has a cyclic transparent representation"))
}

/// Wrappers may carry a flat product without using extra slots.
fn flattened(program: &barb::Program, id: barb::TypeId) -> Option<barb::TypeId> {
    let product = peeled(program, id)?;
    let barb::TypeShape::Product { constructor } = barb::type_shape(program, product) else {
        return None;
    };
    let mut seen = vec![false; program.types().len()];
    let mut waiting = program.fields(constructor).to_vec();
    while let Some(field) = waiting.pop() {
        let field = peeled(program, field)?;
        if field == product {
            return None;
        }
        if std::mem::replace(&mut seen[field.index()], true) {
            continue;
        }
        if let barb::TypeShape::Product { constructor } = barb::type_shape(program, field) {
            waiting.extend_from_slice(program.fields(constructor));
        }
    }
    Some(product)
}

/// Wrappers may carry a tagged union without using extra slots.
fn summed(program: &barb::Program, id: barb::TypeId) -> Option<barb::TypeId> {
    let sum = peeled(program, id)?;
    if barb::type_shape(program, sum) != barb::TypeShape::Sum {
        return None;
    }
    let mut seen = vec![false; program.types().len()];
    let mut waiting: Vec<_> = program
        .ctors(sum)
        .iter()
        .flat_map(|ctor| program.types_of(ctor.fields))
        .copied()
        .collect();
    while let Some(field) = waiting.pop() {
        if field == sum {
            return None;
        }
        if std::mem::replace(&mut seen[field.index()], true) {
            continue;
        }
        waiting.extend(
            program
                .ctors(field)
                .iter()
                .flat_map(|ctor| program.types_of(ctor.fields))
                .copied(),
        );
    }
    Some(sum)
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
        Storage::Scalar if bounds.width().is_none() && tagged(program, ty) => {
            Some(Carried::One(Class::Word))
        }
        Storage::Scalar => Some(Carried::One(width(bounds))),
        Storage::Flat(run) | Storage::Tagged(run) | Storage::Seq(run) => Some(Carried::Flat(run)),
        Storage::Erased => None,
        Storage::Undemanded => panic!("a bound field type must have been demanded"),
    }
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
