use super::{
    Carried, Class, FLAT_LEAVES, HostArgument, NamedParameter, Parameter, Routine, Routines,
    SEQUENCE_LEAVES, Storage, append_range, authority, byte_element, byte_shaped, classes,
    describe_host_arguments, describe_parameters, is_intrinsic, leaf_names, peeled,
    requires_authority, sequence_run, tagged, uninhabited, width,
};

pub(super) struct Signature {
    pub(super) params: Vec<Class>,
    pub(super) returns: Vec<Class>,
}

/// Function and representation demand follow the same paths as emission:
/// recognized definitions become instructions, impossible arms disappear,
/// and a body stops at its first binding that cannot return.
pub(super) struct Demand<'a> {
    pub(super) program: &'a barb::Program,
    pub(super) facts: &'a barb::Facts,
    pub(super) routines: &'a Routines,
    pub(super) reached: Vec<bool>,
    waiting: Vec<barb::FnId>,
    /// Parameters whose values survive into the machine calling convention.
    pub(super) takes: Vec<Vec<bool>>,
    // Every lowered introduction must demand its type first. Undemanded is
    // distinct from erased, so a missed visit cannot silently discard a value.
    pub(super) carries: Vec<Storage>,
    /// Every flat product's leaf classes, one run per product type.
    pub(super) leaves: Vec<Class>,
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
            leaves: SEQUENCE_LEAVES.to_vec(),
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

    /// A flat product parameter is one machine parameter per leaf. Each is
    /// named for the field it is held in where a definition named one, so a
    /// target can supply the entry's by name, and otherwise for the
    /// parameter and its place.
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

    /// What each argument a call to something outside hands over, after
    /// erasure.
    ///
    /// What a byte string becomes is read off the routine's contract rather
    /// than off the type, because the same run of bytes is a managed value
    /// where a program holds one and an address and a length where
    /// something outside reads one.
    /// What one carried argument is, for saying so where a routine reads
    /// something else. A managed value is the only thing a byte string can
    /// be, so it is named as one here.
    fn carried_sentence(&self, carried: &[(&barb::TypeId, &barb::Bounds)]) -> String {
        if carried.is_empty() {
            return "nothing".to_owned();
        }
        carried
            .iter()
            .map(
                |(ty, bounds)| match self.carries[ty.index()].representation(**bounds) {
                    Some(Carried::One(Class::Cell)) => {
                        describe_host_arguments(&[HostArgument::Bytes])
                    }
                    Some(Carried::One(class)) => {
                        describe_host_arguments(&[HostArgument::Value(class)])
                    }
                    Some(Carried::Flat(_)) if self.carries[ty.index()] == Storage::Seq => {
                        describe_host_arguments(&[HostArgument::Bytes])
                    }
                    Some(Carried::Flat(_)) => "a product".to_owned(),
                    None => unreachable!("a passed argument must have a representation"),
                },
            )
            .collect::<Vec<_>>()
            .join(" and ")
    }

    /// The parameters of a declaration a routine reads: past the authority
    /// it is asked with, and carrying something.
    fn read_by(
        &self,
        id: barb::FnId,
        required: &Routine,
    ) -> Result<Vec<(&barb::TypeId, &barb::Bounds)>, String> {
        let call = authority(required);
        if self.program.params(id).len() < call {
            return Err(format!(
                "`{}` is asked with authority, and a declaration of it takes none",
                required.name
            ));
        }
        Ok(self
            .program
            .params(id)
            .iter()
            .zip(self.facts.parameter_bounds(id))
            .skip(call)
            .filter(|(ty, _)| self.carries[ty.index()] != Storage::Erased)
            .collect())
    }

    pub(super) fn host_arguments(
        &self,
        id: barb::FnId,
        required: &Routine,
    ) -> Result<Vec<HostArgument>, String> {
        let name = required.name.as_str();
        let carried = self.read_by(id, required)?;
        // What is handed over is converted to what the routine reads, so
        // what has to agree is how many of them: a value of a type carrying
        // nothing is not handed over at all, and then there is no value
        // where one is read. An argument is counted once here even where a
        // machine reads it as two, which a byte string is.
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
            .map(|((ty, bounds), takes)| match takes {
                Parameter::StaticBytes | Parameter::Bytes | Parameter::Address => {
                    // The primitive reads the bytes where they lie, so each
                    // must be held in one byte.
                    let one_byte = |ty| {
                        byte_element(self.program, self.facts, &self.carries, ty)
                            .width()
                            .is_some_and(|bits| (1..=8).contains(&bits))
                    };
                    if byte_shaped(self.program, *ty) && one_byte(*ty) {
                        Ok(HostArgument::Bytes)
                    } else {
                        Err(format!(
                            "`{name}` reads a byte string, and `{}` is not one",
                            self.program.name(self.program.type_(*ty).name)
                        ))
                    }
                }
                Parameter::Scalar(_) => match self.carries[ty.index()].representation(*bounds) {
                    Some(Carried::One(class)) => Ok(HostArgument::Value(class)),
                    _ => Err(format!(
                        "`{name}` reads {}, and `{}` is a product",
                        describe_parameters(std::slice::from_ref(takes)),
                        self.program.name(self.program.type_(*ty).name)
                    )),
                },
            })
            .collect()
    }

    /// One diagnostic name per handed argument, in the same order.
    pub(super) fn host_parameter_names(&self, id: barb::FnId, required: &Routine) -> Vec<String> {
        self.program
            .parameter_names(id)
            .zip(self.program.params(id))
            .skip(authority(required))
            .filter(|(_, ty)| self.carries[ty.index()] != Storage::Erased)
            .map(|(name, _)| name.to_owned())
            .collect()
    }

    /// Erased and unused parameters take no machine slot; a flat product
    /// takes one per leaf.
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
        // Held as a cell until it is known to be held flat, which is also
        // what a cycle back to it through a sum reads meanwhile. A sum's
        // fields are read when it is lowered, not here, so that reading is
        // never kept.
        self.carries[ty.index()] = storage;
        if storage == Storage::Cell
            && let Some(product) = flattened(self.program, ty)
            && let Some(flat) = self.flatten(ty, product)?
        {
            self.carries[ty.index()] = flat;
            return Ok(());
        }
        if storage == Storage::Cell
            && let Some(sum) = summed(self.program, ty)
            && let Some(tagged) = self.tag(ty, sum)?
        {
            self.carries[ty.index()] = tagged;
            return Ok(());
        }
        if matches!(storage, Storage::Cell | Storage::Seq) {
            return self.type_fields(ty);
        }
        Ok(())
    }

    /// How a product is held once its fields are demanded: flat where its
    /// leaves fit, erased where there are none, and `None` to keep it a
    /// cell. A wrapper around a product is held as that product, with the
    /// same run of leaves, so the two are never told apart.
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

    /// How a sum is held once its fields are demanded: as its tag and slots
    /// for numbers and up to one buffer per arm, and `None` to keep it a
    /// cell. A wrapper around a sum is held as that sum.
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
        let mut scalars: Vec<Class> = Vec::new();
        let mut naturals = 0;
        let mut buffers = 0;
        for &ctor in &ctors {
            let (mut scalar, mut natural, mut buffer) = (0, 0, 0);
            for at in 0..self.program.fields(ctor).len() {
                let Some(carried) =
                    field_carried(self.program, self.facts, &self.carries, ctor, at)
                else {
                    continue;
                };
                for &class in classes(&self.leaves, &carried) {
                    match class {
                        Class::Natural => natural += 1,
                        Class::Bounded(_) | Class::Word => {
                            match scalars.get_mut(scalar) {
                                Some(slot) => *slot = crate::ir::arithmetic::widest(*slot, class),
                                None => scalars.push(class),
                            }
                            scalar += 1;
                        }
                        Class::Buffer => buffer += 1,
                        // Neither class has a safe inactive value.
                        Class::Cell | Class::Address => return Ok(None),
                    }
                }
            }
            naturals = usize::max(naturals, natural);
            buffers = usize::max(buffers, buffer);
        }
        if buffers > 1 || 1 + scalars.len() + naturals + buffers > FLAT_LEAVES {
            return Ok(None);
        }
        let most = u64::try_from(ctors.len() - 1).expect("a sane constructor count");
        let mut leaves = vec![Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(most),
        })];
        leaves.extend(scalars);
        leaves.extend(std::iter::repeat_n(Class::Natural, naturals));
        leaves.extend(std::iter::repeat_n(Class::Buffer, buffers));
        Ok(Some(Storage::Tagged(append_range(
            &mut self.leaves,
            &leaves,
        ))))
    }

    /// Demand every field of every constructor, as a cell's.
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

    /// Mark parameters read on paths that can actually execute.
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

    /// Whether this body can return, matching `Lowering::body`.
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
                    // Visit every reachable arm, even after one can return.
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

/// Shared by demand discovery, answer analysis, and emission: types in an
/// impossible arm do not need storage any more than its calls need code.
pub(super) fn reachable(
    program: &barb::Program,
    arms: barb::Range,
    bounds: barb::Bounds,
) -> impl Iterator<Item = barb::Arm> + '_ {
    program.arms(arms).iter().copied().filter(move |arm| {
        match barb::type_shape(program, program.ctor(arm.ctor).owner) {
            // A number's bounds are what it counts to, and a sequence's how
            // many elements it holds: nought is the empty arm's alone.
            barb::TypeShape::Natural { empty, .. } | barb::TypeShape::Sequence { empty, .. }
                if arm.ctor == empty =>
            {
                bounds.low == 0
            }
            barb::TypeShape::Natural { .. } | barb::TypeShape::Sequence { .. } => {
                bounds.high != Some(0)
            }
            // What the tier above found a value's constructor can be, the
            // same for a sum whose constructors carry something as for one
            // whose do not: an arm for one it cannot be is never taken, and
            // what that arm would work out, nothing there knows.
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

/// The class a type's values take. Numbers and tags are decided so far.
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
                // A number takes a place. How wide is not a question about the
                // type -- every natural has the same type and they are not all
                // the same size -- so it is asked of each value.
                return Ok(Storage::Scalar);
            }
            // A sequence is a buffer and how many of its elements it holds.
            barb::TypeShape::Sequence { .. } => return Ok(Storage::Seq),
            barb::TypeShape::Spine { .. }
            | barb::TypeShape::Product { .. }
            | barb::TypeShape::Sum => {
                return Ok(Storage::Cell);
            }
        }
    }
    Err(format!("`{name}` has a cyclic transparent representation"))
}

/// The product a type is held flat as, if it is one: read through wrappers,
/// and refused where the product reaches itself through products alone,
/// which no value does in a total program and no finite run could hold.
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

/// The sum a type is held as a tagged union of, if it may be one: read
/// through wrappers, and refused where the sum reaches itself through the
/// types of its fields, which no run of slots bounds.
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

/// What field `at` of `ctor` is held as, where it carries anything.
///
/// A number is as wide as every value built into that field, which is all a
/// reader of it can know. A tag nothing bounds is a word.
pub(super) fn field_carried(
    program: &barb::Program,
    facts: &barb::Facts,
    carries: &[Storage],
    ctor: barb::CtorId,
    at: usize,
) -> Option<Carried> {
    let ty = program.fields(ctor)[at];
    let bounds = facts.field_bounds(program, ctor, at);
    match carries[ty.index()] {
        Storage::Cell => Some(Carried::One(Class::Cell)),
        Storage::Scalar if bounds.width().is_none() && tagged(program, ty) => {
            Some(Carried::One(Class::Word))
        }
        Storage::Scalar => Some(Carried::One(width(bounds))),
        Storage::Flat(run) | Storage::Tagged(run) => Some(Carried::Flat(run)),
        Storage::Seq => Some(Carried::Flat(sequence_run())),
        Storage::Erased => None,
        Storage::Undemanded => panic!("a bound field type must have been demanded"),
    }
}

/// Which parameters are read before any body is walked: every one of a
/// declaration something outside answers or an equation recognized as an
/// operation, but for the authority a routine is asked with, which is handed
/// over and not read.
fn read_before_walking(
    program: &barb::Program,
    facts: &barb::Facts,
    routines: &Routines,
) -> Vec<Vec<bool>> {
    program
        .function_ids()
        .zip(program.functions())
        .map(|(id, function)| {
            let mut takes = vec![
                function.body().is_none() || is_intrinsic(facts, routines, id);
                program.params(id).len()
            ];
            if let Some(first) = takes.first_mut()
                && requires_authority(program, routines, function)
            {
                *first = false;
            }
            takes
        })
        .collect()
}
