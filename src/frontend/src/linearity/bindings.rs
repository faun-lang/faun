use super::{
    BranchFlow, Closable, Contract, Created, ExprKind, Facts, HashMap, HashSet, Leaving, Origin,
    PathEnd, Pattern, Place, ResourceError, ResourceSlot, State, Symbol, Type, TypeKind, Walk,
    WalkContext, d, is_local, place, result_expr,
};

impl<'f, 'a> Walk<'f, 'a> {
    pub(super) fn new(
        facts: &'f Facts<'a>,
        known: &'f [Vec<Contract>],
        function: usize,
        parameters_site: Place,
    ) -> Self {
        Self {
            facts,
            known,
            function,
            slots: Vec::new(),
            locals: HashMap::default(),
            paths: Vec::new(),
            errors: Vec::new(),
            context: WalkContext::Body,
            parameters_site,
            flow: BranchFlow::Continues,
            went: HashMap::default(),
            closable: HashMap::default(),
            settled: HashSet::default(),
            parted: HashSet::default(),
            taken_by_lambda: HashMap::default(),
            fields: HashMap::default(),
        }
    }

    /// Checks a clause: its patterns, then its guard, then its body. A
    /// parameter has no resource here if the `earlier` clauses match every
    /// value that contains one.
    pub(super) fn clause(
        &mut self,
        clause: &d::Clause,
        earlier: &[d::Clause],
        parameters: &[Type],
    ) {
        for (parameter, (pattern, ty)) in clause.patterns.iter().zip(parameters).enumerate() {
            if self.facts.carries(*ty)
                && self
                    .facts
                    .passed_over_carries(earlier, parameters, parameter)
            {
                self.bind(pattern, *ty, &[Origin::Parameter(parameter)]);
            }
        }
        if let Some(guard) = &clause.guard {
            self.guarded(guard);
        }
        self.body(&clause.body);
    }

    /// Evaluates a guard, which can inspect and destructure a value but not
    /// consume it. The code after the guard runs only if it is true.
    pub(super) fn guarded(&mut self, guard: &d::Expr) {
        self.context = WalkContext::Guard;
        let outcome = self.condition(guard);
        self.context = WalkContext::Body;
        self.set(&outcome.on_true);
    }

    pub(super) fn body(&mut self, body: &d::Body) {
        let returned = self.block(body);
        self.end(
            &returned,
            PathEnd {
                site: place(result_expr(&body.result)),
                kind: Leaving::Return,
            },
        );
    }

    /// Gives each name in `pattern` a slot for the resources in `origins`.
    ///
    /// A part without a name gets a slot too. At the end of the path, the
    /// caller still owns that part if it came from a parameter, and it's an
    /// error if it was created here. Only the package that declares a resource
    /// can match its constructor, and doing so doesn't consume it.
    pub(super) fn bind(&mut self, pattern: &Pattern, ty: Type, origins: &[Origin]) {
        if origins.is_empty() || !self.facts.carries(ty) {
            return;
        }
        match pattern {
            Pattern::Bind(local) => {
                let slot = self.named(origins, ty);
                if self.facts.closing(ty).is_some() {
                    self.closable.insert(slot, Closable { local: *local, ty });
                }
                self.locals.insert(*local, slot);
            }
            // The name and the parts inside it would own the same resource
            // twice.
            Pattern::As(_, pattern) => {
                let error = ResourceError::NamedWhole {
                    resource: self.facts.called(self.facts.resource_in(ty)),
                };
                self.report(self.parameters_site, error);
                self.bind(pattern, ty, origins);
            }
            Pattern::Constructor(_, _) if self.facts.is_resource(ty) => {
                self.track_unconsumed(origins);
            }
            Pattern::Wild => self.track_unconsumed(origins),
            Pattern::Record(patterns) => {
                if let TypeKind::Record(fields) = ty.kind() {
                    self.bind_record(patterns, fields, origins);
                }
            }
            _ => {
                for part in self.facts.parts(pattern, ty) {
                    self.bind(part.pattern, part.ty, origins);
                }
            }
        }
    }

    /// Binds the fields that a record pattern names. If it leaves out a field
    /// with a resource, the resource gets a slot without a name.
    pub(super) fn bind_record(
        &mut self,
        patterns: &[(Symbol, Pattern)],
        fields: &[(Symbol, Type)],
        origins: &[Origin],
    ) {
        for (name, pattern) in patterns {
            if let Some((_, field)) = fields.iter().find(|(each, _)| each == name) {
                self.bind(pattern, *field, origins);
            }
        }
        let named = |each: &Symbol| patterns.iter().any(|(name, _)| name == each);
        if fields
            .iter()
            .any(|(name, field)| !named(name) && self.facts.carries(*field))
        {
            self.track_unconsumed(origins);
        }
    }

    /// Adds a slot for a named value of type `ty`, and returns it. If the value
    /// is a record, each field that contains a resource gets its own slot, so
    /// that it can be consumed separately.
    pub(super) fn named(&mut self, origins: &[Origin], ty: Type) -> usize {
        self.named_within(origins, ty, &mut Vec::new())
    }

    /// Does the work of [`Self::named`]. `within` has the types of the records
    /// around this one. No value is a record that directly contains itself, so
    /// a type that repeats gets a single slot.
    pub(super) fn named_within(
        &mut self,
        origins: &[Origin],
        ty: Type,
        within: &mut Vec<Type>,
    ) -> usize {
        self.slots.push(ResourceSlot {
            origins: origins.to_vec(),
            state: State::Available,
        });
        let slot = self.slots.len() - 1;
        if within.contains(&ty) {
            return slot;
        }
        let Some(fields) = self.facts.record_fields(ty) else {
            return slot;
        };
        let fields: Vec<(Symbol, Type)> = fields
            .iter()
            .copied()
            .filter(|(_, field)| self.facts.carries(*field))
            .collect();
        if fields.is_empty() {
            return slot;
        }
        self.slots[slot].state = State::Empty;
        within.push(ty);
        let parts = fields
            .into_iter()
            .map(|(name, field)| (name, self.named_within(origins, field, within)))
            .collect();
        within.pop();
        self.fields.insert(slot, parts);
        slot
    }

    /// Returns the slots that own the resources in `slot`. For a record whose
    /// fields have their own slots, these are the slots of the fields.
    pub(super) fn leaves(&self, slot: usize) -> Vec<usize> {
        self.fields.get(&slot).map_or_else(
            || vec![slot],
            |fields| {
                fields
                    .iter()
                    .flat_map(|(_, field)| self.leaves(*field))
                    .collect()
            },
        )
    }

    /// Adds a slot for resources that no name refers to. At the end of the
    /// path, the caller keeps those of a parameter, and those created here are
    /// reported as never closed.
    pub(super) fn track_unconsumed(&mut self, origins: &[Origin]) {
        if !origins.is_empty() {
            self.slots.push(ResourceSlot {
                origins: origins.to_vec(),
                state: State::Available,
            });
        }
    }

    /// Evaluates `expr` and returns the resources in its value, which now
    /// belong to the code that receives it.
    ///
    /// In `f(file, file.size())`, the local `file` is consumed after the other
    /// argument is evaluated, so that argument can still read it.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each kind of expression, each saying what it is worth"
    )]
    pub(super) fn value(&mut self, expr: &d::Expr) -> Vec<Origin> {
        match &expr.kind {
            ExprKind::Function(_, never)
            | ExprKind::ConstructorFunction(_, never)
            | ExprKind::Invoke(.., never)
            | ExprKind::Lambda(.., never) => never.absurd(),
            ExprKind::Local(_) => self.take(expr),
            ExprKind::Natural(_) | ExprKind::Bytes(_) => Vec::new(),
            ExprKind::List(elements, rest) => {
                let mut origins = self.values(elements.iter().chain(rest.as_deref()));
                if self.facts.is_resource(expr.ty) {
                    let created = Created {
                        resource: self.facts.resource_in(expr.ty),
                    };
                    origins.push(Origin::Created(place(expr), created));
                }
                origins
            }
            ExprKind::Construct(_, fields) | ExprKind::Tuple(fields) => {
                let mut origins = self.values(fields.iter());
                if self.facts.is_resource(expr.ty) {
                    let created = Created {
                        resource: self.facts.resource_in(expr.ty),
                    };
                    origins.push(Origin::Created(place(expr), created));
                }
                origins
            }
            ExprKind::Record(fields) => self.values(fields.iter().map(|(_, field)| field)),
            ExprKind::Update(base, fields) => self.update(base, fields),
            // Reading a field without a resource doesn't consume the record.
            ExprKind::Project(receiver, _) if !self.facts.carries(expr.ty) => {
                if !is_local(receiver) {
                    self.lend(receiver);
                }
                Vec::new()
            }
            ExprKind::Project(..) if is_local(expr) => self.take(expr),
            // The receiver has no name, so nothing can consume the resources in
            // its other fields.
            ExprKind::Project(receiver, field) => {
                let origins = self.value(receiver);
                if self.facts.others_carry(receiver.ty, *field) {
                    self.track_unconsumed(&origins);
                }
                origins
            }
            ExprKind::Widen(receiver) => self.value(receiver),
            ExprKind::DirectCall(callee, arguments) => self.call(expr, callee, arguments),
            // The code after this can't use the names that a test in it binds,
            // so both sides are only lent.
            ExprKind::Connective(_, left, right) => {
                self.lend(left);
                self.lend(right);
                Vec::new()
            }
            // A `return` ends the path as the end of the body does, and no code
            // runs after it.
            ExprKind::Return(returned) => {
                let origins = self.value(returned);
                self.end(
                    &origins,
                    PathEnd {
                        site: place(expr),
                        kind: Leaving::Return,
                    },
                );
                self.flow = BranchFlow::Exits;
                Vec::new()
            }
            ExprKind::Try(tried) => {
                let origins = self.value(tried);
                self.end(
                    &origins,
                    PathEnd {
                        site: place(expr),
                        kind: Leaving::PropagateError,
                    },
                );
                origins
            }
            ExprKind::If(condition, yes, no) => self.branches(expr, condition, yes, no),
            // Nothing can use the names that this test binds, so it only
            // inspects the value.
            ExprKind::Is(value, rows) => {
                self.subject(value);
                for guard in rows.iter().filter_map(|row| row.guard.as_ref()) {
                    self.lend(guard);
                }
                Vec::new()
            }
            ExprKind::Match(value, arms) => self.arms(expr, value, arms),
            ExprKind::Block(block) => self.block(block),
        }
    }

    pub(super) fn block(&mut self, block: &d::Body) -> Vec<Origin> {
        for binding in &block.bindings {
            if let Pattern::Bind(local) = &binding.pattern
                && let Some(slot) = self.built(&binding.value)
            {
                self.locals.insert(*local, slot);
                continue;
            }
            let origins = self.value(&binding.value);
            self.bind(&binding.pattern, binding.value.ty, &origins);
        }
        self.value(&block.result)
    }

    /// Gives each field of a record literal its own slot if the field contains
    /// a resource, and returns the record's slot. Returns `None` if `expr`
    /// isn't a record with such a field.
    pub(super) fn built(&mut self, expr: &d::Expr) -> Option<usize> {
        let ExprKind::Record(fields) = &expr.kind else {
            return None;
        };
        if !fields.iter().any(|(_, field)| self.facts.carries(field.ty)) {
            return None;
        }
        let mut parts = Vec::new();
        let mut origins: Vec<Origin> = Vec::new();
        for (name, field) in fields {
            if !self.facts.carries(field.ty) {
                let created = self.value(field);
                self.track_unconsumed(&created);
                continue;
            }
            let slot = self.built(field).unwrap_or_else(|| {
                let created = self.value(field);
                self.named(&created, field.ty)
            });
            for origin in &self.slots[slot].origins {
                if !origins.contains(origin) {
                    origins.push(*origin);
                }
            }
            parts.push((*name, slot));
        }
        self.slots.push(ResourceSlot {
            origins,
            state: State::Empty,
        });
        let slot = self.slots.len() - 1;
        self.fields.insert(slot, parts);
        Some(slot)
    }

    /// Adds a slot for a value without a name. Returns `None` if the value has
    /// no resources.
    pub(super) fn track_temporary(&mut self, origins: Vec<Origin>) -> Option<usize> {
        if origins.is_empty() {
            return None;
        }
        self.slots.push(ResourceSlot {
            origins,
            state: State::Available,
        });
        Some(self.slots.len() - 1)
    }

    /// Returns the type of the resource in `slot`, according to its origins.
    pub(super) fn resource_of(&self, slot: usize) -> Option<Symbol> {
        let origins = &self.slots[slot].origins;
        origins
            .iter()
            .find_map(|origin| self.resource_from(*origin))
    }

    pub(super) fn resource_from(&self, origin: Origin) -> Option<Symbol> {
        match origin {
            Origin::Created(_, created) => created.resource,
            Origin::Parameter(parameter) => self.facts.program.functions[self.function]
                .key
                .signature
                .parameters
                .get(parameter)
                .and_then(|ty| self.facts.resource_in(*ty)),
        }
    }
}
