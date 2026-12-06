use super::{
    Consumption, Contract, Created, Creation, DroppedResource, ExprKind, FunctionKey, Leaving,
    Origin, Path, PathEnd, Place, ResourceError, ResourceSlot, SiteLabel, State, Walk, WalkContext,
    creation_label, d, is_local, place,
};

impl Walk<'_, '_> {
    /// The values of `exprs`, each taken, those that are locals last.
    pub(super) fn values<'e>(
        &mut self,
        exprs: impl Iterator<Item = &'e d::Expr> + Clone,
    ) -> Vec<Origin> {
        let mut origins = Vec::new();
        for expr in exprs.clone().filter(|expr| !is_local(expr)) {
            origins.extend(self.value(expr));
        }
        for expr in exprs.filter(|expr| is_local(expr)) {
            origins.extend(self.take(expr));
        }
        origins
    }

    /// A call: each argument lent or taken as the callee does, and what it
    /// answers made here, where it holds a resource.
    pub(super) fn call(
        &mut self,
        expr: &d::Expr,
        callee: &FunctionKey,
        arguments: &[d::Expr],
    ) -> Vec<Origin> {
        let contracts = self
            .facts
            .functions
            .get(callee)
            .map(|&at| self.known[at].clone())
            .unwrap_or_default();
        let contract = |at: usize| contracts.get(at).copied().unwrap_or(Contract::Lent);
        // What each argument evaluates first, then what looks at a local,
        // then what takes one: all of it happens before the call does.
        self.evaluate_arguments(arguments, contract);
        for (at, argument) in arguments.iter().enumerate() {
            if is_local(argument) && contract(at) != Contract::Taken {
                self.look(argument);
            }
        }
        self.consume_local_arguments(arguments, contract);
        if self.facts.carries(expr.ty) {
            let created = Created {
                resource: self.facts.resource_in(expr.ty),
                by: Creation::Call(callee.name),
            };
            vec![Origin::Created(place(expr), created)]
        } else {
            Vec::new()
        }
    }

    /// Every argument but a local, evaluated and lent or taken.
    pub(super) fn evaluate_arguments(
        &mut self,
        arguments: &[d::Expr],
        contract: impl Fn(usize) -> Contract,
    ) {
        for (at, argument) in arguments.iter().enumerate() {
            if is_local(argument) {
                continue;
            }
            match contract(at) {
                Contract::Lent => self.lend(argument),
                // A callee that takes it on only some ways is rejected where
                // it is written; here it is taken, so the caller is not
                // rejected for that too.
                Contract::Taken | Contract::Disagrees => {
                    let origins = self.value(argument);
                    self.consume(&origins, place(argument));
                }
                Contract::Unknown => {
                    let origins = self.value(argument);
                    self.mark_unknown(&origins);
                }
            }
        }
    }

    /// Every local argument holding a resource, taken where the callee
    /// takes it.
    pub(super) fn consume_local_arguments(
        &mut self,
        arguments: &[d::Expr],
        contract: impl Fn(usize) -> Contract,
    ) {
        for (at, argument) in arguments.iter().enumerate() {
            if !is_local(argument) || !self.facts.carries(argument.ty) {
                continue;
            }
            match contract(at) {
                Contract::Lent => {}
                Contract::Taken | Contract::Disagrees => {
                    let origins = self.take(argument);
                    self.consume(&origins, place(argument));
                }
                Contract::Unknown => {
                    if let Some(slot) = self.local(argument) {
                        for leaf in self.leaves(slot) {
                            self.slots[leaf].state = State::Unknown;
                        }
                    }
                }
            }
        }
    }

    /// Resources `origins` names, consumed by what `at` asks: taken from
    /// whatever held them. A guard may only look.
    pub(super) fn consume(&mut self, origins: &[Origin], at: Place) {
        if origins.is_empty() {
            return;
        }
        if self.context == WalkContext::Guard {
            self.errors.push(ResourceError {
                at: Some(at),
                message: "a guard cannot consume a resource".to_owned(),
                label: "consumed here".to_owned(),
                also: None,
                help: Some("consume it in the clause's body".to_owned()),
            });
        }
        self.slots.push(ResourceSlot {
            origins: origins.to_vec(),
            state: State::Gone(at),
        });
    }

    /// Resources passed to a function nothing is known of yet.
    pub(super) fn mark_unknown(&mut self, origins: &[Origin]) {
        if !origins.is_empty() {
            self.slots.push(ResourceSlot {
                origins: origins.to_vec(),
                state: State::Unknown,
            });
        }
    }

    /// Look at what `expr` is without taking it: what it evaluates that
    /// holds a resource, nobody holds afterwards.
    pub(super) fn lend(&mut self, expr: &d::Expr) {
        if is_local(expr) {
            self.look(expr);
        } else {
            let origins = self.value(expr);
            self.track_unconsumed(&origins);
        }
    }

    /// A local looked at, which must still be held.
    pub(super) fn look(&mut self, expr: &d::Expr) {
        let Some(slot) = self.local(expr) else {
            return;
        };
        let gone = self
            .leaves(slot)
            .into_iter()
            .find_map(|leaf| match self.slots[leaf].state {
                State::Gone(gone) => Some(gone),
                _ => None,
            });
        if let Some(gone) = gone {
            let error = self.used_twice(expr, gone);
            self.errors.push(error);
        }
    }

    /// A local taken whole: what it held, which it holds no longer.
    pub(super) fn take(&mut self, expr: &d::Expr) -> Vec<Origin> {
        let Some(slot) = self.local(expr) else {
            return Vec::new();
        };
        let mut origins = Vec::new();
        let mut used_twice = None;
        for leaf in self.leaves(slot) {
            match self.slots[leaf].state {
                State::Available => {
                    self.slots[leaf].state = State::Gone(place(expr));
                    for origin in &self.slots[leaf].origins {
                        if !origins.contains(origin) {
                            origins.push(*origin);
                        }
                    }
                }
                State::Gone(gone) => {
                    used_twice.get_or_insert(gone);
                }
                State::Unknown | State::Empty => {}
            }
        }
        if let Some(gone) = used_twice {
            let error = self.used_twice(expr, gone);
            self.errors.push(error);
        }
        origins
    }

    /// A resource used again at `expr`, which was consumed at `gone`.
    pub(super) fn used_twice(&self, expr: &d::Expr, gone: Place) -> ResourceError {
        let resource = self
            .facts
            .called(self.facts.resource_in(expr.ty), "resource");
        let partly = self
            .local(expr)
            .is_some_and(|slot| self.fields.contains_key(&slot));
        let message = if self.destructured.contains(&gone) {
            format!("this {resource} is used whole after a pattern destructured it")
        } else if partly {
            format!("this value is used whole after a {resource} inside it was consumed")
        } else {
            format!("this {resource} is used after it was consumed")
        };
        ResourceError {
            at: Some(place(expr)),
            message,
            label: "used again here".to_owned(),
            also: Some(SiteLabel {
                site: gone,
                text: self.gone_label(gone),
            }),
            help: None,
        }
    }

    /// What happened where something held went: consumed, or destructured
    /// by a test, its parts held by the names it bound.
    pub(super) fn gone_label(&self, gone: Place) -> String {
        if self.destructured.contains(&gone) {
            "destructured here".to_owned()
        } else {
            "consumed here".to_owned()
        }
    }

    /// Which held thing a name, or a field read off one, is, where it holds
    /// any.
    pub(super) fn local(&self, expr: &d::Expr) -> Option<usize> {
        match &expr.kind {
            ExprKind::Local(local) => self.locals.get(local).copied(),
            ExprKind::Project(receiver, field) if self.facts.carries(expr.ty) => {
                let whole = self.local(receiver)?;
                let Some(fields) = self.fields.get(&whole) else {
                    return Some(whole);
                };
                fields
                    .iter()
                    .find(|(each, _)| each == field)
                    .map(|(_, slot)| *slot)
            }
            _ => None,
        }
    }

    /// One way the function continues ends here, answering `returned`: what
    /// is still held is kept where it is a parameter's and dropped where
    /// it was made here.
    pub(super) fn end(&mut self, returned: &[Origin], end: PathEnd) {
        let mut path = Path {
            end,
            taken: Vec::new(),
            kept: Vec::new(),
            partly: self.partly_consumed(),
        };
        for origin in returned {
            if let Origin::Parameter(parameter) = origin {
                path.taken.push(Consumption {
                    parameter: *parameter,
                    site: end.site,
                });
            }
        }
        let mut dropped = Vec::new();
        for slot in &self.slots {
            for origin in &slot.origins {
                match (slot.state, origin) {
                    (State::Available, Origin::Parameter(parameter)) => path.kept.push(*parameter),
                    (State::Available, Origin::Created(place, created)) => {
                        dropped.push(DroppedResource {
                            site: *place,
                            resource: *created,
                        });
                    }
                    (State::Gone(gone), Origin::Parameter(parameter)) => {
                        path.taken.push(Consumption {
                            parameter: *parameter,
                            site: gone,
                        });
                    }
                    (State::Gone(_) | State::Unknown | State::Empty, _) => {}
                }
            }
        }
        for created in dropped {
            self.errors.push(self.dropped(created, end));
        }
        self.paths.push(path);
    }

    /// The parameters a record of which is held in part: a field holding a
    /// resource consumed, and another still held.
    pub(super) fn partly_consumed(&self) -> Vec<usize> {
        let mut partly = Vec::new();
        for record in self.fields.keys() {
            let states: Vec<State> = self
                .leaves(*record)
                .into_iter()
                .map(|leaf| self.slots[leaf].state)
                .collect();
            let gone = states.iter().any(|state| matches!(state, State::Gone(_)));
            if gone && states.contains(&State::Available) {
                for origin in &self.slots[*record].origins {
                    if let Origin::Parameter(parameter) = origin {
                        partly.push(*parameter);
                    }
                }
            }
        }
        partly
    }

    /// A resource made at `created` that nothing consumes before `end`.
    pub(super) fn dropped(
        &self,
        DroppedResource {
            site: at,
            resource: created,
        }: DroppedResource,
        PathEnd {
            site: end,
            kind: leaving,
        }: PathEnd,
    ) -> ResourceError {
        let name = self.facts.name(self.function);
        let resource = self.facts.called(created.resource, "resource");
        let what = self.described(created);
        let (still, help) = match leaving {
            Leaving::PropagateError => (
                "not consumed before this `?` returns early".to_owned(),
                "consume it before using `?`: bind the step's result, consume the resource, \
                 then apply `?` to the result",
            ),
            Leaving::Return => (
                format!("not consumed before `{name}` returns"),
                "consume it, as `close!` does, or return it",
            ),
            Leaving::Ending => (
                "not consumed before this call, which never returns".to_owned(),
                "consume it first, as `close!` does",
            ),
        };
        ResourceError {
            at: Some(at),
            message: format!("`{name}` does not consume or return {what} on every path"),
            label: creation_label(created, &resource),
            also: (end != at).then_some(SiteLabel {
                site: end,
                text: still,
            }),
            help: Some(help.to_owned()),
        }
    }

    /// Which resource `created` is, in words.
    pub(super) fn described(&self, created: Created) -> String {
        let resource = self.facts.called(created.resource, "resource");
        match created.by {
            Creation::Built => format!("the {resource} built here"),
            Creation::Call(by) => format!("the {resource} from `{}`", self.facts.spelled(by)),
        }
    }
}
