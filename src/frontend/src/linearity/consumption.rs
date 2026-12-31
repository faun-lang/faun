use super::{
    Consumption, Contract, Created, DroppedResource, ExprKind, Extent, Found, FunctionKey, GoneBy,
    Instance, LambdaParameter, Leaving, Origin, Path, PathEnd, Place, ResourceError, ResourceSlot,
    State, Symbol, Walk, WalkContext, Went, d, first_taken, is_local, place,
};
use crate::specialize::TypeKind;

impl Walk<'_, '_> {
    /// Takes the values of `exprs` and returns the resources they hold. The
    /// locals are taken last.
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

    /// Walks a call. Each argument is lent or taken, as the callee's contract
    /// says. If the result holds a resource, the call counts as creating it.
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
            .map(|&at| self.known[at].as_slice())
            .unwrap_or_default();
        let contract = |at: usize| contracts.get(at).copied().unwrap_or(Contract::Lent);
        // The arguments that aren't locals are evaluated first. The locals that
        // are lent are checked after the others are taken, because the callee
        // could use one resource through both, after closing it.
        self.evaluate_arguments(callee, arguments, contract);
        self.consume_local_arguments(callee, arguments, contract);
        for (at, argument) in arguments.iter().enumerate() {
            if is_local(argument) && contract(at) == Contract::Lent {
                self.look(argument);
            }
        }
        if let Instance::Lambda(_) = callee.instance
            && let Some(&lambda) = self.facts.functions.get(callee)
        {
            for (parameter, argument) in arguments.iter().enumerate() {
                if contract(parameter) == Contract::Taken {
                    let taker = LambdaParameter { lambda, parameter };
                    self.taken_by_lambda.insert(place(argument), taker);
                }
            }
        }
        if self.facts.carries(expr.ty) {
            let created = Created {
                resource: self.facts.resource_in(expr.ty),
            };
            vec![Origin::Created(place(expr), created)]
        } else {
            Vec::new()
        }
    }

    /// Evaluates the arguments that aren't locals, and lends or takes each.
    pub(super) fn evaluate_arguments(
        &mut self,
        callee: &FunctionKey,
        arguments: &[d::Expr],
        contract: impl Fn(usize) -> Contract,
    ) {
        for (at, argument) in arguments.iter().enumerate() {
            if is_local(argument) {
                continue;
            }
            match contract(at) {
                Contract::Lent => self.lend(argument),
                // The callee may take the argument on only some of its paths.
                // That is reported in the callee. Treat the argument as taken
                // here, so that the caller isn't reported for it too.
                Contract::Taken | Contract::Disagrees => {
                    let origins = self.value(argument);
                    self.consume(&origins, place(argument), callee);
                }
                Contract::Unknown => {
                    let origins = self.value(argument);
                    self.mark_unknown(&origins);
                }
            }
        }
    }

    /// Takes each local argument that holds a resource, if the callee takes it.
    pub(super) fn consume_local_arguments(
        &mut self,
        callee: &FunctionKey,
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
                    self.consume(&origins, place(argument), callee);
                }
                Contract::Unknown => {
                    self.look(argument);
                    if let Some(slot) = self.local(argument) {
                        for leaf in self.leaves(slot) {
                            self.slots[leaf].state = State::Unknown;
                        }
                    }
                }
            }
        }
    }

    /// Records that `callee` consumed the resources in `origins` at `at`. This
    /// is an error in a guard, which may only lend.
    fn consume(&mut self, origins: &[Origin], at: Place, callee: &FunctionKey) {
        let name = self.facts.spelled(callee.name);
        // Only for the words of an error: these read as the end of the resource.
        let last = name.rsplit('.').next().unwrap_or(name);
        let went = if matches!(last, "close!" | "release!" | "pack" | "wrap") {
            Went::Closing
        } else if matches!(callee.instance, Instance::Lambda(_)) {
            Went::Moving
        } else {
            Went::Passing(callee.name)
        };
        self.went.insert(at, went);
        if origins.is_empty() {
            return;
        }
        if self.context == WalkContext::Guard {
            let resource = origins
                .iter()
                .find_map(|origin| self.resource_from(*origin));
            let error = ResourceError::GoneInGuard {
                resource: self.facts.called(resource),
                callee: self.facts.owner_of(callee),
            };
            self.report(at, error);
        }
        self.slots.push(ResourceSlot {
            origins: origins.to_vec(),
            state: State::Gone(at),
        });
    }

    /// Records resources passed to a function whose contract isn't known yet.
    pub(super) fn mark_unknown(&mut self, origins: &[Origin]) {
        if !origins.is_empty() {
            self.slots.push(ResourceSlot {
                origins: origins.to_vec(),
                state: State::Unknown,
            });
        }
    }

    /// Evaluates `expr` without consuming its value. If `expr` isn't a local,
    /// no name holds its resources afterwards, so they still count as open.
    pub(super) fn lend(&mut self, expr: &d::Expr) {
        if is_local(expr) {
            self.look(expr);
        } else {
            let origins = self.value(expr);
            self.track_unconsumed(&origins);
        }
    }

    /// Reports an error if the local `expr` was already consumed.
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
            self.reject_second_use(expr, gone);
        }
    }

    /// Takes everything that the local `expr` holds, and returns the resources.
    pub(super) fn take(&mut self, expr: &d::Expr) -> Vec<Origin> {
        let Some(slot) = self.local(expr) else {
            return Vec::new();
        };
        let leaves = self.leaves(slot);
        self.take_leaves(expr, leaves)
    }

    /// Walks an update that copies `base` with new values for the fields in
    /// `replaced`. It takes only the other fields of `base`, so a resource in a
    /// replaced field must be consumed elsewhere.
    pub(super) fn update(&mut self, base: &d::Expr, replaced: &[(Symbol, d::Expr)]) -> Vec<Origin> {
        let is_replaced = |field: &Symbol| replaced.iter().any(|(name, _)| name == field);
        let mut origins = Vec::new();
        if !is_local(base) {
            let held = self.value(base);
            if self
                .facts
                .record_fields(base.ty)
                .into_iter()
                .flatten()
                .any(|(name, ty)| is_replaced(name) && self.facts.carries(*ty))
            {
                self.track_unconsumed(&held);
            }
            origins.extend(held);
        }
        origins.extend(self.values(replaced.iter().map(|(_, field)| field)));
        if is_local(base)
            && let Some(slot) = self.local(base)
        {
            let leaves = self.fields.get(&slot).map_or_else(
                || vec![slot],
                |fields| {
                    fields
                        .iter()
                        .filter(|(name, _)| !is_replaced(name))
                        .flat_map(|(_, field)| self.leaves(*field))
                        .collect()
                },
            );
            origins.extend(self.take_leaves(base, leaves));
        }
        origins
    }

    /// Takes the resources in the slots `leaves` of `expr`, and returns them.
    fn take_leaves(&mut self, expr: &d::Expr, leaves: Vec<usize>) -> Vec<Origin> {
        let mut origins = Vec::new();
        let mut used_twice = None;
        for leaf in leaves {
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
            self.reject_second_use(expr, gone);
        }
        origins
    }

    /// Reports that `expr` uses a resource that was already consumed at `gone`.
    fn reject_second_use(&mut self, expr: &d::Expr, gone: Place) {
        if let Some(consumed) = self.consumed_by_lambda(gone) {
            let error = ResourceError::GoneInLambda {
                resource: self.facts.called(self.facts.resource_in(expr.ty)),
                function: self.facts.name(self.function).to_owned(),
                by: self.facts.gone_by(consumed.by),
                again: place(expr),
            };
            self.report(consumed.site, error);
            return;
        }
        let resource = self.facts.resource_in(expr.ty);
        // An error about one of the host's own types doesn't mention parts,
        // because a program doesn't know what is inside them.
        let is_whole =
            matches!(expr.ty.kind(), TypeKind::Named(name, _) if Some(*name) == resource);
        let is_in_part = !is_whole
            && self
                .local(expr)
                .is_some_and(|slot| self.fields.contains_key(&slot));
        let error = ResourceError::UsedAgain {
            resource: self.facts.called(resource),
            gone,
            by: self.gone_by(gone),
            is_in_part,
            is_closed_twice: false,
        };
        self.report(place(expr), error);
    }

    /// Returns where a lambda consumed the argument that it was passed at
    /// `gone`.
    fn consumed_by_lambda(&self, gone: Place) -> Option<Consumption> {
        let LambdaParameter { lambda, parameter } = *self.taken_by_lambda.get(&gone)?;
        let (paths, _) = self.facts.paths(lambda, self.known);
        first_taken(&paths, parameter)
    }

    pub(super) fn gone_by(&self, gone: Place) -> GoneBy {
        self.facts.gone_by(self.went_at(gone))
    }

    fn went_at(&self, gone: Place) -> Went {
        self.went.get(&gone).copied().unwrap_or(Went::Moving)
    }

    pub(super) fn report(&mut self, at: Place, error: ResourceError) {
        self.errors.push(Found { at, error });
    }

    /// Returns the slot of a local, or of a field read from one, if it holds a
    /// resource.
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

    /// Ends a path that returns `result`. Any resource that is still held is
    /// kept if it came from a parameter, and dropped if it was created here.
    pub(super) fn end(&mut self, result: &[Origin], end: PathEnd) {
        let mut path = Path {
            end,
            taken: Vec::new(),
            kept: Vec::new(),
            partly: self.partly_consumed(),
        };
        // `?` returns only the error, so the resource in the value it was
        // applied to isn't returned.
        let (returned, by) = match end.kind {
            Leaving::PropagateError => (&[][..], Went::Moving),
            Leaving::Return | Leaving::Ending => (result, Went::Return),
        };
        for origin in result {
            if let Origin::Parameter(parameter) = origin {
                path.taken.push(Consumption {
                    parameter: *parameter,
                    site: end.site,
                    by,
                });
            }
        }
        let dropped = self.sort_slots(&mut path);
        self.settle_created(returned, &dropped);
        for created in dropped {
            let at = created.site;
            let error = self.dropped(&created, end);
            self.report(at, error);
        }
        self.paths.push(path);
    }

    /// Records in `path` what happened to each parameter's resources. Returns
    /// the resources created on the path that are still open.
    fn sort_slots(&self, path: &mut Path) -> Vec<DroppedResource> {
        let mut dropped = Vec::new();
        for (at, slot) in self.slots.iter().enumerate() {
            for origin in &slot.origins {
                match (slot.state, origin) {
                    (State::Available, Origin::Parameter(parameter)) => path.kept.push(*parameter),
                    (State::Available, Origin::Created(place, created)) => {
                        dropped.push(DroppedResource {
                            slot: at,
                            site: *place,
                            resource: *created,
                        });
                    }
                    (State::Gone(gone), Origin::Parameter(parameter)) => {
                        path.taken.push(Consumption {
                            parameter: *parameter,
                            site: gone,
                            by: self.went_at(gone),
                        });
                    }
                    (State::Gone(_) | State::Unknown | State::Empty, _) => {}
                }
            }
        }
        dropped
    }

    /// Records which resources created on this path were closed or returned. If
    /// another part of the same value was dropped, its site goes in `parted`.
    fn settle_created(&mut self, returned: &[Origin], dropped: &[DroppedResource]) {
        let gone = self.slots.iter().filter(|slot| match slot.state {
            State::Gone(gone) => self.went_at(gone).is_final(),
            _ => false,
        });
        let origins = gone.flat_map(|slot| &slot.origins).chain(returned);
        let settled: Vec<Place> = origins
            .filter_map(|origin| match origin {
                Origin::Created(place, _) => Some(*place),
                Origin::Parameter(_) => None,
            })
            .collect();
        for site in settled {
            if dropped.iter().any(|dropped| dropped.site == site) {
                self.parted.insert(site);
            } else {
                self.settled.insert(site);
            }
        }
    }

    /// Fills in the parts of each error that depend on the whole walk.
    pub(super) fn complete_errors(&mut self) {
        for found in &mut self.errors {
            if let ResourceError::UsedAgain {
                gone,
                is_closed_twice,
                ..
            } = &mut found.error
            {
                let is_closed = |site| self.went.get(site) == Some(&Went::Closing);
                *is_closed_twice = is_closed(gone) && is_closed(&found.at);
            }
            if let ResourceError::NeverClosed { extent, .. } = &mut found.error {
                *extent = if self.parted.contains(&found.at) {
                    Extent::PartOfValue
                } else if self.settled.contains(&found.at) {
                    Extent::SomePaths
                } else {
                    Extent::EveryPath
                };
            }
        }
    }

    /// Returns the parameters that hold a record of which one field was
    /// consumed and another is still held.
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

    /// Returns the error for a resource that nothing closes or returns before
    /// `end`.
    fn dropped(&self, dropped: &DroppedResource, end: PathEnd) -> ResourceError {
        let close = self
            .closable
            .get(&dropped.slot)
            .and_then(|closable| self.facts.close_call(self.function, closable));
        ResourceError::NeverClosed {
            function: self.facts.owner(self.function),
            resource: self.facts.called(dropped.resource.resource),
            extent: Extent::EveryPath,
            end,
            close,
        }
    }
}
