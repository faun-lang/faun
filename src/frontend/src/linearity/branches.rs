use super::{
    Apart, BranchFlow, BranchState, Connective, ExprKind, JoinKind, Leaving, Origin, Outcome,
    PartBinding, PathEnd, Pattern, Place, ResourceError, ScrutineeState, State, Type, TypeKind,
    Walk, Went, d, is_local, place, result_expr,
};

impl Walk<'_, '_> {
    /// Evaluates a condition and returns the state of each resource where it's
    /// true and where it's false.
    ///
    /// If a test such as `x is Ok(file)` succeeds, it moves the parts of `x`
    /// into the names it binds. The right side of `&` or `|` runs only if the
    /// left side doesn't decide the result.
    pub(super) fn condition(&mut self, condition: &d::Expr) -> Outcome {
        match &condition.kind {
            ExprKind::Is(value, rows) => self.test(value, rows),
            ExprKind::Connective(Connective::And, left, right) => self.both(condition, left, right),
            ExprKind::Connective(Connective::Or, left, right) => {
                self.either(condition, left, right)
            }
            _ => {
                self.lend(condition);
                Outcome::alike(self.states())
            }
        }
    }

    pub(super) fn both(&mut self, condition: &d::Expr, left: &d::Expr, right: &d::Expr) -> Outcome {
        let left = self.condition(left);
        self.set(&left.on_true);
        let right = self.condition(right);
        // If the right side is false, no code sees the names that the left
        // side's tests bound, so what those tests destructured is whole again.
        //
        // This is sound because only an effect can close a resource, and
        // `faun_syntax` rejects a call of an effect on the right of `&` or `|`.
        let through = left.apart.undone(right.fails);
        let fails = self.met(condition, self.extended(left.fails), &through);
        Outcome {
            on_true: right.on_true,
            fails,
            apart: left.apart.and(right.apart),
        }
    }

    pub(super) fn either(
        &mut self,
        condition: &d::Expr,
        left: &d::Expr,
        right: &d::Expr,
    ) -> Outcome {
        let left = self.condition(left);
        self.set(&left.fails);
        let right = self.condition(right);
        let mut on_true = self.met(condition, self.extended(left.on_true), &right.on_true);
        // A name that both sides bind is one local afterwards. It has the
        // resources that either side's test bound to it.
        for left in &left.apart.bound {
            if let Some(right) = right
                .apart
                .bound
                .iter()
                .find(|right| right.local == left.local)
            {
                let lefts = self.leaves(left.slot);
                let rights = self.leaves(right.slot);
                for (from_left, from_right) in lefts.into_iter().zip(rights) {
                    let origins = self.slots[from_left].origins.clone();
                    self.slots[from_right].origins.extend(origins);
                    on_true[from_left] = State::Empty;
                }
            }
        }
        Outcome {
            on_true,
            fails: right.fails,
            apart: left.apart.and(right.apart),
        }
    }

    /// Checks `value is pattern`. Each row is one choice of the pattern's
    /// alternatives.
    ///
    /// If the test succeeds and the pattern names a part with a resource, the
    /// value is destructured. If it fails, the value stays as it was. Either
    /// way, a value that the test shows to have no resource becomes empty.
    pub(super) fn test(&mut self, value: &d::Expr, rows: &[d::GuardedPattern]) -> Outcome {
        let whole = self.subject(value);
        for guard in rows.iter().filter_map(|row| row.guard.as_ref()) {
            self.lend(guard);
        }
        let mut fails = self.states();
        let Some(whole) = whole else {
            return Outcome::alike(fails);
        };
        self.empty_if_unmatched(&mut fails, whole, unguarded(rows), value.ty);
        let patterns: Vec<&Pattern> = rows.iter().map(|row| &row.pattern).collect();
        let apart = self.matched(whole, value, &patterns);
        Outcome {
            on_true: self.states(),
            fails: self.extended(fails),
            apart,
        }
    }

    /// Marks the slots of `whole`, which has the type `ty`, as empty in
    /// `states` if `patterns` match every value that contains a resource. Does
    /// nothing unless all of these slots are available.
    fn empty_if_unmatched<'p>(
        &self,
        states: &mut [State],
        whole: usize,
        patterns: impl Iterator<Item = &'p Pattern>,
        ty: Type,
    ) {
        let leaves = self.leaves(whole);
        if leaves.iter().all(|leaf| states[*leaf] == State::Available)
            && !self.facts.unmatched_carries(patterns, ty)
        {
            for leaf in leaves {
                states[leaf] = State::Empty;
            }
        }
    }

    /// Returns the slot of the value that a test or a match inspects, if it
    /// contains a resource. A local has a slot already, and any other value
    /// gets a new one.
    pub(super) fn subject(&mut self, value: &d::Expr) -> Option<usize> {
        if !self.facts.carries(value.ty) {
            self.lend(value);
            return None;
        }
        if is_local(value) {
            self.look(value);
            return self.local(value);
        }
        let origins = self.value(value);
        self.track_temporary(origins)
    }

    /// Matches the value in the slot `whole` against alternative patterns.
    ///
    /// If one of them names a part with a resource, the value is consumed and
    /// its parts move into the names. Otherwise the value stays whole, and
    /// becomes empty if no pattern matches a value with a resource.
    pub(super) fn matched(
        &mut self,
        whole: usize,
        value: &d::Expr,
        patterns: &[&Pattern],
    ) -> Apart {
        let ty = &value.ty;
        let start = self.slots.len();
        let mut took = Vec::new();
        let leaves = self.leaves(whole);
        if leaves
            .iter()
            .all(|leaf| self.slots[*leaf].state == State::Available)
        {
            if let Some(pattern) = patterns.iter().find(|p| self.names_resource(p, *ty)) {
                for leaf in leaves {
                    took.push(ScrutineeState {
                        slot: leaf,
                        state: State::Available,
                    });
                    self.slots[leaf].state = State::Gone(place(value));
                }
                self.went.insert(place(value), Went::Pattern);
                let origins = self.slots[whole].origins.clone();
                self.bind(pattern, *ty, &origins);
            } else if !patterns.iter().any(|p| self.facts.matched_carries(p, *ty)) {
                for leaf in leaves {
                    self.slots[leaf].state = State::Empty;
                }
            }
        }
        let bound = self
            .locals
            .iter()
            .filter(|(_, slot)| **slot >= start)
            .map(|(&local, &slot)| PartBinding { local, slot })
            .collect();
        Apart {
            took,
            parts: (start..self.slots.len()).collect(),
            bound,
        }
    }

    /// Returns whether `pattern` binds a name to a part that contains a
    /// resource, in a value of type `ty`.
    pub(super) fn names_resource(&self, pattern: &Pattern, ty: Type) -> bool {
        match pattern {
            Pattern::Bind(_) => self.facts.carries(ty),
            Pattern::As(_, pattern) => self.facts.carries(ty) || self.names_resource(pattern, ty),
            Pattern::Constructor(..) if self.facts.is_resource(ty) => false,
            Pattern::Record(patterns) => {
                let TypeKind::Record(fields) = ty.kind() else {
                    return false;
                };
                patterns.iter().any(|(name, pattern)| {
                    fields
                        .iter()
                        .find(|(each, _)| each == name)
                        .is_some_and(|(_, field)| self.names_resource(pattern, *field))
                })
            }
            _ => self
                .facts
                .parts(pattern, ty)
                .iter()
                .any(|part| self.names_resource(part.pattern, part.ty)),
        }
    }

    pub(super) fn states(&self) -> Vec<State> {
        self.slots.iter().map(|slot| slot.state).collect()
    }

    /// Sets the states of the slots that existed when `states` was taken. Later
    /// slots keep theirs.
    pub(super) fn set(&mut self, states: &[State]) {
        for (slot, state) in self.slots.iter_mut().zip(states) {
            slot.state = *state;
        }
    }

    /// Extends `states` to the slots added since it was taken, which are empty
    /// in it.
    pub(super) fn extended(&self, mut states: Vec<State>) -> Vec<State> {
        states.resize(self.slots.len(), State::Empty);
        states
    }

    /// Joins two paths through a condition. A resource that one path consumes
    /// must be consumed on the other too.
    pub(super) fn met(
        &mut self,
        condition: &d::Expr,
        one: Vec<State>,
        other: &[State],
    ) -> Vec<State> {
        self.set(other);
        self.agreed(condition, one);
        self.states()
    }

    /// Checks an `if` and returns the resources in its result. A resource that
    /// one branch consumes must be consumed by the other too, because the code
    /// after the `if` needs to know whether it's still there.
    pub(super) fn branches(
        &mut self,
        expr: &d::Expr,
        condition: &d::Expr,
        yes: &d::Expr,
        no: &d::Expr,
    ) -> Vec<Origin> {
        let outcome = self.condition(condition);
        let outer = std::mem::take(&mut self.flow);
        self.set(&outcome.on_true);
        let mut returned = self.value(yes);
        self.check_diverging_branch(expr, yes);
        let yes_left = std::mem::take(&mut self.flow);
        let taken = self.restored(&outcome.fails);
        returned.extend(self.value(no));
        self.check_diverging_branch(expr, no);
        let no_left = std::mem::take(&mut self.flow);
        self.joined(
            expr,
            vec![BranchState {
                slots: taken,
                flow: yes_left,
            }],
            no_left,
        );
        self.flow = if yes_left == BranchFlow::Exits && no_left == BranchFlow::Exits {
            BranchFlow::Exits
        } else {
            outer
        };
        returned
    }

    /// Ends the path of a branch that never returns, such as one that calls
    /// `host.exit!`. Any resource it created must be consumed by then. It
    /// doesn't have to agree with the branches that return.
    ///
    /// If every branch has the type `[]`, the `if` has it too. The branches
    /// must then agree like any others, and the function ends after them.
    pub(super) fn check_diverging_branch(&mut self, join: &d::Expr, branch: &d::Expr) {
        let empty = Type::empty();
        if self.flow == BranchFlow::Exits || branch.ty != empty || join.ty == empty {
            return;
        }
        self.end(
            &[],
            PathEnd {
                site: place(result_expr(branch)),
                kind: Leaving::Ending,
            },
        );
        self.flow = BranchFlow::Exits;
    }

    /// Joins the paths after a choice. `others` has the states after the
    /// earlier branches, and the current states are those after the last one.
    ///
    /// The branches that continue must agree, and those that exit are ignored.
    pub(super) fn joined(&mut self, expr: &d::Expr, others: Vec<BranchState>, last: BranchFlow) {
        let mut flow = last;
        for BranchState { slots, flow: other } in others {
            if other == BranchFlow::Exits {
                continue;
            }
            if flow == BranchFlow::Exits {
                self.set(&slots);
                flow = BranchFlow::Continues;
                continue;
            }
            self.agreed(expr, slots);
        }
    }

    /// Checks an `is` with arms and returns the resources in its result. Each
    /// arm starts with the states from before the `is`, and the arms that
    /// continue must consume the same resources.
    ///
    /// An arm gets only the values that the unguarded arms before it don't
    /// match. If those arms match every value that contains a resource, the
    /// value has none here.
    pub(super) fn arms(&mut self, expr: &d::Expr, value: &d::Expr, arms: &[d::Arm]) -> Vec<Origin> {
        let whole = self.subject(value);
        let before = self.states();
        let outer = std::mem::take(&mut self.flow);
        let mut returned = Vec::new();
        let mut taken = Vec::new();
        let mut flow = BranchFlow::Continues;
        for (at, arm) in arms.iter().enumerate() {
            if at > 0 {
                taken.push(BranchState {
                    slots: self.restored(&before),
                    flow,
                });
            }
            // An arm with several rows repeats its guard in each row, after the
            // tests of that row's literals. All rows bind the same names, so
            // their guards destructure the same values. Check the first guard
            // as a condition, and only lend to the others.
            for guard in arm.rows.iter().skip(1).filter_map(|row| row.guard.as_ref()) {
                self.lend(guard);
            }
            if let Some(whole) = whole {
                let patterns: Vec<&Pattern> = arm.rows.iter().map(|row| &row.pattern).collect();
                let earlier = unguarded(arms[..at].iter().flat_map(|arm| &arm.rows));
                let mut reached = self.states();
                self.empty_if_unmatched(&mut reached, whole, earlier, value.ty);
                self.set(&reached);
                self.matched(whole, value, &patterns);
            }
            if let Some(d::GuardedPattern {
                guard: Some(guard), ..
            }) = arm.rows.first()
            {
                self.guarded(guard);
            }
            returned.extend(self.value(&arm.body));
            self.check_diverging_branch(expr, &arm.body);
            flow = std::mem::take(&mut self.flow);
        }
        let all_exit = flow == BranchFlow::Exits
            && taken.iter().all(|branch| branch.flow == BranchFlow::Exits);
        self.joined(expr, taken, flow);
        self.flow = if all_exit { BranchFlow::Exits } else { outer };
        returned
    }

    /// Returns the current states, and resets the slots to `before` for the
    /// next branch. Slots that the last branch added become empty.
    pub(super) fn restored(&mut self, before: &[State]) -> Vec<State> {
        let taken = self.states();
        for (at, slot) in self.slots.iter_mut().enumerate() {
            slot.state = before.get(at).copied().unwrap_or(State::Empty);
        }
        taken
    }

    /// Combines the states `taken` after one branch with the current states,
    /// which are those after another. Reports a resource that only one of them
    /// consumed.
    pub(super) fn agreed(&mut self, expr: &d::Expr, taken: Vec<State>) {
        for (at, yes) in taken.into_iter().enumerate() {
            self.slots[at].state = match (yes, self.slots[at].state) {
                (State::Empty, other) | (other, State::Empty) => other,
                (State::Available, State::Gone(gone)) | (State::Gone(gone), State::Available) => {
                    let error = self.one_branch(expr, at, gone);
                    self.report(gone, error);
                    State::Gone(gone)
                }
                (State::Gone(gone), _) | (_, State::Gone(gone)) => State::Gone(gone),
                // A branch that calls the function being settled agrees with
                // whatever the others do. Left unknown, the function's
                // callers would never learn that it lends.
                (State::Available, _) | (_, State::Available) => State::Available,
                (State::Unknown, State::Unknown) => State::Unknown,
            };
        }
    }

    /// Returns the error for a resource that is consumed at `gone` on only one
    /// path through `expr`.
    pub(super) fn one_branch(&self, expr: &d::Expr, slot: usize, gone: Place) -> ResourceError {
        let kind = match expr.kind {
            ExprKind::Match(..) => JoinKind::Arms,
            ExprKind::Connective(..) => JoinKind::Condition,
            _ => JoinKind::Branches,
        };
        ResourceError::UnevenBranches {
            resource: self.facts.called(self.resource_of(slot)),
            join: place(expr),
            kind,
            by: self.gone_by(gone),
        }
    }
}

/// The patterns of the rows that no guard can decline.
fn unguarded<'r>(
    rows: impl IntoIterator<Item = &'r d::GuardedPattern>,
) -> impl Iterator<Item = &'r Pattern> {
    let certain = rows.into_iter().filter(|row| row.guard.is_none());
    certain.map(|row| &row.pattern)
}
