use super::{
    Apart, BranchFlow, BranchState, Connective, ExprKind, JoinKind, Leaving, Origin, Outcome,
    PartBinding, PathEnd, Pattern, Place, ResourceError, ScrutineeState, State, Type, TypeKind,
    Walk, Went, d, is_local, place, result_expr,
};

impl Walk<'_, '_> {
    /// A condition evaluated: what is held where it holds, which a test
    /// in it holding takes apart into the names it binds, and where it
    /// fails. Along `&` and `|` each side is a condition, the right worked
    /// out only where the left has not decided.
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

    /// `left & right`: the right evaluated where the left holds.
    pub(super) fn both(&mut self, condition: &d::Expr, left: &d::Expr, right: &d::Expr) -> Outcome {
        let left = self.condition(left);
        self.set(&left.on_true);
        let right = self.condition(right);
        // Where the right fails, the left's tests bound nothing anyone
        // sees: what they took apart is whole again, since a condition's
        // right side may use nothing up.
        let through = left.apart.undone(right.fails);
        let fails = self.met(condition, self.extended(left.fails), &through);
        Outcome {
            on_true: right.on_true,
            fails,
            apart: left.apart.and(right.apart),
        }
    }

    /// `left | right`: the right evaluated where the left fails.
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
        // A name both sides bind is one name past them, holding what
        // either side's test bound to it.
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

    /// A test, `value is pattern`, its rows each a choice of the pattern's
    /// alternatives. Where it holds, the value is destructured if the
    /// pattern names a part holding a resource; where it fails, it is as
    /// it was. Either way, a value the test shows to hold no resource holds
    /// none.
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

    /// Mark what `whole`, of type `ty`, holds as empty in `states`, if none
    /// of it is gone and `patterns` match every value that holds a resource.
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

    /// What a test or arms look at, held: the held thing a local names, or
    /// what the value evaluates, held by nothing named.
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

    /// The value held at `whole`, matched by one of `patterns`: taken
    /// apart, its parts held by the names one binds, where one names a part
    /// holding a resource, and otherwise left whole, holding none where no
    /// pattern matches a value holding one.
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

    /// Whether `pattern` binds a name to a part of a value of `ty` that
    /// holds a resource.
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

    /// The state of everything held.
    pub(super) fn states(&self) -> Vec<State> {
        self.slots.iter().map(|slot| slot.state).collect()
    }

    /// Everything held as `states` says, what came after them as it is.
    pub(super) fn set(&mut self, states: &[State]) {
        for (slot, state) in self.slots.iter_mut().zip(states) {
            slot.state = *state;
        }
    }

    /// `states`, with what was held since not there.
    pub(super) fn extended(&self, mut states: Vec<State>) -> Vec<State> {
        states.resize(self.slots.len(), State::Empty);
        states
    }

    /// Two ways a condition continues, met: what one consumed the other must
    /// have too.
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

    /// An `if`: its condition evaluated, its `then` walked from where it
    /// holds and its `else` from where it fails, and what either answers is
    /// what the `if` is worth. What one branch consumes the other must too,
    /// since after the `if` it is gone or held, not both.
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

    /// A branch of `join` whose type is `[]` where the join's is not: it
    /// never answers, so it is a way the function ends, as a `return` is.
    /// What it holds is held where it ends, and it has no say in what the
    /// branches that answer agree on. Where every branch is `[]`, they
    /// agree as any branches do, and the function ends after them.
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

    /// The branches walked, each what it left and whether it left the way
    /// it was on, met with the one walked last, whose states are the
    /// current ones: those that continued must agree, and one that left has
    /// no say.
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

    /// An `is` with arms: each arm walked from what was held before it, as
    /// an `if`'s branches are, its pattern taking the value apart as a
    /// test's does and its guard evaluated; every arm must consume what
    /// the others do. An arm after those that match every value holding a
    /// resource holds none.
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
            // Each row asks the arm's guard after its own literals', and the
            // rows bind the same names, so what the first's guard takes
            // apart every row's does: it is evaluated as a condition, and
            // the others looked at.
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

    /// How a branch walked since left everything, and what was held before
    /// it put back to what it was: what the branch held since is not there
    /// for the next one.
    pub(super) fn restored(&mut self, before: &[State]) -> Vec<State> {
        let taken = self.states();
        for (at, slot) in self.slots.iter_mut().enumerate() {
            slot.state = before.get(at).copied().unwrap_or(State::Empty);
        }
        taken
    }

    /// What one branch left, `taken`, agreed with what the one walked last
    /// left, rejecting what one consumed and the other did not.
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

    /// A resource held at `slot` consumed at `gone`, in one branch of the
    /// `if` at `expr` and not the other, or one arm and not another.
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
