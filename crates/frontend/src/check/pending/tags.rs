use super::{
    Advised, Bound, BoundMember, BoundSite, Checker, HashSet, Marks, ModuleSite, Pass, PassError,
    PendingTag, Reach, Reading, Symbol, TagResolution, Ty, View, counted, failure,
    format_type_pair,
};

impl Checker<'_> {
    /// What stays open on a component's generic variables after it is
    /// checked: each becomes a bound its definitions carry, and a call
    /// written through one is recorded as a call through a bound. The same
    /// member on the same variable twice is one bound, at one type.
    pub(in crate::check) fn inferred_bounds(
        &mut self,
        marks: Marks,
    ) -> Result<Vec<Bound>, PassError> {
        let mut bounds: Vec<Bound> = Vec::new();
        for index in marks.methods..self.pending_methods.len() {
            let pending = self.pending_methods[index].clone();
            if pending.resolved {
                continue;
            }
            let owner = self.infer.resolve(pending.receiver);
            let mut parameters = pending.arguments.clone();
            if pending.reach != Reach::Type {
                parameters.insert(0, owner);
            }
            let ty = Ty::function(parameters, pending.result);
            match bounds.iter().position(|bound| {
                bound.member == pending.name
                    && bound.associated == (pending.reach == Reach::Type)
                    && bound.bare == (pending.reach == Reach::Bare)
                    && self.infer.resolve(bound.owner) == owner
            }) {
                Some(at) => {
                    bounds[at].numeral = bounds[at].numeral.or(pending.numeral);
                    let existing = bounds[at].ty;
                    self.unify_at(pending.module, pending.span, &ty, &existing)?;
                }
                None => bounds.push(Bound {
                    owner,
                    member: pending.name,
                    ty,
                    associated: pending.reach == Reach::Type,
                    bare: pending.reach == Reach::Bare,
                    through: None,
                    numeral: pending.numeral,
                    origin: pending.origin.or(Some(ModuleSite {
                        module: pending.module,
                        span: pending.span,
                    })),
                }),
            }
            if let Some(site) = pending.site {
                self.bound_sites.push(BoundSite {
                    site,
                    binding: BoundMember {
                        owner,
                        member: pending.name,
                    },
                });
            }
            self.pending_methods[index].resolved = true;
        }
        Ok(bounds)
    }

    /// Settle methods, claimed words and the ways into joins together
    /// until none moves: a method's answer can decide a word's position or
    /// a way's type, and a word's reading a method's receiver.
    pub(in crate::check) fn settle(&mut self, marks: Marks) -> Result<(), PassError> {
        self.settle_by(marks, Pass::Waiting, &HashSet::default())
    }

    /// The same, as far as `pass` goes with a receiver not yet known, the
    /// `generic` variables being those a bound may hold.
    pub(in crate::check) fn settle_by(
        &mut self,
        marks: Marks,
        pass: Pass,
        generic: &HashSet<u32>,
    ) -> Result<(), PassError> {
        loop {
            self.settle_methods(marks.methods, pass, generic)?;
            let tags = self.settle_tags(marks.tags)?;
            let joins_changed =
                self.resolve_join_inputs(marks, crate::check::joins::JoinResolution::Known)?;
            if !tags && !joins_changed {
                return Ok(());
            }
        }
    }

    /// Give every pending word whose position has a type its reading there:
    /// a tag row takes the tag, anything else a declared constructor.
    /// Answers whether any did.
    pub(in crate::check) fn settle_tags(&mut self, start: usize) -> Result<bool, PassError> {
        let mut progress = self.settle_bare(TagResolution::Wait)?;
        for index in start..self.pending_tags.len() {
            if self.pending_tags[index].resolved {
                continue;
            }
            let pending = self.pending_tags[index].clone();
            match self.infer.resolve(pending.result).view() {
                View::Var(_) => continue,
                View::Variants(tags, _) => {
                    let fields = pending.fields.clone().unwrap_or_default();
                    // Where the row already holds the tag, each field flows
                    // into what the row says it holds.
                    let fields = match tags
                        .iter()
                        .find(|(label, _)| *label == pending.dual.spelling)
                    {
                        Some((_, expected_type)) if expected_type.len() == fields.len() => {
                            for (at, (field, expected_type)) in
                                fields.iter().zip(expected_type.iter()).enumerate()
                            {
                                self.field_flows(&pending, at, field, expected_type)?;
                            }
                            expected_type.to_vec()
                        }
                        _ => fields,
                    };
                    let row = self.tag(pending.dual.spelling, fields);
                    self.unify_at(pending.module, pending.span, &row, &pending.result)?;
                    self.checked
                        .readings
                        .insert(pending.dual.site, Reading::Tag(pending.dual.spelling));
                }
                _ => self.settle_nominal(&pending)?,
            }
            self.pending_tags[index].resolved = true;
            progress = true;
        }
        Ok(progress)
    }

    /// Give each bare tag whose position has a type its reading there: a
    /// function's answer is the tag with the function's parameters as its
    /// fields, anything else the tag with none. Where nothing decided, and
    /// `default` says so, it is the tag with none.
    pub(super) fn settle_bare(&mut self, resolution: TagResolution) -> Result<bool, PassError> {
        let mut progress = false;
        for index in 0..self.pending_bare.len() {
            let pending = self.pending_bare[index].clone();
            if pending.resolved {
                continue;
            }
            let expected_type = match self.infer.resolve(pending.ty).view() {
                View::Var(_) if resolution == TagResolution::Wait => continue,
                View::Function(parameters, _) => {
                    let row = self.tag(pending.label, parameters.to_vec());
                    Ty::function(parameters.to_vec(), row)
                }
                _ => self.tag(pending.label, Vec::new()),
            };
            // The position wants its type; the tag is what is there.
            self.unify_at(pending.module, pending.span, &expected_type, &pending.ty)?;
            self.pending_bare[index].resolved = true;
            progress = true;
        }
        Ok(progress)
    }

    /// Read a pending word as the declared constructor its position
    /// demands: its only claimant, or the one whose type the position has.
    pub(in crate::check) fn settle_nominal(
        &mut self,
        pending: &PendingTag,
    ) -> Result<(), PassError> {
        let chosen = match pending.dual.candidates.as_slice() {
            [only] => *only,
            candidates => {
                let head = match self.infer.resolve(pending.result).view() {
                    View::Named(head, _) => Some(head),
                    View::Function(_, result) => match result.view() {
                        View::Named(head, _) => Some(head),
                        _ => None,
                    },
                    _ => None,
                };
                let Some(head) = head else {
                    return Err(self.ambiguous(pending));
                };
                *candidates
                    .iter()
                    .find(|candidate| self.constructor_owner(**candidate) == Some(head))
                    .ok_or_else(|| {
                        failure(
                            pending.module,
                            pending.span,
                            format!(
                                "type `{}` has no constructor `{}`",
                                self.symbols.spelling(head),
                                self.symbols.text(pending.dual.spelling)
                            ),
                        )
                    })?
            }
        };
        if let Some(home) = pending.dual.home
            && home != chosen
        {
            let owner = self
                .constructor_owner(home)
                .map_or("", |owner| self.symbols.spelling(owner));
            let other = self
                .constructor_owner(chosen)
                .map_or("", |owner| self.symbols.spelling(owner));
            let word = self.symbols.text(pending.dual.spelling);
            let message = format!("the bare `{word}` reads as `{owner}.{word}` here");
            return Err(failure(pending.module, pending.span, message)
                .note(format!(
                    "inside `{owner}`'s block, a bare constructor is `{owner}`'s own"
                ))
                .help(format!("write `{other}.{word}` for `{other}`'s")));
        }
        let scheme = self.constructors.get(&chosen).cloned().ok_or_else(|| {
            failure(
                pending.module,
                pending.span,
                "constructor has no declared type",
            )
        })?;
        let ty = self.infer.instantiate(&scheme);
        // Where the position already has a type, that the constructor
        // builds another is the whole of what is wrong.
        let builds = |checker: &mut Self, built: &Ty| {
            let expected_type = checker.infer.resolve(pending.result);
            checker.infer.unify(pending.result, built).map_err(|_| {
                let (expected_type, built) =
                    format_type_pair(expected_type, checker.infer.resolve(built), checker.symbols);
                failure(pending.module, pending.span, "mismatched types")
                    .expected_found(expected_type, built.clone())
                    .note(format!(
                        "`{}` builds `{built}`",
                        checker.symbols.text(pending.dual.spelling)
                    ))
            })
        };
        match &pending.fields {
            None => builds(self, &ty)?,
            Some(fields) => {
                let (parameters, result) = match ty.view() {
                    View::Function(parameters, result) => (parameters, result),
                    _ => (&[][..], ty),
                };
                if parameters.len() != fields.len() {
                    return Err(failure(
                        pending.module,
                        pending.span,
                        format!(
                            "constructor `{}` takes {}, but is given {}",
                            self.symbols.text(pending.dual.spelling),
                            counted(parameters.len(), "field"),
                            fields.len()
                        ),
                    ));
                }
                builds(self, &result)?;
                for (at, (field, parameter)) in fields.iter().zip(parameters.iter()).enumerate() {
                    self.field_flows(pending, at, field, parameter)?;
                }
            }
        }
        self.checked
            .readings
            .insert(pending.dual.site, Reading::Constructor(chosen));
        Ok(())
    }

    /// The type a declared constructor builds.
    pub(in crate::check) fn constructor_owner(&self, constructor: Symbol) -> Option<Symbol> {
        let scheme = self.constructors.get(&constructor)?;
        let result = match scheme.ty.view() {
            View::Function(_, result) => result,
            _ => scheme.ty,
        };
        match result.view() {
            View::Named(owner, _) => Some(owner),
            _ => None,
        }
    }

    /// The one honest ambiguity: several types claim the word, and nothing
    /// says which type its position has.
    pub(in crate::check) fn ambiguous(&self, pending: &PendingTag) -> PassError {
        let word = self.symbols.text(pending.dual.spelling);
        let readings: Vec<_> = pending
            .dual
            .candidates
            .iter()
            .filter_map(|candidate| self.constructor_owner(*candidate))
            .map(|owner| format!("`{}.{word}`", self.symbols.spelling(owner)))
            .collect();
        let message = format!("constructor `{word}` is ambiguous here");
        failure(pending.module, pending.span, message)
            .note(format!(
                "this reference is ambiguous between {}",
                readings.join(" and ")
            ))
            .help("qualify it, or let a signature decide")
    }
}
