//! Rewrites of matches. They keep the order of evaluation.

use crate::Operation::{Equals, LessThan};
use crate::rules::{self, Step::Done};
use crate::{Arm, Atom, Body, CtorId, Expr, ExprId, Local, Program, Range, walk};

use super::locals::Locals;
use super::{BinaryCall, MatchStep, Matching, Rewrite, Scope, rebuilt};

#[derive(Clone, Copy)]
pub(super) struct CascadedMatch {
    pub(super) scrutinee: Atom,
    pub(super) first: Range,
    pub(super) second: Range,
}

/// The test for equality in the arm that runs when `a < b` is false.
struct AskedEqual {
    call: BinaryCall,
    arms: Range,
    equal: Body,
    differ: Body,
}

struct Equality {
    yes: CtorId,
    no: CtorId,
}

impl Rewrite<'_> {
    fn match_rule(
        &mut self,
        scope: &mut Scope,
        locals: &mut Locals,
        site: &Matching,
    ) -> Option<MatchStep> {
        if let Some(step) = self.selected(scope, locals, site) {
            return Some(step);
        }
        if self.rules.evaluates()
            && let Some(step) = self.evaluated_match(scope, locals, site)
        {
            return Some(step);
        }
        if !matches!(self.rules, super::Rules::Recognition | super::Rules::Reread)
            && let Some(step) = self
                .composed(scope, site)
                .or_else(|| self.composed_within(scope, site))
        {
            return Some(step);
        }
        if self.rules.reads_through() {
            self.through_built(scope, locals, site)
        } else {
            None
        }
    }
}

/// The most leaves that a tree of matches on tags may have when it is composed
/// with another match.
const TAG_TREE_LEAVES: usize = 16;

/// The most expressions that reading through a built value may duplicate.
const COPIED: usize = 24;

/// The constructors that the arms of a match build for a later match on its
/// result.
#[derive(Default)]
struct Builds {
    reached: Vec<Build>,
    /// Whether the arms evaluate anything that isn't a constant before they
    /// build.
    evaluates: bool,
}

/// One constructor that the first match builds: the arm of the later match that
/// takes it, and the constructor of each of its fields if that is known.
struct Build {
    arm: Arm,
    fields: Vec<Option<CtorId>>,
}

/// A decision tree that tests tags and returns a tag.
#[derive(Clone)]
enum Tags {
    Leaf(CtorId),
    /// The tested local itself, used when each branch would return the tag it
    /// tested for.
    Same(Atom),
    Split(Atom, Vec<(CtorId, Self)>),
}

fn turned(map: &[(CtorId, CtorId)], tag: CtorId) -> Option<CtorId> {
    map.iter()
        .find(|&&(ctor, _)| ctor == tag)
        .map(|&(_, result)| result)
}

impl Tags {
    /// Returns the tree with each local replaced by its entry in `locals`.
    fn renamed(&self, locals: &Locals) -> Self {
        match self {
            Self::Leaf(tag) => Self::Leaf(*tag),
            Self::Same(atom) => Self::Same(locals.read(*atom)),
            Self::Split(on, branches) => Self::Split(
                locals.read(*on),
                branches
                    .iter()
                    .map(|(ctor, tree)| (*ctor, tree.renamed(locals)))
                    .collect(),
            ),
        }
    }

    /// Applies `to` to each leaf. Returns `None` if `to` does for any leaf.
    fn mapped(&self, to: &dyn Fn(CtorId) -> Option<CtorId>) -> Option<Self> {
        Some(match self {
            Self::Leaf(tag) => Self::Leaf(to(*tag)?),
            Self::Same(atom) => Self::Same(*atom),
            Self::Split(on, branches) => Self::Split(
                *on,
                branches
                    .iter()
                    .map(|(ctor, tree)| Some((*ctor, tree.mapped(to)?)))
                    .collect::<Option<_>>()?,
            ),
        })
    }

    /// Removes each test whose branches all return the same tag, or each return
    /// the tag that they tested for.
    fn collapsed(self) -> Self {
        let Self::Split(on, branches) = self else {
            return self;
        };
        let branches: Vec<_> = branches
            .into_iter()
            .map(|(ctor, tree)| (ctor, tree.collapsed()))
            .collect();
        let leaf = |tree: &Self| match tree {
            Self::Leaf(tag) => Some(*tag),
            _ => None,
        };
        let tags: Option<Vec<_>> = branches.iter().map(|(_, tree)| leaf(tree)).collect();
        if let Some(tags) = tags {
            if tags.iter().all(|&tag| tag == tags[0]) {
                return Self::Leaf(tags[0]);
            }
            if branches
                .iter()
                .all(|&(ctor, ref tree)| leaf(tree) == Some(ctor))
            {
                return Self::Same(on);
            }
        }
        Self::Split(on, branches)
    }
}

enum Matched {
    Rebuilt(Expr),
    /// The arms bind no fields and have the same body, which is this one.
    Same(Body),
    /// Each arm rebuilds the value that the match destructured.
    Scrutinee,
}

impl Rewrite<'_> {
    /// Finds a body that ends with a match on its last binding, which is itself
    /// a match whose arms all end by building a constructor. Nothing else may
    /// read that binding.
    ///
    /// Each constructor must go to a different arm of the last match, so that
    /// merging the two copies no arm. `level` is the level of the body's first
    /// binding.
    pub(super) fn cased(&self, body: Body, level: usize) -> Option<CascadedMatch> {
        let bindings = self.program.bindings(body.bindings);
        let &last = bindings.last()?;
        let result = level + bindings.len() - 1;
        let Expr::Match(Atom(on), second) = self.program.expr(body.tail) else {
            return None;
        };
        let Expr::Match(scrutinee, first) = self.program.expr(last) else {
            return None;
        };
        if on.index() != result {
            return None;
        }
        let mut taken = vec![false; self.program.arms(second).len()];
        for arm in self.program.arms(first) {
            let Expr::Con(ctor, _) = self.program.expr(arm.body.tail) else {
                return None;
            };
            let at = self
                .program
                .arms(second)
                .iter()
                .position(|arm| arm.ctor == ctor)?;
            if std::mem::replace(&mut taken[at], true) {
                return None;
            }
        }
        let read =
            self.program.arms(second).iter().any(|arm| {
                walk::reads(self.program, walk::within(self.program, arm.body), result) > 0
            });
        (!read).then_some(CascadedMatch {
            scrutinee,
            first,
            second,
        })
    }

    /// Writes the first match with each arm continued by the arm of the second
    /// that takes the constructor it built.
    pub(super) fn merged(
        &mut self,
        scrutinee: Atom,
        first: Range,
        second: Range,
        locals: &mut Locals,
        scope: &mut Scope,
    ) -> Atom {
        let scrutinee = locals.read(scrutinee);
        let second: Vec<_> = self.program.arms(second).to_vec();
        let mut found = vec![];
        for at in first.range() {
            let arm = self.program.terms.arm(at);
            let fields = self.program.fields(arm.ctor).len();
            let outer = locals.mark();
            locals.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            self.written.truncate(scope.level);
            let body = self.body_with(scope.level + fields, |rewrite, arm_scope| {
                for at in arm.body.bindings.range() {
                    let binding = rewrite.program.terms.binding(at);
                    let value = rewrite.expr(binding, locals, arm_scope);
                    locals.push(value);
                }
                let Expr::Con(ctor, built) = rewrite.program.expr(arm.body.tail) else {
                    unreachable!("every arm was seen to build a constructor");
                };
                let built = rewrite.args(built, locals);
                let next = second
                    .iter()
                    .find(|arm| arm.ctor == ctor)
                    .expect("every constructor built has an arm");
                // Nothing reads the result of the first match, so any atom can
                // fill its level.
                locals.restore(outer);
                locals.push(scrutinee);
                rewrite.arm_into(next.body, locals, built, arm_scope)
            });
            locals.restore(outer);
            found.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        self.written.truncate(scope.level);
        let arms = self.program.terms.store_arms(&found);
        self.push(Expr::Match(scrutinee, arms), scope)
    }

    /// Rewrites a match. Returns the expression to write in its place, or the
    /// local that already holds its result.
    pub(super) fn match_site(
        &mut self,
        id: ExprId,
        value: Atom,
        arms: Range,
        locals: &mut Locals,
        scope: &mut Scope,
    ) -> Result<Expr, Atom> {
        let scrutinee = locals.read(value);
        let site = Matching {
            id,
            scrutinee,
            arms,
        };
        if let Ok(result) = rules::rewrite(site, |s| self.match_rule(scope, locals, s)) {
            return Err(result);
        }
        match self.matching(value, arms, locals, scope) {
            Matched::Rebuilt(Expr::Match(on, arms)) => self
                .ordered_arms(on, arms, scope)
                .map_or(Ok(Expr::Match(on, arms)), Err),
            Matched::Rebuilt(value) => Ok(value),
            Matched::Same(body) => Err(self.spliced(body, scope)),
            Matched::Scrutinee => Err(scrutinee),
        }
    }

    /// Selects the arm of a match whose scrutinee was built by a known
    /// constructor or is a constant. The arm's fields become the atoms that the
    /// constructor was given, or constants.
    fn selected(
        &mut self,
        scope: &mut Scope,
        locals: &mut Locals,
        site: &Matching,
    ) -> Option<MatchStep> {
        let (ctor, fields) = match self.written_as(site.scrutinee)? {
            Expr::Con(ctor, fields) => (ctor, self.program.atoms(fields).to_vec()),
            // The reread pass opens a constant only inside an arm that it is
            // copying to where the constant was built.
            Expr::Static(_)
                if matches!(self.rules, super::Rules::Reread) && !self.reading_through =>
            {
                return None;
            }
            Expr::Static(value) => self.opened(value, scope)?,
            Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => return None,
        };
        let arm = *self
            .program
            .arms(site.arms)
            .iter()
            .find(|arm| arm.ctor == ctor)?;
        Some(Done(self.arm_into(arm.body, locals, fields, scope)))
    }

    /// Composes two matches that both only map tags to tags, such as a
    /// definition of `a < b` that matches on `compare(a, b)`.
    ///
    /// The result tests the comparison directly, so range analysis learns about
    /// `a` and `b` in the arms of a later branch. Only tags are copied. A test
    /// whose branches agree is dropped.
    fn composed(&mut self, scope: &mut Scope, site: &Matching) -> Option<MatchStep> {
        let inner = self.tag_tree(self.wrote(site.scrutinee)?, TAG_TREE_LEAVES)?;
        let outer = self.tag_map(site.arms)?;
        let mapped = inner.mapped(&|tag| turned(&outer, tag))?;
        Some(Done(self.emit_tags(mapped.collapsed(), scope)))
    }

    /// Like [`Self::composed`], for a scrutinee whose arms compute something
    /// before they return a tag. Comparing two numbers by destructuring them is
    /// an example.
    ///
    /// The scrutinee's match is written again, with each returned tag replaced
    /// by the result of this match. Cleanup removes the original, which nothing
    /// reads any more.
    ///
    /// Returns `None` if one of those arms has an effect, because cleanup keeps
    /// effects and this one would run twice.
    fn composed_within(&mut self, scope: &mut Scope, site: &Matching) -> Option<MatchStep> {
        let level = site.scrutinee.0.index();
        let Expr::Match(on, inner) = self.written_as(site.scrutinee)? else {
            return None;
        };
        let outer = self.tag_map(site.arms)?;
        let inner = self.program.arms(inner).to_vec();
        if !inner.iter().all(|arm| self.is_quiet_before_its_end(arm)) {
            return None;
        }
        let leaves = TAG_TREE_LEAVES / inner.len().max(1);
        let trees = inner
            .iter()
            .map(|arm| {
                let tree = self.tag_tree(arm.body.tail, leaves)?;
                tree.mapped(&|tag| turned(&outer, tag))
            })
            .collect::<Option<Vec<_>>>()?;
        let mut found = vec![];
        for (arm, tree) in inner.iter().zip(trees) {
            let fields = self.program.fields(arm.ctor).len();
            // The arm's locals from outside the inner match are unchanged, so
            // they map to themselves. They are the ones below that match's
            // level.
            let mut locals = Locals::themselves(level);
            locals.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            self.written.truncate(scope.level);
            let body = self.body_with(scope.level + fields, |rewrite, arm_scope| {
                for at in arm.body.bindings.range() {
                    let binding = rewrite.program.terms.binding(at);
                    let value = rewrite.expr(binding, &mut locals, arm_scope);
                    locals.push(value);
                }
                rewrite.emit_tags(tree.renamed(&locals).collapsed(), arm_scope)
            });
            found.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        self.written.truncate(scope.level);
        let arms = self.program.terms.store_arms(&found);
        Some(Done(self.push(Expr::Match(on, arms), scope)))
    }

    /// Reads through a match whose arms all build a constructor. Each of its
    /// arms continues with the arm of this match that takes the constructor.
    ///
    /// For example, `get(i).ok_or(fallback)` then reads the element or the
    /// fallback without building a `Result`.
    ///
    /// If the inner match evaluates anything, that work must be pure, and this
    /// match must be the only reader of the result. The work is then moved here
    /// and isn't repeated.
    ///
    /// An arm of this match that several constructors reach is copied to each.
    /// The copies may add at most [`COPIED`] expressions, and may not repeat a
    /// call of a definition with a body. A second call would keep the
    /// definition from being inlined. An arm is also not copied for a type that
    /// [`Self::free_to_build`] accepts.
    fn through_built(
        &mut self,
        scope: &mut Scope,
        locals: &mut Locals,
        site: &Matching,
    ) -> Option<MatchStep> {
        let level = site.scrutinee.0.index();
        let Expr::Match(on, inner) = self.written_as(site.scrutinee)? else {
            return None;
        };
        // Moving the match past a write to a list would keep a slice of that
        // list in use, and the write would then have to copy the buffer.
        if (level + 1..scope.level).any(|at| self.writes_sequence(Atom(Local::at(at)))) {
            return None;
        }
        let outer = self.program.arms(site.arms).to_vec();
        let sole = self.sole_readers.binary_search(&site.id).is_ok();
        let mut builds = Builds::default();
        for arm in self.program.arms(inner).to_vec() {
            let known = vec![None; self.program.fields(arm.ctor).len()];
            self.builds_into(arm.body, level, known, &outer, &mut builds)?;
        }
        if builds.evaluates && !sole {
            return None;
        }
        if outer
            .iter()
            .any(|arm| self.repeats_a_call(arm, &builds.reached))
        {
            return None;
        }
        let repeated = self.repeated(&builds.reached, locals.len());
        if repeated.len() > COPIED {
            return None;
        }
        if !repeated.is_empty() && self.free_to_build(&outer) {
            return None;
        }
        if repeated.iter().any(|&expr| self.calls_a_body(expr)) {
            return None;
        }
        // The arms' locals from outside the inner match are unchanged, so they
        // map to themselves. They are the ones below that match's level.
        let mut inner_locals = Locals::themselves(level);
        let answer = self.matched_into(on, inner, &mut inner_locals, &outer, locals, scope);
        Some(Done(answer))
    }

    /// Returns whether the type that `outer` matches costs nothing to build.
    /// This holds for a type of bare tags such as `Bool`, and for a single
    /// constructor with one field such as `U64`.
    ///
    /// A target can compute a `Bool` such as a range check with one test, and
    /// can choose between two wrapped values without a branch. Copying the arms
    /// would split that code.
    fn free_to_build(&self, outer: &[Arm]) -> bool {
        outer
            .iter()
            .all(|arm| self.program.fields(arm.ctor).is_empty())
            || matches!(outer, [arm] if self.program.fields(arm.ctor).len() == 1)
    }

    /// Returns whether `arm` is reached more than once and one of its own
    /// bindings calls a definition with a body. This is a cheap check that
    /// doesn't look into nested matches.
    fn repeats_a_call(&self, arm: &Arm, reached: &[Build]) -> bool {
        let bindings = self.program.bindings(arm.body.bindings);
        reached
            .iter()
            .filter(|build| build.arm == *arm)
            .nth(1)
            .is_some()
            && bindings.iter().any(|&expr| self.calls_a_body(expr))
    }

    /// Returns the expressions that would be duplicated by copying each arm in
    /// `reached` to the places that build for it. `level` is the level of an
    /// arm's first field.
    ///
    /// In a nested match on a field whose constructor is known, only the arm
    /// for that constructor is counted.
    fn repeated(&self, reached: &[Build], level: usize) -> Vec<ExprId> {
        let mut written = Vec::new();
        for build in reached {
            self.taken(build.arm.body, level, &build.fields, &mut written);
        }
        written.sort_unstable();
        let pairs = written.windows(2).filter(|pair| pair[0] == pair[1]);
        pairs.map(|pair| pair[0]).collect()
    }

    /// Adds to `written` the expressions of `body` that remain when the locals
    /// from `level` have the constructors in `fields`.
    fn taken(
        &self,
        body: Body,
        level: usize,
        fields: &[Option<CtorId>],
        written: &mut Vec<ExprId>,
    ) {
        let bindings = self.program.bindings(body.bindings);
        for &expr in bindings.iter().chain([&body.tail]) {
            written.push(expr);
            let Expr::Match(on, arms) = self.program.expr(expr) else {
                continue;
            };
            let built = on.0.index().checked_sub(level);
            let built = built.and_then(|at| fields.get(at).copied().flatten());
            for arm in self.program.arms(arms) {
                if built.is_none_or(|ctor| ctor == arm.ctor) {
                    self.taken(arm.body, level, fields, written);
                }
            }
        }
    }

    /// Returns whether `expr` calls a definition that has a body and isn't
    /// recognized. Barb has no local join points, so an arm reached from two
    /// places is copied, and its calls with it.
    fn calls_a_body(&self, expr: ExprId) -> bool {
        matches!(self.program.expr(expr), Expr::Call(callee, _)
            if self.program.function(callee).body().is_some()
                && !self.recognised.is_recognised(callee))
    }

    /// Adds to `builds` each constructor that `body` can end by building.
    /// Returns `None` if it can end in another way, if it evaluates something
    /// impure, or if `outer` has no arm for a constructor.
    ///
    /// `known` has the constructor of each local from `level` up to the body's
    /// first binding, if it is known.
    fn builds_into(
        &mut self,
        body: Body,
        level: usize,
        mut known: Vec<Option<CtorId>>,
        outer: &[Arm],
        builds: &mut Builds,
    ) -> Option<()> {
        for at in body.bindings.range() {
            let binding = self.program.terms.binding(at);
            if !self.nothing_built(binding) {
                if !self.quiet(binding) {
                    return None;
                }
                builds.evaluates = true;
            }
            known.push(match self.program.expr(binding) {
                Expr::Con(ctor, _) => Some(ctor),
                Expr::Static(value) => Some(self.program.constant(value).constructor()),
                _ => None,
            });
        }
        let (ctor, fields) = match self.program.expr(body.tail) {
            Expr::Con(ctor, fields) => {
                let built = |atom: &Atom| {
                    let at = atom.0.index().checked_sub(level)?;
                    known.get(at).copied().flatten()
                };
                (ctor, self.program.atoms(fields).iter().map(built).collect())
            }
            Expr::Static(value) => {
                let (ctor, fields) = self.known_fields(value)?;
                let built = |&field: &_| Some(self.program.constant(field).constructor());
                (ctor, fields.iter().map(built).collect())
            }
            Expr::Match(_, arms) => {
                for arm in self.program.arms(arms).to_vec() {
                    let mut known = known.clone();
                    known.resize(known.len() + self.program.fields(arm.ctor).len(), None);
                    self.builds_into(arm.body, level, known, outer, builds)?;
                }
                return Some(());
            }
            Expr::Atom(_) | Expr::Call(..) => return None,
        };
        let arm = *outer.iter().find(|arm| arm.ctor == ctor)?;
        builds.reached.push(Build { arm, fields });
        Some(())
    }

    /// Returns whether everything `arm` evaluates before its result has no effect.
    fn is_quiet_before_its_end(&self, arm: &Arm) -> bool {
        let bindings = self.program.bindings(arm.body.bindings);
        bindings.iter().all(|&binding| self.quiet(binding))
    }

    /// Returns whether evaluating `expr` has no observable effect.
    fn quiet(&self, expr: ExprId) -> bool {
        match self.program.expr(expr) {
            Expr::Atom(_) | Expr::Static(_) | Expr::Con(..) => true,
            Expr::Call(callee, _) => self.pure.contains(callee),
            Expr::Match(_, arms) => self.program.arms(arms).iter().all(|arm| {
                self.program
                    .bindings(arm.body.bindings)
                    .iter()
                    .chain(std::iter::once(&arm.body.tail))
                    .all(|&inner| self.quiet(inner))
            }),
        }
    }

    /// Writes the match of `arms` on `on`. Where an arm builds a constructor,
    /// it continues with the arm of `outer` that takes it.
    fn matched_into(
        &mut self,
        on: Atom,
        arms: Range,
        locals: &mut Locals,
        outer: &[Arm],
        site: &mut Locals,
        scope: &mut Scope,
    ) -> Atom {
        let mut found = vec![];
        for arm in self.program.arms(arms).to_vec() {
            let fields = self.program.fields(arm.ctor).len();
            let before = locals.mark();
            locals.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            self.written.truncate(scope.level);
            let body = self.body_with(scope.level + fields, |rewrite, arm_scope| {
                rewrite.built_into(arm.body, locals, outer, site, arm_scope)
            });
            locals.restore(before);
            found.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        self.written.truncate(scope.level);
        let arms = self.program.terms.store_arms(&found);
        self.push(Expr::Match(locals.read(on), arms), scope)
    }

    /// Writes `body`, and continues with the arm of `outer` that takes the
    /// constructor the body builds.
    fn built_into(
        &mut self,
        body: Body,
        locals: &mut Locals,
        outer: &[Arm],
        site: &mut Locals,
        scope: &mut Scope,
    ) -> Atom {
        for at in body.bindings.range() {
            let binding = self.program.terms.binding(at);
            let value = self.expr(binding, locals, scope);
            locals.push(value);
        }
        let (ctor, built) = match self.program.expr(body.tail) {
            Expr::Con(ctor, built) => (ctor, self.args(built, locals)),
            Expr::Static(value) => {
                let (ctor, fields) = self
                    .known_fields(value)
                    .expect("each known value was opened");
                let built = fields
                    .into_iter()
                    .map(|field| self.push(Expr::Static(field), scope))
                    .collect();
                (ctor, built)
            }
            Expr::Match(on, arms) => {
                return self.matched_into(on, arms, locals, outer, site, scope);
            }
            Expr::Atom(_) | Expr::Call(..) => unreachable!("every arm was seen to build"),
        };
        let next = outer
            .iter()
            .find(|arm| arm.ctor == ctor)
            .expect("every constructor built has an arm");
        let outer = std::mem::replace(&mut self.reading_through, true);
        let result = self.arm_into(next.body, site, built, scope);
        self.reading_through = outer;
        result
    }

    /// Returns whether `atom` is the result of a call that may update a list in
    /// place.
    fn writes_sequence(&self, atom: Atom) -> bool {
        use crate::SequenceOperation::{Append, Prepend, Replace, ReverseOnto};
        matches!(
            self.written_as(atom),
            Some(Expr::Call(called, _)) if matches!(
                self.recognised.sequence(called),
                Some(Append | Prepend | Replace | ReverseOnto)
            )
        )
    }

    fn nothing_built(&self, expr: ExprId) -> bool {
        nothing_built(self.program, expr)
    }

    /// Rewrites a match on `a < b` whose other arm tests `a == b`, if two of
    /// the three outcomes have the same body. One comparison is then enough.
    ///
    /// If less and equal agree, the match tests `b < a`. If less and greater
    /// agree, it tests `a == b`. [`Self::ordered`] does the same for arms that
    /// only return tags.
    fn ordered_arms(&mut self, on: Atom, arms: Range, scope: &mut Scope) -> Option<Atom> {
        if matches!(self.rules, super::Rules::Recognition | super::Rules::Reread) {
            return None;
        }
        let call = self.comparison(on)?;
        let LessThan { yes, no } = call.operation else {
            return None;
        };
        let [a, b] = call.operands;
        let found = self.program.arms(arms).to_vec();
        let arm = |ctor| Some(found.iter().find(|arm| arm.ctor == ctor)?.body);
        let (below, rest) = (arm(yes)?, arm(no)?);
        let level = scope.level;
        let asked = self.asked_equal(rest, [a, b], level)?;
        let (equal_body, differ_body) = (asked.equal, asked.differ);
        let program = &*self.program;
        let reads_answer = |body| walk::reads(program, walk::within(program, body), level) > 0;
        if walk::same_body_deeper(program, below, equal_body, level) && !reads_answer(differ_body) {
            let above = self.emit(call.callee, &[b, a], scope);
            let arms: Vec<_> = found
                .iter()
                .map(|arm| Arm {
                    ctor: arm.ctor,
                    body: if arm.ctor == yes {
                        differ_body
                    } else {
                        equal_body
                    },
                })
                .collect();
            let arms = self.program.terms.store_arms(&arms);
            return Some(self.push(Expr::Match(above, arms), scope));
        }
        if walk::same_body_deeper(program, below, differ_body, level) && !reads_answer(equal_body) {
            let equal = self.emit(asked.call.callee, &asked.call.operands, scope);
            return Some(self.push(Expr::Match(equal, asked.arms), scope));
        }
        None
    }

    /// Finds a test of whether `a` equals `b` that is the only binding of
    /// `body`, at `level`, and is matched on at once.
    fn asked_equal(&self, body: Body, [a, b]: [Atom; 2], level: usize) -> Option<AskedEqual> {
        let &[asked] = self.program.bindings(body.bindings) else {
            return None;
        };
        let Expr::Match(answer, arms) = self.program.expr(body.tail) else {
            return None;
        };
        let call = self.operation(self.program.expr(asked))?;
        let Equals { yes, no } = call.operation else {
            return None;
        };
        if answer.0.index() != level || (call.operands != [a, b] && call.operands != [b, a]) {
            return None;
        }
        let answers = self.program.arms(arms);
        let answer = |ctor| {
            answers
                .iter()
                .find(|arm| arm.ctor == ctor)
                .map(|arm| arm.body)
        };
        Some(AskedEqual {
            call,
            arms,
            equal: answer(yes)?,
            differ: answer(no)?,
        })
    }

    /// Tests `a < b` and then `a == b` with one comparison, if two of the three
    /// outcomes return the same tag. If less and equal agree, the comparison is
    /// `b < a`. If less and greater agree, it is `a == b`.
    fn ordered(&mut self, tags: Tags, scope: &mut Scope) -> Tags {
        let Tags::Split(on, ref branches) = tags else {
            return tags;
        };
        let Some(call) = self.comparison(on) else {
            return tags;
        };
        let LessThan { yes, no } = call.operation else {
            return tags;
        };
        let [a, b] = call.operands;
        let branch = |ctor| {
            branches
                .iter()
                .find(|&&(tag, _)| tag == ctor)
                .map(|(_, tree)| tree)
        };
        let (Some(Tags::Leaf(below)), Some(rest)) = (branch(yes), branch(no)) else {
            return tags;
        };
        let Some(equality) = self.equality(rest, a, b) else {
            return tags;
        };
        let below = *below;
        if below == equality.no {
            return rest.clone();
        }
        if below == equality.yes {
            let swapped = self.emit(call.callee, &[b, a], scope);
            // The arms must be in the order in which the type declares its
            // tags.
            let branches = branches
                .iter()
                .map(|&(tag, _)| {
                    (
                        tag,
                        Tags::Leaf(if tag == yes { equality.no } else { below }),
                    )
                })
                .collect();
            return Tags::Split(swapped, branches);
        }
        tags
    }

    /// If `tree` tests whether `a` equals `b`, returns the tags that it gives
    /// for equal and for not equal.
    fn equality(&self, tree: &Tags, a: Atom, b: Atom) -> Option<Equality> {
        let comparison = match *tree {
            Tags::Same(comparison) | Tags::Split(comparison, _) => comparison,
            Tags::Leaf(_) => return None,
        };
        let BinaryCall {
            operation: Equals { yes, no },
            operands: [x, y],
            ..
        } = self.comparison(comparison)?
        else {
            return None;
        };
        let answer = |ctor| match tree {
            Tags::Split(_, branches) => match branches.iter().find(|&&(tag, _)| tag == ctor)? {
                &(_, Tags::Leaf(answer)) => Some(answer),
                _ => None,
            },
            _ => Some(ctor),
        };
        ((x, y) == (a, b) || (x, y) == (b, a)).then_some(Equality {
            yes: answer(yes)?,
            no: answer(no)?,
        })
    }

    fn comparison(&self, atom: Atom) -> Option<BinaryCall> {
        self.operation(self.written_as(atom)?)
    }

    /// Returns the tag that each arm maps its constructor to, if every arm only
    /// returns a tag.
    fn tag_map(&self, arms: Range) -> Option<Vec<(CtorId, CtorId)>> {
        self.program
            .arms(arms)
            .iter()
            .map(|arm| {
                let tag = arm
                    .body
                    .bindings
                    .is_empty()
                    .then(|| self.tag(arm.body.tail))??;
                Some((arm.ctor, tag))
            })
            .collect()
    }

    fn tag(&self, expr: ExprId) -> Option<CtorId> {
        let ctor = match self.program.expr(expr) {
            Expr::Con(ctor, fields) if fields.is_empty() => ctor,
            Expr::Static(value) => self.program.constant(value).constructor(),
            _ => return None,
        };
        self.program.fields(ctor).is_empty().then_some(ctor)
    }

    /// Reads `expr` as a tree of tests on tags, if it has at most `leaves`
    /// leaves and evaluates nothing else.
    fn tag_tree(&self, expr: ExprId, leaves: usize) -> Option<Tags> {
        if let Some(tag) = self.tag(expr) {
            return Some(Tags::Leaf(tag));
        }
        let Expr::Match(on, arms) = self.program.expr(expr) else {
            return None;
        };
        let arms = self.program.arms(arms);
        if arms.len() > leaves {
            return None;
        }
        let branches = arms
            .iter()
            .map(|arm| {
                let bare = arm.body.bindings.is_empty() && self.program.fields(arm.ctor).is_empty();
                let tree = bare.then(|| self.tag_tree(arm.body.tail, leaves / arms.len()))??;
                Some((arm.ctor, tree))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Tags::Split(on, branches))
    }

    fn emit_tags(&mut self, tags: Tags, scope: &mut Scope) -> Atom {
        let tags = self.ordered(tags, scope);
        match tags {
            Tags::Leaf(tag) => self.push(Expr::Con(tag, Range::default()), scope),
            Tags::Same(atom) => atom,
            Tags::Split(on, branches) => {
                let arms: Vec<_> = branches
                    .into_iter()
                    .map(|(ctor, tree)| Arm {
                        ctor,
                        body: self.body_with(scope.level, |rewrite, inner| {
                            rewrite.emit_tags(tree, inner)
                        }),
                    })
                    .collect();
                self.written.truncate(scope.level);
                let arms = self.program.terms.store_arms(&arms);
                self.push(Expr::Match(on, arms), scope)
            }
        }
    }

    fn matching(
        &mut self,
        value: Atom,
        arms: Range,
        locals: &mut Locals,
        scope: &Scope,
    ) -> Matched {
        let mut found = vec![];
        let scrutinee = locals.read(value);
        for at in arms.range() {
            let arm = self.program.terms.arm(at);
            let fields = self.program.fields(arm.ctor).len();
            let shared = self.shared_fields(scrutinee, arm.ctor, fields);
            let taken: Vec<_> = (0..fields)
                .map(|at| shared[at].unwrap_or_else(|| Atom(Local::at(scope.level + at))))
                .collect();
            let outer = locals.mark();
            locals.extend(taken.iter().copied());
            // The bindings of the previous arm used the same levels as this
            // arm's fields, so forget what they were written as.
            self.written.truncate(scope.level);
            let body = self.known_as(scrutinee, arm.ctor, &taken, |rewrite| {
                rewrite.body(arm.body, locals, scope.level + fields)
            });
            locals.restore(outer);
            found.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        self.written.truncate(scope.level);
        if rebuilt(self.program, &found, scope.level) {
            return Matched::Scrutinee;
        }
        if let Some((first, rest)) = found.split_first()
            && self.program.fields(first.ctor).is_empty()
            && rest.iter().all(|arm| {
                self.program.fields(arm.ctor).is_empty()
                    && walk::same_body(self.program, first.body, arm.body)
            })
        {
            return Matched::Same(first.body);
        }
        let arms = self.program.terms.store_arms(&found);
        Matched::Rebuilt(Expr::Match(scrutinee, arms))
    }
}

impl Rewrite<'_> {
    /// Returns, for each field of `ctor`, the atom that the match which wrote
    /// `scrutinee` puts there in every arm. The atom must have been in scope
    /// before that match.
    ///
    /// If each arm rebuilds a record and passes a field through unchanged, the
    /// field can then be read as the original, so work on it before and after
    /// the match is seen to be the same. Arms that build another constructor
    /// are ignored.
    fn shared_fields(&self, scrutinee: Atom, ctor: CtorId, fields: usize) -> Vec<Option<Atom>> {
        let none = vec![None; fields];
        if fields == 0 || matches!(self.rules, super::Rules::Recognition | super::Rules::Reread) {
            return none;
        }
        let Some(written) = self.wrote(scrutinee) else {
            return none;
        };
        let Expr::Match(..) = self.program.expr(written) else {
            return none;
        };
        let mut shared = None;
        if !self.leaves_share(written, ctor, scrutinee.0.index(), &mut shared) {
            return none;
        }
        shared.unwrap_or(none)
    }

    /// Clears each field in `shared` that the leaves of `expr` building `ctor`
    /// disagree on. Returns false if a leaf isn't a construction.
    fn leaves_share(
        &self,
        expr: ExprId,
        ctor: CtorId,
        level: usize,
        shared: &mut Option<Vec<Option<Atom>>>,
    ) -> bool {
        match self.program.expr(expr) {
            Expr::Con(built, _) if built != ctor => true,
            Expr::Con(_, atoms) => {
                let atoms = self.program.atoms(atoms);
                let outside = |atom: &Atom| (atom.0.index() < level).then_some(*atom);
                match shared {
                    None => *shared = Some(atoms.iter().map(outside).collect()),
                    Some(agreed) => {
                        for (field, atom) in agreed.iter_mut().zip(atoms) {
                            if *field != Some(*atom) {
                                *field = None;
                            }
                        }
                    }
                }
                true
            }
            Expr::Match(_, arms) => self
                .program
                .arms(arms)
                .iter()
                .all(|arm| self.leaves_share(arm.body.tail, ctor, level, shared)),
            Expr::Atom(_) | Expr::Static(_) | Expr::Call(..) => false,
        }
    }
}

/// Returns whether `expr` is a constant or a constructor without fields.
/// Neither allocates, so copying them is free.
fn nothing_built(program: &Program, expr: ExprId) -> bool {
    match program.expr(expr) {
        Expr::Static(_) => true,
        Expr::Con(_, fields) => fields.is_empty(),
        Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => false,
    }
}

/// Returns whether `expr` is a match in which every path ends by building a
/// constructor or a constant.
fn only_builds(program: &Program, expr: ExprId) -> bool {
    let Expr::Match(_, arms) = program.expr(expr) else {
        return false;
    };
    program.arms(arms).iter().all(|arm| {
        matches!(program.expr(arm.body.tail), Expr::Con(..) | Expr::Static(_))
            || only_builds(program, arm.body.tail)
    })
}

/// Returns whether `body` matches on the result of a match that
/// [`only_builds`]. If not, the reread pass has nothing to do. `level` is the
/// level of the body's first binding.
pub(super) fn reads_built(program: &Program, body: Body, level: usize) -> bool {
    let mut written = vec![None; level];
    reads_built_within(program, body, &mut written)
}

/// `written` has the expression that wrote each local in scope, or `None` for a
/// parameter or a field.
fn reads_built_within(program: &Program, body: Body, written: &mut Vec<Option<ExprId>>) -> bool {
    let level = written.len();
    let bindings = program.bindings(body.bindings);
    for (at, expr) in bindings.iter().copied().chain([body.tail]).enumerate() {
        written.truncate(level + at);
        let Expr::Match(Atom(on), arms) = program.expr(expr) else {
            written.push(Some(expr));
            continue;
        };
        if written
            .get(on.index())
            .copied()
            .flatten()
            .is_some_and(|built| only_builds(program, built))
        {
            return true;
        }
        for arm in program.arms(arms) {
            written.truncate(level + at);
            written.extend(std::iter::repeat_n(None, program.fields(arm.ctor).len()));
            if reads_built_within(program, arm.body, written) {
                return true;
            }
        }
        written.truncate(level + at);
        written.push(Some(expr));
    }
    false
}
