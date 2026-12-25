//! Rewrite matches without changing evaluation order.

use crate::Operation::{Equals, LessThan};
use crate::rules::{self, Step::Done};
use crate::{Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, Range, vacate, walk};

use super::locals::Locals;
use super::{BinaryCall, MatchStep, Matching, Rewrite, Scope, rebuilt};

#[derive(Clone, Copy)]
pub(super) struct CascadedMatch {
    pub(super) scrutinee: Atom,
    pub(super) first: Range,
    pub(super) second: Range,
}

/// A match on whether two numbers are equal, asked just before it.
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

/// The most answers a question of tags is composed through.
const TAG_TREE_LEAVES: usize = 16;

/// The most expressions more that reading through a built value writes.
const COPIED: usize = 24;

/// What the arms of a match build for a later match to take apart.
#[derive(Default)]
struct Builds {
    reached: Vec<Build>,
    /// Whether the arms evaluate anything before they build.
    evaluates: bool,
}

/// An arm of the later match reached by one constructor built, and the
/// constructors its fields were built by, where known.
struct Build {
    arm: Arm,
    fields: Vec<Option<CtorId>>,
}

/// Questions about tags, answered with tags.
#[derive(Clone)]
enum Tags {
    Leaf(CtorId),
    /// The local asked about, where the answers are what was asked.
    Same(Atom),
    Split(Atom, Vec<(CtorId, Self)>),
}

/// What `map` turns `tag` into, where it turns it.
fn turned(map: &[(CtorId, CtorId)], tag: CtorId) -> Option<CtorId> {
    map.iter()
        .find(|&&(ctor, _)| ctor == tag)
        .map(|&(_, result)| result)
}

impl Tags {
    /// The same questions, of the locals `locals` gives for each level.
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

    /// Each answer turned into another, or nothing where one is not turned.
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

    /// Without questions whose answers agree, or that answer with the tag
    /// asked about.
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

/// What rebuilding a match came to.
enum Matched {
    Rebuilt(Expr),
    /// Every arm binds nothing and says the same: this one.
    Same(Body),
    /// Every arm puts back what it took apart.
    Scrutinee,
}

impl Rewrite<'_> {
    /// Where a body ends by destructuring, and only destructuring, a match
    /// that is its last binding, each of whose arms ends by building a
    /// constructor, no two of them one taken by the same arm: the first
    /// match's scrutinee and arms, and the second's arms. `level` is the
    /// level of the body's first binding.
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

    /// The first match, each arm continuing into the second's arm for the
    /// constructor it built.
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
                // Nothing reads the first match's answer, so its level may
                // stand for anything.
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

    /// A match as the walk writes it: the expression it is rebuilt as, or
    /// the local a rule or splicing answered it with.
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
            // One that puts back what it took apart is what it took apart.
            Matched::Scrutinee => Err(scrutinee),
        }
    }

    /// The arm a match takes where its scrutinee was written as one
    /// constructor or as a known value, taken where the match stands: its
    /// fields are the atoms that built it, or known values of their own.
    fn selected(
        &mut self,
        scope: &mut Scope,
        locals: &mut Locals,
        site: &Matching,
    ) -> Option<MatchStep> {
        let (ctor, fields) = match self.written_as(site.scrutinee)? {
            Expr::Con(ctor, fields) => (ctor, self.program.atoms(fields).to_vec()),
            // Rereading takes apart no known value but one an arm it reads
            // through to was written for.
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

    /// A match turning tags into tags, on a local another match wrote out of
    /// tags alone, is one match: the first's questions, each answered with
    /// the tag the second turns its answer into. So `a < b`, which asks an
    /// order and turns it into a truth, asks the comparison itself, and
    /// what a branch on it says of `a` and `b` is seen by range analysis.
    /// Nothing is copied but tags, and a question whose answers agree, or
    /// that answers with what it asked about, is not asked at all.
    fn composed(&mut self, scope: &mut Scope, site: &Matching) -> Option<MatchStep> {
        let inner = self.tag_tree(self.wrote(site.scrutinee)?, TAG_TREE_LEAVES)?;
        let outer = self.tag_map(site.arms)?;
        let mapped = inner.mapped(&|tag| turned(&outer, tag))?;
        Some(Done(self.emit_tags(mapped.collapsed(), scope)))
    }

    /// The same, where the other match works something out in an arm
    /// before it answers with tags, as taking a number apart to compare it
    /// does: that match again, each arm evaluating what it did and
    /// answering with the tags this one turns its answer into. The first
    /// match is left for cleanup, nothing reading it any more. Where a call
    /// since may have used up what the other match reads, asking again would
    /// keep it, and have the call copy it.
    fn composed_within(&mut self, scope: &mut Scope, site: &Matching) -> Option<MatchStep> {
        let level = site.scrutinee.0.index();
        let Expr::Match(on, inner) = self.written_as(site.scrutinee)? else {
            return None;
        };
        let outer = self.tag_map(site.arms)?;
        let inner = self.program.arms(inner).to_vec();
        let leaves = TAG_TREE_LEAVES / inner.len().max(1);
        let trees = inner
            .iter()
            .map(|arm| {
                let tree = self.tag_tree(arm.body.tail, leaves)?;
                tree.mapped(&|tag| turned(&outer, tag))
            })
            .collect::<Option<Vec<_>>>()?;
        if self.used_up_since(level, scope) {
            return None;
        }
        let mut found = vec![];
        for (arm, tree) in inner.iter().zip(trees) {
            let fields = self.program.fields(arm.ctor).len();
            // What the arm read from outside it is where it was, and it
            // began at the level its match was written at.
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

    /// A match on a local another match wrote, each of whose arms ends by
    /// building a constructor, or by a match whose arms do, asks the other
    /// match's question: each of its arms goes on to this match's arm for
    /// what it built. So `get(i).ok_or(fallback)` reads the element or the
    /// fallback without building the `Result`, which, read twice as
    /// `update` reads it, would otherwise be built, and where too wide, in a
    /// cell; and a `Result` a call answers is asked about once, where the
    /// call decided it, rather than built and taken apart again.
    ///
    /// What the other match's arms evaluate before they build is pure. It is
    /// written again here only where this match is the only reader of what
    /// the other built, which is then left unread, so it is moved and not
    /// repeated, however much it is. An arm of this match reached from more than one place is written at
    /// each, without the arms inside it that what was built there rules out:
    /// at most [`COPIED`] expressions more in all, and no call of a
    /// definition with a body more than once. A second call of a definition
    /// called once would keep it from being inlined, its arguments handed
    /// over where they were known. Nor is an arm copied to read through a
    /// value of bare tags, such as a `Bool`, or through one value in the
    /// only wrapper its type has, such as a `U64`: neither costs anything
    /// to build.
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
        // A slice asked about again after a list is written would hold its
        // buffer across the write, which then copies it.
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
        // What the arms read from outside them is where it was, below the
        // level the other match was written at.
        let mut inner_locals = Locals::themselves(level);
        let answer = self.matched_into(on, inner, &mut inner_locals, &outer, locals, scope);
        Some(Done(answer))
    }

    /// Whether what `outer` reads costs nothing to build: bare tags, such as
    /// a `Bool`, or one value in the only wrapper its type has, such as a
    /// `U64`. A target asks a condition such as a range in one test where a
    /// `Bool` is built, and reads a choice of two wrapped values where it is
    /// made, as it reads the order of two floats from the rank each sign
    /// chooses. Copying the arms that read either would split it.
    fn free_to_build(&self, outer: &[Arm]) -> bool {
        outer
            .iter()
            .all(|arm| self.program.fields(arm.ctor).is_empty())
            || matches!(outer, [arm] if self.program.fields(arm.ctor).len() == 1)
    }

    /// Whether `arm` is reached twice and calls a definition with a body
    /// first thing, seen without reading what the arm goes on to.
    fn repeats_a_call(&self, arm: &Arm, reached: &[Build]) -> bool {
        let bindings = self.program.bindings(arm.body.bindings);
        reached
            .iter()
            .filter(|build| build.arm == *arm)
            .nth(1)
            .is_some()
            && bindings.iter().any(|&expr| self.calls_a_body(expr))
    }

    /// Each expression written again where the arms `reached`, whose fields
    /// take their locals from `level`, are written at each place that builds
    /// for them. An arm inside one that takes a field apart is written only
    /// where it takes the constructor the field was built by.
    fn repeated(&self, reached: &[Build], level: usize) -> Vec<ExprId> {
        let mut written = Vec::new();
        for build in reached {
            self.taken(build.arm.body, level, &build.fields, &mut written);
        }
        written.sort_unstable();
        let pairs = written.windows(2).filter(|pair| pair[0] == pair[1]);
        pairs.map(|pair| pair[0]).collect()
    }

    /// Adds to `written` the expressions of `body` evaluated where the locals
    /// from `level` were built by `fields`.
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

    /// Whether `expr` calls a definition with a body. Barb has no local join
    /// points, so an arm reached from two places is copied, and the copy
    /// would call the definition again.
    fn calls_a_body(&self, expr: ExprId) -> bool {
        matches!(self.program.expr(expr), Expr::Call(callee, _)
            if self.program.function(callee).body().is_some()
                && !self.recognised.is_recognised(callee))
    }

    /// Adds to `builds` each constructor `body` ends by building for an arm
    /// of `outer`, or nothing where it ends otherwise or evaluates something
    /// impure. `known` has the constructor each local from `level` to the
    /// body's first binding was built by.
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

    /// Whether `expr` has no effect but its result.
    fn quiet(&self, expr: ExprId) -> bool {
        match self.program.expr(expr) {
            Expr::Atom(_) | Expr::Static(_) | Expr::Con(..) => true,
            Expr::Call(callee, _) => self.pure.get(callee.index()).copied().unwrap_or(false),
            Expr::Match(_, arms) => self.program.arms(arms).iter().all(|arm| {
                self.program
                    .bindings(arm.body.bindings)
                    .iter()
                    .chain(std::iter::once(&arm.body.tail))
                    .all(|&inner| self.quiet(inner))
            }),
        }
    }

    /// The match `on` and `arms`, its arms written at `locals`, each going
    /// on where it builds to the arm of `outer` for what it built.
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

    /// `body`, going on where it builds to the arm of `outer` for what it
    /// built.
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

    /// Whether `atom` was written as a call that may write a list in place.
    fn writes_sequence(&self, atom: Atom) -> bool {
        matches!(self.written_as(atom), Some(Expr::Call(called, _)) if self.writes(called))
    }

    /// Whether `called` may write a list in place.
    fn writes(&self, called: FnId) -> bool {
        use crate::SequenceOperation::{Append, Prepend, Replace, ReverseOnto};
        matches!(
            self.recognised.sequences[called.index()],
            Some(Append | Prepend | Replace | ReverseOnto)
        )
    }

    /// Whether a call written after the local at `level` is passed a list or a
    /// tree that the local's expression reads, and may hand it back changed.
    fn used_up_since(&self, level: usize, scope: &Scope) -> bool {
        let program = &*self.program;
        let Some(asked) = self.wrote(Atom(Local::at(level))) else {
            return false;
        };
        let since = self.written[level + 1..scope.level].iter().flatten();
        walk::nested(program, since.copied()).any(|expr| {
            let Expr::Call(callee, args) = program.expr(expr) else {
                return false;
            };
            if self.recognised.is_recognised(callee) && !self.writes(callee) {
                return false;
            }
            let result = program.function(callee).result;
            let params = program.params(callee).iter();
            program.atoms(args).iter().zip(params).any(|(arg, &ty)| {
                arg.0.index() < level
                    && walk::reads(program, walk::nested(program, [asked]), arg.0.index()) > 0
                    && vacate::holds_storage(program, ty, &mut Vec::new())
                    && vacate::holds(program, result, ty, &mut Vec::new())
            })
        })
    }

    fn nothing_built(&self, expr: ExprId) -> bool {
        nothing_built(self.program, expr)
    }

    /// A match on whether `a` is below `b`, whose other arm asks whether
    /// they are equal and goes on to what the first arm does for one of the
    /// answers, asks one question rather than two. Where equal goes on as
    /// below does, it asks whether `b` is below `a`, since below or equal
    /// is not above; where not equal does, it asks whether they are equal,
    /// since below is not equal. So `a > b` and `a <= b`, which ask an
    /// order, ask one comparison where their arms do more than answer tags,
    /// as a count of the bytes above a limit does once its test is inlined;
    /// [`Self::ordered`] does the same where the arms answer tags alone.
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

    /// Where `body` asks, first thing, whether `a` equals `b`, binding the
    /// answer at `level`, and matches on it: the question, its match's
    /// arms, and the bodies for equal and not.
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

    /// Whether `a` is below `b`, and if not whether it is `b`, is three
    /// answers, one each for below, equal and above. Where two of them
    /// agree it is one question: below or equal is not above, and above or
    /// below is not equal.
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
            // The arms in the order the type declares its tags.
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

    /// Where `tree` answers whether `a` equals `b`, as the answer itself
    /// or turned into tags: its answers for equal and not.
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

    /// The recognised operation of two operands a local was written as a
    /// call of, in this scope or one around it.
    fn comparison(&self, atom: Atom) -> Option<BinaryCall> {
        self.operation(self.written_as(atom)?)
    }

    /// The tag each arm of a match answers with, by the tag it takes, where
    /// every arm only answers with one.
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

    /// The nullary constructor `expr` builds or knows, where it is one.
    fn tag(&self, expr: ExprId) -> Option<CtorId> {
        let ctor = match self.program.expr(expr) {
            Expr::Con(ctor, fields) if fields.is_empty() => ctor,
            Expr::Static(value) => self.program.constant(value).constructor(),
            _ => return None,
        };
        self.program.fields(ctor).is_empty().then_some(ctor)
    }

    /// `expr` as questions about tags answered with tags, of at most
    /// `leaves` answers.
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

    /// Rebuild a match's arms: as a match, as the one arm every arm is, or
    /// as its scrutinee where every arm puts back the constructor it took
    /// apart.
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
            // A sibling arm's bindings may have taken this arm's fields'
            // levels, and what wrote them is not what this arm binds.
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
    /// For each field of `ctor`, the atom every arm of the match that wrote
    /// `scrutinee` puts there, where that atom was in scope before the match.
    /// A record rebuilt in each arm with a field passed through unchanged is
    /// then read as that field, so work on it before the match and after it
    /// is seen to be the same work. Arms building another constructor never
    /// reach `ctor`'s arm and are passed over.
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

    /// Narrow `shared` to the fields each leaf of `expr` building `ctor`
    /// agrees on, or answer false where a leaf builds what is not known.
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

/// Whether `expr` is a known value or a constructor without fields,
/// which allocate nothing however often they are written.
fn nothing_built(program: &Program, expr: ExprId) -> bool {
    match program.expr(expr) {
        Expr::Static(_) => true,
        Expr::Con(_, fields) => fields.is_empty(),
        Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => false,
    }
}

/// Whether `expr` is a match each of whose arms ends by building a
/// constructor, or by a match whose arms do.
fn only_builds(program: &Program, expr: ExprId) -> bool {
    let Expr::Match(_, arms) = program.expr(expr) else {
        return false;
    };
    program.arms(arms).iter().all(|arm| {
        matches!(program.expr(arm.body.tail), Expr::Con(..) | Expr::Static(_))
            || only_builds(program, arm.body.tail)
    })
}

/// Whether `body`, whose first binding takes level `level`, asks about a
/// value a match only built, so that rereading it could change it.
pub(super) fn reads_built(program: &Program, body: Body, level: usize) -> bool {
    let mut written = vec![None; level];
    reads_built_within(program, body, &mut written)
}

/// `written` holds what wrote each local in scope, where a binding did.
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
