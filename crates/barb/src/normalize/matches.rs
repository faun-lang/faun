//! Rewrite matches without changing evaluation order.

use crate::Operation::{Equals, LessThan};
use crate::rules::{self, Rule, Step::Done};
use crate::{Arm, Atom, Body, ConstantView, CtorId, Expr, ExprId, Local, Range};

use super::{BinaryCall, MatchStep, Matching, Rewrite, Scope, rebuilt};

#[derive(Clone, Copy)]
pub(super) struct CascadedMatch {
    pub(super) scrutinee: Atom,
    pub(super) first: Range,
    pub(super) second: Range,
}

struct Equality {
    scrutinee: Atom,
    yes: CtorId,
    no: CtorId,
}

type MatchRule<'a, 'l> = Rule<Rewrite<'a>, Scope, Matching<'l>, Atom>;

/// What a match may be instead, asked in this order: the arm a known
/// scrutinee takes, the value a known sequence comes to, then one match
/// where two turn tags into tags. Composing is left to a walk reading what
/// is recognized, which may first ask the questions as one comparison.
fn match_rules<'a, 'l>() -> [MatchRule<'a, 'l>; 4] {
    const fn always(_: &Rewrite<'_>) -> bool {
        true
    }
    const fn evaluates(rewrite: &Rewrite<'_>) -> bool {
        rewrite.rules.evaluates()
    }
    const fn recognises(rewrite: &Rewrite<'_>) -> bool {
        !matches!(rewrite.rules, super::Rules::Recognition)
    }
    [
        Rule::new(always, Rewrite::selected),
        Rule::new(evaluates, Rewrite::evaluated_match),
        Rule::new(recognises, Rewrite::composed),
        Rule::new(recognises, Rewrite::composed_within),
    ]
}

/// The most answers a question of tags is composed through.
const TAG_TREE_LEAVES: usize = 16;

/// The largest known value, in bytes, taken apart where a match is joined
/// to the one after it.
const MOST_OPENED: usize = 1024;

/// Questions about tags, answered with tags.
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
    fn renamed(&self, locals: &[Atom]) -> Self {
        match self {
            Self::Leaf(tag) => Self::Leaf(*tag),
            Self::Same(atom) => Self::Same(locals[atom.0.index()]),
            Self::Split(on, branches) => Self::Split(
                locals[on.0.index()],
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
    /// constructor or with a known one, no two of them one taken by the same arm: the first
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
            let ctor = self.ends_with(arm.body)?;
            let at = self
                .program
                .arms(second)
                .iter()
                .position(|arm| arm.ctor == ctor)?;
            if std::mem::replace(&mut taken[at], true) {
                return None;
            }
        }
        let read = self.program.arms(second).iter().any(|arm| {
            crate::walk::reads(
                self.program,
                crate::walk::within(self.program, arm.body),
                result,
            ) > 0
        });
        (!read).then_some(CascadedMatch {
            scrutinee,
            first,
            second,
        })
    }

    /// The constructor a body ends by building, or ends with as a known
    /// value small enough to take apart.
    fn ends_with(&self, body: Body) -> Option<CtorId> {
        match self.program.expr(body.tail) {
            Expr::Con(ctor, _) => Some(ctor),
            Expr::Static(value) => {
                let known = self.program.constant(value);
                let opens = matches!(known.view(), ConstantView::Constructor(_))
                    && known.encoded().len() <= MOST_OPENED;
                opens.then(|| known.constructor())
            }
            _ => None,
        }
    }

    /// The first match, each arm continuing into the second's arm for the
    /// constructor it built.
    pub(super) fn merged(
        &mut self,
        scrutinee: Atom,
        first: Range,
        second: Range,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let second: Vec<_> = self.program.arms(second).to_vec();
        let mut found = vec![];
        for at in first.range() {
            let arm = self.program.terms.arm(at);
            let fields = self.program.fields(arm.ctor).len();
            let mut inner = locals.to_vec();
            inner.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            self.written.truncate(scope.level);
            let body = self.body_with(scope.level + fields, |rewrite, arm_scope| {
                for at in arm.body.bindings.range() {
                    let binding = rewrite.program.terms.binding(at);
                    let value = rewrite.expr(binding, &inner, arm_scope);
                    inner.push(value);
                }
                let (ctor, built) = match rewrite.program.expr(arm.body.tail) {
                    Expr::Con(ctor, built) => (ctor, rewrite.args(built, &inner)),
                    Expr::Static(value) => rewrite
                        .opened(value, arm_scope)
                        .expect("a known constructor has known fields"),
                    _ => unreachable!("every arm was seen to build a constructor"),
                };
                let next = second
                    .iter()
                    .find(|arm| arm.ctor == ctor)
                    .expect("every constructor built has an arm");
                // Nothing reads the first match's answer, so its level may
                // stand for anything.
                let mut going = locals.to_vec();
                going.push(locals[scrutinee.0.index()]);
                going.extend(built);
                rewrite.into(next.body, going, arm_scope)
            });
            found.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        self.written.truncate(scope.level);
        let arms = self.program.terms.store_arms(&found);
        self.push(Expr::Match(locals[scrutinee.0.index()], arms), scope)
    }

    /// A match as the walk writes it: the expression it is rebuilt as, or
    /// the local a rule or splicing answered it with.
    pub(super) fn match_site(
        &mut self,
        id: ExprId,
        value: Atom,
        arms: Range,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Result<Expr, Atom> {
        let scrutinee = locals[value.0.index()];
        let site = Matching {
            id,
            scrutinee,
            arms,
            locals,
        };
        if let Ok(result) = rules::rewrite(self, scope, &match_rules(), site) {
            return Err(result);
        }
        match self.matching(value, arms, locals, scope) {
            Matched::Rebuilt(value) => Ok(value),
            Matched::Same(body) => Err(self.spliced(body, scope)),
            // One that puts back what it took apart is what it took apart.
            Matched::Scrutinee => Err(scrutinee),
        }
    }

    /// The arm a match takes where its scrutinee was written as one
    /// constructor or as a known value, taken where the match stands: its
    /// fields are the atoms that built it, or known values of their own.
    fn selected<'l>(&mut self, scope: &mut Scope, site: &Matching<'l>) -> Option<MatchStep<'l>> {
        let (ctor, fields) = match self.written_as(site.scrutinee)? {
            Expr::Con(ctor, fields) => (ctor, self.program.atoms(fields).to_vec()),
            Expr::Static(value) => self.opened(value, scope)?,
            Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => return None,
        };
        let arm = *self
            .program
            .arms(site.arms)
            .iter()
            .find(|arm| arm.ctor == ctor)?;
        let inner = [site.locals, &fields].concat();
        Some(Done(self.into(arm.body, inner, scope)))
    }

    /// A match turning tags into tags, on a local another match wrote out of
    /// tags alone, is one match: the first's questions, each answered with
    /// the tag the second turns its answer into. So `a < b`, which asks an
    /// order and turns it into a truth, asks the comparison itself, and
    /// what a branch on it says of `a` and `b` is seen by range analysis.
    /// Nothing is copied but tags, and a question whose answers agree, or
    /// that answers with what it asked about, is not asked at all.
    fn composed<'l>(&mut self, scope: &mut Scope, site: &Matching<'l>) -> Option<MatchStep<'l>> {
        let inner = self.tag_tree(self.wrote(site.scrutinee)?, TAG_TREE_LEAVES)?;
        let outer = self.tag_map(site.arms)?;
        let mapped = inner.mapped(&|tag| turned(&outer, tag))?;
        Some(Done(self.emit_tags(mapped.collapsed(), scope)))
    }

    /// The same, where the other match works something out in an arm
    /// before it answers with tags, as taking a number apart to compare it
    /// does: that match again, each arm evaluating what it did and
    /// answering with the tags this one turns its answer into. The first
    /// match is left for cleanup, nothing reading it any more.
    fn composed_within<'l>(
        &mut self,
        scope: &mut Scope,
        site: &Matching<'l>,
    ) -> Option<MatchStep<'l>> {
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
        let mut found = vec![];
        for (arm, tree) in inner.iter().zip(trees) {
            let fields = self.program.fields(arm.ctor).len();
            // What the arm read from outside it is where it was, and it
            // began at the level its match was written at.
            let mut locals: Vec<_> = (0..level).map(|at| Atom(Local::at(at))).collect();
            locals.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            self.written.truncate(scope.level);
            let body = self.body_with(scope.level + fields, |rewrite, arm_scope| {
                for at in arm.body.bindings.range() {
                    let binding = rewrite.program.terms.binding(at);
                    let value = rewrite.expr(binding, &locals, arm_scope);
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
            return Tags::Same(equality.scrutinee);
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

    /// Where `tree` answers whether `a` equals `b`: what asks it, and its
    /// answers for equal and not.
    fn equality(&self, tree: &Tags, a: Atom, b: Atom) -> Option<Equality> {
        let &Tags::Same(comparison) = tree else {
            return None;
        };
        let BinaryCall {
            operation: Equals { yes, no },
            operands: [x, y],
            ..
        } = self.comparison(comparison)?
        else {
            return None;
        };
        ((x, y) == (a, b) || (x, y) == (b, a)).then_some(Equality {
            scrutinee: comparison,
            yes,
            no,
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
    fn matching(&mut self, value: Atom, arms: Range, locals: &[Atom], scope: &Scope) -> Matched {
        let mut found = vec![];
        let scrutinee = locals[value.0.index()];
        for at in arms.range() {
            let arm = self.program.terms.arm(at);
            let fields = self.program.fields(arm.ctor).len();
            let taken: Vec<_> = (0..fields)
                .map(|at| Atom(Local::at(scope.level + at)))
                .collect();
            let mut inner = locals.to_vec();
            inner.extend(&taken);
            // A sibling arm's bindings may have taken this arm's fields'
            // levels, and what wrote them is not what this arm binds.
            self.written.truncate(scope.level);
            let body = self.known_as(scrutinee, arm.ctor, &taken, |rewrite| {
                rewrite.body(arm.body, inner, scope.level + fields)
            });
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
                self.program.fields(arm.ctor).is_empty() && self.same_body(first.body, arm.body)
            })
        {
            return Matched::Same(first.body);
        }
        let arms = self.program.terms.store_arms(&found);
        Matched::Rebuilt(Expr::Match(locals[value.0.index()], arms))
    }

    /// Whether two bodies say the same thing, term for term. Known values
    /// are compared by what they are, since equal ones are held apart.
    fn same_body(&self, a: Body, b: Body) -> bool {
        let (left, right) = (
            self.program.bindings(a.bindings),
            self.program.bindings(b.bindings),
        );
        left.len() == right.len()
            && left.iter().zip(right).all(|(&x, &y)| self.same_expr(x, y))
            && self.same_expr(a.tail, b.tail)
    }

    fn same_expr(&self, a: ExprId, b: ExprId) -> bool {
        match (self.program.expr(a), self.program.expr(b)) {
            (Expr::Atom(x), Expr::Atom(y)) => x == y,
            (Expr::Static(x), Expr::Static(y)) => {
                let (x, y) = (self.program.constant(x), self.program.constant(y));
                x.owner() == y.owner() && x.encoded() == y.encoded()
            }
            (Expr::Con(x, xs), Expr::Con(y, ys)) => {
                x == y && self.program.atoms(xs) == self.program.atoms(ys)
            }
            (Expr::Call(x, xs), Expr::Call(y, ys)) => {
                x == y && self.program.atoms(xs) == self.program.atoms(ys)
            }
            (Expr::Match(x, xs), Expr::Match(y, ys)) => {
                let (xs, ys) = (self.program.arms(xs), self.program.arms(ys));
                x == y
                    && xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|(l, r)| l.ctor == r.ctor && self.same_body(l.body, r.body))
            }
            _ => false,
        }
    }
}
