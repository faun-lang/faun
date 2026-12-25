//! Structural normalization substitutes aliases while preserving eager
//! bindings. Expansion follows the policy in `inline`. Both preserve recognized
//! arithmetic equations.
//!
//! Match composition requires each downstream arm to be reached from at most
//! one upstream arm, so composition never duplicates a body.

mod locals;
mod matches;
mod semantic;

use std::collections::BTreeSet;

use self::locals::{Locals, Mark};
use super::program::FunctionBody;
use rustc_hash::{FxHashMap as HashMap, FxHasher};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use super::Operation::{Add, And, Div, Equals, LessThan, Mod, Monus, Mul, Or, Pow, Xor};
use super::budget::{Budget, FoldLimits, outgrows};
use super::constant::OwnedConstant;
use super::evaluate::{CannotFold, Evaluation, Evaluator};
use super::facts::Recognised;
use super::inline::{InlineLimits, Inlining};
use super::rules::{self, Step::Again, Step::Done};
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Operation, Program, Range, SequenceOperation,
};

/// The most of a match read to share it, counted in its locals and
/// constructors.
const MOST_SHARED: usize = 4096;

const LONG_REST: usize = 1024;

#[derive(Clone, Copy)]
enum Rules {
    #[cfg(any(test, feature = "test-support"))]
    Structural,
    Recognition,
    #[cfg(test)]
    Identities,
    Inline,
    #[cfg(any(test, feature = "test-support"))]
    Fold,
    Simplify,
    /// Only reading through matches that only build, once the rest is
    /// simplified.
    Reread,
}

impl Rules {
    const fn identities(self) -> bool {
        match self {
            #[cfg(test)]
            Self::Identities => true,
            Self::Inline | Self::Simplify => true,
            _ => false,
        }
    }

    const fn evaluates(self) -> bool {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Fold => true,
            Self::Simplify => true,
            _ => false,
        }
    }

    const fn shares_calls(self) -> bool {
        matches!(self, Self::Inline | Self::Simplify)
    }

    /// Share constructions, matches and pure calls only after fusion, because a
    /// second reader prevents fusion.
    const fn simplifies(self) -> bool {
        matches!(self, Self::Simplify)
    }

    /// Read a match on a value another match only built through that
    /// match's question. Earlier, recognising indexed readers and updates
    /// needs the value: a slice read later holds its buffer longer.
    const fn reads_through(self) -> bool {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Structural => true,
            Self::Reread => true,
            _ => false,
        }
    }
}

/// Canonicalize definitions independently so recognition is insensitive to
/// aliases, record reads and decided matches.
pub(crate) fn canonical(program: &mut Program) {
    let rules = Rules::Recognition;
    rewrite(program, None, rules, FoldLimits::default(), None);
    program.redefined();
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn structural(program: &mut Program) {
    rewrite(
        program,
        None,
        Rules::Structural,
        FoldLimits::default(),
        None,
    );
}

#[cfg(test)]
pub(super) fn identities(program: &mut Program) {
    let rules = Rules::Identities;
    rewrite(program, None, rules, FoldLimits::default(), None);
}

/// A zero limit bypasses recursion and copy-cost analysis.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn normalize_with_limits(program: &mut Program, limits: InlineLimits) {
    let inlining = Inlining::new(program, limits);
    rewrite(
        program,
        inlining,
        Rules::Structural,
        FoldLimits::default(),
        None,
    );
}

/// Copy helpers into the definitions that the entry reaches, and drop those
/// it reaches no more.
///
/// Most helpers are copied everywhere they are called. Copying into them too
/// would write several times the code that is kept.
pub(super) fn inline_reached(program: &mut Program, limits: InlineLimits) {
    let inlining = Inlining::new(program, limits);
    let entry = program.entry();
    let (mut rewrite, _) = Rewrite::new(
        program,
        inlining,
        Rules::Inline,
        FoldLimits::default(),
        Some(&[entry]),
    );
    let mut reached = vec![false; rewrite.program.functions().len()];
    reached[entry.index()] = true;
    let mut waiting = BTreeSet::from([entry]);
    let mut bodies = Vec::new();
    while let Some(id) = waiting.pop_first() {
        let rewritten = rewrite.definition(id);
        bodies.extend(rewritten.map(|body| FunctionBody::new(id, body)));
        let Some(body) = rewritten.or_else(|| rewrite.program.function(id).body()) else {
            continue;
        };
        for expr in super::walk::within(rewrite.program, body) {
            if let Expr::Call(called, _) = rewrite.program.expr(expr)
                && !std::mem::replace(&mut reached[called.index()], true)
            {
                waiting.insert(called);
            }
        }
    }
    rewrite.program.replace_bodies(bodies);
    super::sweep::sweep(program);
}

/// Give each loop the helpers [`Inlining::loops`] finds for it, then
/// simplify it again, since a copy meets the loop's own values. Fusion
/// leaves both the old producer and the fused loop calling a helper, and a
/// helper taken in leaves its own callees with one caller fewer, so sweep
/// and look again, a few times.
pub(super) fn inline_loops(program: &mut Program) {
    const ROUNDS: usize = 3;
    for _ in 0..ROUNDS {
        let limits = InlineLimits::for_program(program);
        let recognised = program.recognised().clone();
        let Some(inlining) = Inlining::for_loops(program, limits, &recognised) else {
            return;
        };
        let loops = inlining.loops(program, &recognised);
        if loops.is_empty() {
            return;
        }
        rewrite(
            program,
            Some(inlining),
            Rules::Inline,
            FoldLimits::default(),
            Some(&loops),
        );
        resimplify(program, &loops);
        super::sweep::sweep(program);
    }
}

pub(super) fn reinline(program: &mut Program, changed: &[FnId]) {
    if changed.is_empty() {
        return;
    }
    let inlining = Inlining::new(program, InlineLimits::for_program(program));
    let rules = Rules::Inline;
    rewrite(
        program,
        inlining,
        rules,
        FoldLimits::default(),
        Some(changed),
    );
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn fold(program: &mut Program) {
    fold_with_limits(program, FoldLimits::default());
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn fold_with_limits(program: &mut Program, limits: FoldLimits) {
    if limits.work == 0 || limits.work_per_function == 0 {
        return;
    }
    let rules = Rules::Fold;
    rewrite(program, None, rules, limits, None);
}

pub(super) fn simplify(program: &mut Program) {
    rewrite(program, None, Rules::Simplify, FoldLimits::default(), None);
}

/// [`simplify`] once indexed readers and in-place updates are recognised,
/// reading through matches that only build, then cleaned up again.
/// Only definitions asking about such a value are rewritten: for most
/// there is nothing to read through, and rewriting costs compile time.
pub(super) fn reread(program: &mut Program) {
    let reading: Vec<_> = (0..program.functions().len())
        .map(FnId::at)
        .filter(|&id| {
            program
                .function(id)
                .body()
                .is_some_and(|body| matches::reads_built(program, body, program.params(id).len()))
        })
        .collect();
    if !reading.is_empty() {
        rewrite(
            program,
            None,
            Rules::Reread,
            FoldLimits::default(),
            Some(&reading),
        );
    }
}

pub(super) fn resimplify(program: &mut Program, changed: &[FnId]) {
    if changed.is_empty() {
        return;
    }
    rewrite(
        program,
        None,
        Rules::Simplify,
        FoldLimits::default(),
        Some(changed),
    );
}

/// An empty match diverges, so replacing it with its scrutinee would change the
/// result.
fn rebuilt(program: &Program, arms: &[Arm], level: usize) -> bool {
    !arms.is_empty()
        && arms.iter().all(|arm| {
            arm.body.bindings.is_empty()
                && match program.expr(arm.body.tail) {
                    Expr::Con(ctor, fields) => {
                        ctor == arm.ctor
                            && program
                                .atoms(fields)
                                .iter()
                                .enumerate()
                                .all(|(at, value)| value.0.index() == level + at)
                    }
                    Expr::Static(value) => {
                        program.fields(arm.ctor).is_empty()
                            && program.constant(value).constructor() == arm.ctor
                    }
                    _ => false,
                }
        })
}

fn rewrite(
    program: &mut Program,
    inlining: Option<Inlining>,
    rules: Rules,
    limits: FoldLimits,
    only: Option<&[FnId]>,
) {
    let (mut rewrite, order) = Rewrite::new(program, inlining, rules, limits, only);
    // Keep function roots unchanged until inlining ends so the original costs
    // and depth limits still apply.
    let mut bodies = vec![];
    for id in order {
        let Some(body) = rewrite.definition(id) else {
            continue;
        };
        if rewrite.inlining.is_some() {
            bodies.push(FunctionBody::new(id, body));
        } else {
            rewrite.program.replace_body(id, body);
        }
    }
    rewrite.program.replace_bodies(bodies);
}

/// Folding publishes each definition before visiting its callers so they can
/// evaluate the rewritten body.
fn order(program: &Program, rules: Rules, only: Option<&[FnId]>) -> Vec<FnId> {
    match only {
        Some(&[id]) => vec![id],
        Some(ids) => program
            .graph()
            .callees_first()
            .filter(|id| ids.contains(id))
            .collect(),
        None if rules.evaluates() => program.graph().callees_first().collect(),
        None => (0..program.functions().len()).map(FnId::at).collect(),
    }
}

// Keep the ordered rules as direct calls. Each group shares its guard,
// and the driver retries from the first rule whenever a site changes.
impl Rewrite<'_> {
    /// The body of `id` rewritten, but for a recognized operation, whose
    /// body stays as it is.
    fn definition(&mut self, id: FnId) -> Option<Body> {
        if self.recognised.is_recognised(id) {
            return None;
        }
        let body = self.program.function(id).body()?;
        if let Some(inlining) = &mut self.inlining {
            inlining.begin_function();
        }
        self.budget.begin_definition();
        let count = self.program.params(id).len();
        self.written.clear();
        self.calls.clear();
        self.shapes.clear();
        if self.rules.reads_through() {
            self.sole_readers = super::walk::sole_readers(self.program, body, count);
            self.sole_readers.sort_unstable();
        }
        Some(self.body(body, &mut Locals::themselves(count), count))
    }

    fn call_rule(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        if let Some(step) = self
            .evaluated_call(scope, site)
            .or_else(|| self.counted(scope, site))
        {
            return Some(step);
        }
        if self.rules.identities()
            && let Some(step) = self
                .float_double(site)
                .or_else(|| self.one_less(site))
                .or_else(|| self.identity(scope, site))
        {
            return Some(step);
        }
        if let Some(step) = self
            .inlined(scope, site)
            .or_else(|| self.shared_call(scope, site))
        {
            return Some(step);
        }
        if !self.rules.simplifies() {
            return None;
        }
        self.chained(scope, site)
            .or_else(|| self.offset(scope, site))
            .or_else(|| self.divided(site))
            .or_else(|| self.associated(scope, site))
            .or_else(|| self.reduced(scope, site))
    }
}

struct Rewrite<'a> {
    program: &'a mut Program,
    /// Preserve recognized equations so later passes can still recognize them.
    recognised: Rc<Recognised>,
    inlining: Option<Inlining>,
    rules: Rules,
    budget: Budget,
    inline_depth: usize,
    /// What each local in reach is written as, by its level, which nothing is
    /// for a field of an arm. Sibling arms reuse levels, so it is cut back at
    /// each arm boundary.
    written: Vec<Option<ExprId>>,
    calls: HashMap<Call, (Atom, ExprId)>,
    /// Calls on known values evaluated earlier in the pass, so a definition
    /// that repeats one, such as a caller that inlined it, neither pays for
    /// it again nor retries one declined with as much work as it has left.
    evaluations: HashMap<(FnId, Vec<super::ConstId>), Evaluated>,
    pure: Vec<bool>,
    /// The matches of the definition being rewritten that are the only
    /// reader of what they take apart, in the passes that read through.
    sole_readers: Vec<ExprId>,
    /// Whether what is being written is an arm read through to.
    reading_through: bool,
    /// The constructions and matches that may be shared, by their outline.
    shapes: HashMap<u64, Vec<Shared>>,
    /// A constructor refined by an arm still has its original binding identity.
    shadowed: Vec<(usize, ExprId)>,
}

/// An expression whose locals from `base` on it binds itself.
#[derive(Clone, Copy)]
struct Shape {
    expr: Expr,
    base: usize,
}

/// An expression written before, and the local that holds it.
#[derive(Clone, Copy)]
struct Shared {
    shape: Shape,
    value: Atom,
    wrote: ExprId,
}

/// A local's level, or its distance past `base` where it is not below it.
fn relative(atom: Atom, base: usize) -> (bool, usize) {
    let level = atom.0.index();
    level
        .checked_sub(base)
        .map_or((false, level), |past| (true, past))
}

/// What is left of a body from a binding on, with the locals it reads.
struct Rest(Body, usize, Mark);

#[derive(Clone, Copy)]
enum Evaluated {
    Value(super::ConstId),
    /// Declined when given this much work. Only twice as much is worth
    /// trying again: a little more seldom finishes what ran out.
    Declined(u64),
}

pub(super) struct Called(FnId, Vec<Atom>);

struct BinaryCall {
    callee: FnId,
    operation: Operation,
    operands: [Atom; 2],
}

enum ConstantSide {
    Left,
    Right,
}

struct ConstantOperand {
    dynamic: Atom,
    constant: Atom,
    side: ConstantSide,
}

impl Called {
    fn parts(&self) -> (FnId, &[Atom]) {
        (self.0, &self.1)
    }
}

type Step = rules::Step<Called, Atom>;

pub(super) struct Matching {
    id: ExprId,
    scrutinee: Atom,
    arms: Range,
}

type MatchStep = rules::Step<Matching, Atom>;

#[derive(Clone, PartialEq, Eq, Hash)]
struct Call(FnId, Vec<Operand>);

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Operand {
    Local(usize),
    /// A value is one constant however many times it is written.
    Value(super::ConstId),
}

/// A body being written, whose bindings are those in [`Rewrite::written`]
/// from the level `base` up to `level`, where the next goes.
struct Scope {
    base: usize,
    level: usize,
}

impl<'a> Rewrite<'a> {
    fn new(
        program: &'a mut Program,
        inlining: Option<Inlining>,
        rules: Rules,
        limits: FoldLimits,
        only: Option<&[FnId]>,
    ) -> (Self, Vec<FnId>) {
        let recognised = if matches!(rules, Rules::Recognition) {
            Rc::new(Recognised::none(program.functions().len()))
        } else {
            program.recognised().clone()
        };
        let pure = if rules.simplifies() || rules.reads_through() {
            program.graph().pure(program, &recognised)
        } else {
            Vec::new()
        };
        let order = order(program, rules, only);
        let rewrite = Self {
            pure,
            program,
            recognised,
            inlining,
            rules,
            budget: Budget::new(limits),
            inline_depth: 0,
            written: Vec::new(),
            calls: HashMap::default(),
            evaluations: HashMap::default(),
            shapes: HashMap::default(),
            shadowed: Vec::new(),
            sole_readers: Vec::new(),
            reading_through: false,
        };
        (rewrite, order)
    }
}

impl Rewrite<'_> {
    fn body(&mut self, body: Body, locals: &mut Locals, level: usize) -> Body {
        self.body_with(level, |rewrite, scope| rewrite.into(body, locals, scope))
    }

    fn body_with(
        &mut self,
        level: usize,
        write: impl FnOnce(&mut Self, &mut Scope) -> Atom,
    ) -> Body {
        self.written.truncate(level);
        self.written.resize(level, None);
        let mut scope = Scope { base: level, level };
        let result = write(self, &mut scope);
        let tail = if result.0.index() + 1 == scope.level && scope.level > level {
            scope.level -= 1;
            self.wrote(result).expect("the last binding")
        } else if let Some(value) = self.known(result).filter(|_| self.rules.evaluates()) {
            // Other arms may leave the binding unread when the selected arm
            // returns its value.
            self.program.terms.push(Expr::Static(value))
        } else {
            self.program.terms.push(Expr::Atom(result))
        };
        let bindings: Vec<_> = (self.written[level..scope.level].iter().copied())
            .map(|binding| binding.expect("a binding of the body"))
            .collect();
        self.program.terms.store_body(&bindings, tail)
    }

    fn into(&mut self, body: Body, locals: &mut Locals, scope: &mut Scope) -> Atom {
        let outer = locals.mark();
        let from = body.bindings.range().start;
        let value = self.rest_of(body, from, locals, scope, Vec::new());
        locals.restore(outer);
        value
    }

    /// [`Self::into`], for an arm whose fields stand for `fields`.
    fn arm_into(
        &mut self,
        body: Body,
        locals: &mut Locals,
        fields: Vec<Atom>,
        scope: &mut Scope,
    ) -> Atom {
        let outer = locals.mark();
        locals.extend(fields);
        let value = self.into(body, locals, scope);
        locals.restore(outer);
        value
    }

    /// Write `body` from the binding at `from`, then each of `then`, the last
    /// first. Leaves `locals` for [`Self::into`] to restore.
    fn rest_of(
        &mut self,
        body: Body,
        from: usize,
        locals: &mut Locals,
        scope: &mut Scope,
        mut then: Vec<Rest>,
    ) -> Atom {
        let first = locals.len() - (from - body.bindings.range().start);
        let cased = self.cased(body, first);
        let last = body.bindings.range().end;
        for at in from..last {
            if let Some(matches::CascadedMatch {
                scrutinee,
                first,
                second,
            }) = cased
                && at + 1 == last
                && !self.decided(locals.read(scrutinee))
            {
                let value = self.merged(scrutinee, first, second, locals, scope);
                return self.then(value, locals, scope, then);
            }
            let binding = self.program.terms.binding(at);
            if let Some(arm) = self.floats(binding, locals) {
                then.push(Rest(body, at + 1, locals.mark()));
                return self.floated(binding, arm, locals, then, scope);
            }
            let value = self.expr(binding, locals, scope);
            self.read_checked(locals, value);
            locals.push(value);
        }
        if !then.is_empty()
            && let Some(arm) = self.floats(body.tail, locals)
        {
            return self.floated(body.tail, arm, locals, then, scope);
        }
        let value = self.expr(body.tail, locals, scope);
        self.then(value, locals, scope, then)
    }

    fn then(
        &mut self,
        value: Atom,
        locals: &mut Locals,
        scope: &mut Scope,
        mut then: Vec<Rest>,
    ) -> Atom {
        let Some(Rest(body, from, before)) = then.pop() else {
            return value;
        };
        locals.restore(before);
        locals.push(value);
        self.rest_of(body, from, locals, scope, then)
    }

    fn floats(&self, binding: ExprId, locals: &Locals) -> Option<Arm> {
        let Expr::Match(value, arms) = self.program.expr(binding) else {
            return None;
        };
        let &[arm] = self.program.arms(arms) else {
            return None;
        };
        (!self.decided(locals.read(value))).then_some(arm)
    }

    fn decided(&self, atom: Atom) -> bool {
        matches!(
            self.written_as(atom),
            Some(Expr::Con(..) | Expr::Static(..))
        )
    }

    /// Keeping the continuation inside the arm preserves its constructor facts
    /// and reusable calls throughout that continuation.
    fn floated(
        &mut self,
        binding: ExprId,
        arm: Arm,
        locals: &mut Locals,
        then: Vec<Rest>,
        scope: &mut Scope,
    ) -> Atom {
        let Expr::Match(value, _) = self.program.expr(binding) else {
            unreachable!("a floated binding is a match");
        };
        let scrutinee = locals.read(value);
        let fields = self.program.fields(arm.ctor).len();
        let taken: Vec<_> = (0..fields)
            .map(|at| Atom(Local::at(scope.level + at)))
            .collect();
        self.written.truncate(scope.level);
        let rest = self.known_as(scrutinee, arm.ctor, &taken, |rewrite| {
            rewrite.body_with(scope.level + fields, |rewrite, arm_scope| {
                locals.extend(taken.iter().copied());
                let from = arm.body.bindings.range().start;
                rewrite.rest_of(arm.body, from, locals, arm_scope, then)
            })
        });
        self.written.truncate(scope.level);
        let arms = self.program.terms.store_arms(&[Arm {
            ctor: arm.ctor,
            body: rest,
        }]);
        self.push(Expr::Match(scrutinee, arms), scope)
    }

    fn expr(&mut self, id: ExprId, locals: &mut Locals, scope: &mut Scope) -> Atom {
        let place = self.program.terms.place(id);
        let outer = self.program.terms.write_at(place);
        let value = self.located(id, locals, scope);
        self.program.terms.resume(outer);
        value
    }

    fn located(&mut self, id: ExprId, locals: &mut Locals, scope: &mut Scope) -> Atom {
        let expr = match self.program.expr(id) {
            Expr::Atom(a) => return locals.read(a),
            value @ Expr::Static(..) => value,
            Expr::Con(ctor, fields) => {
                let fields = self.args(fields, locals);
                if !self.long_push(ctor, &fields)
                    && let Some(rewritten) =
                        self.evaluated(None, &fields, scope, |evaluator, fields, budget| {
                            evaluator.construct(ctor, &fields, budget)
                        })
                {
                    return rewritten;
                }
                Expr::Con(ctor, self.program.terms.store_atoms(fields.into_iter()))
            }
            Expr::Call(called, args) => {
                let args = self.args(args, locals);
                return self.call(Called(called, args), scope);
            }
            Expr::Match(value, arms) => match self.match_site(id, value, arms, locals, scope) {
                Ok(rebuilt) => rebuilt,
                Err(result) => return result,
            },
        };
        if !self.rules.simplifies() || matches!(expr, Expr::Static(_)) {
            return self.push(expr, scope);
        }
        self.push_shared(expr, scope)
    }

    /// The local that already holds what `expr` says, or `expr` written.
    fn push_shared(&mut self, expr: Expr, scope: &mut Scope) -> Atom {
        let shape = Shape {
            expr,
            base: scope.level,
        };
        let outline = self.outline(expr, scope.level);
        let alike = self.shapes.get(&outline).and_then(|shapes| {
            let at = shapes
                .iter()
                .rposition(|shared| self.alike(shared.shape, shape))?;
            Some((at, shapes[at]))
        });
        if let Some((_, shared)) = alike
            && self.stands(shared.value, shared.wrote, scope)
        {
            return shared.value;
        }
        let value = self.push(expr, scope);
        let wrote = self.wrote(value).expect("a value just written");
        let shared = Shared {
            shape,
            value,
            wrote,
        };
        let shapes = self.shapes.entry(outline).or_default();
        match alike {
            Some((at, _)) => shapes[at] = shared,
            None => shapes.push(shared),
        }
        value
    }

    /// A hash of the outermost part of `expr`, whose locals from `base` on it
    /// binds itself. Expressions that are [`Self::alike`] have one outline.
    fn outline(&self, expr: Expr, base: usize) -> u64 {
        let mut hash = FxHasher::default();
        let local = |atom: Atom| relative(atom, base);
        match expr {
            Expr::Con(ctor, fields) => {
                hash.write_usize(ctor.index());
                for &field in self.program.atoms(fields) {
                    local(field).hash(&mut hash);
                }
            }
            Expr::Match(on, arms) => {
                local(on).hash(&mut hash);
                for arm in self.program.arms(arms) {
                    hash.write_usize(arm.ctor.index());
                    hash.write_usize(arm.body.bindings.len());
                }
            }
            Expr::Atom(_) | Expr::Static(_) | Expr::Call(..) => {}
        }
        hash.finish()
    }

    /// Whether two expressions say the same and may be shared, their arms'
    /// locals counted from where each stands, so that matches that bind at
    /// different levels are alike.
    fn alike(&self, one: Shape, other: Shape) -> bool {
        self.alike_within(one, other, &mut 0).is_some()
    }

    fn alike_within(&self, one: Shape, other: Shape, read: &mut usize) -> Option<()> {
        let locals = |one_atom: Atom, other_atom: Atom| {
            (relative(one_atom, one.base) == relative(other_atom, other.base)).then_some(())
        };
        let atoms = |ones: Range, others: Range, read: &mut usize| {
            let (ones, others) = (self.program.atoms(ones), self.program.atoms(others));
            let mut pairs = ones.iter().zip(others);
            *read += 1 + ones.len();
            (ones.len() == others.len())
                .then(|| pairs.try_for_each(|(&one, &other)| locals(one, other)))?
        };
        // Matches nested to any depth would each be read whole.
        (*read <= MOST_SHARED).then_some(())?;
        *read += 2;
        match (one.expr, other.expr) {
            (Expr::Atom(one), Expr::Atom(other)) => locals(one, other),
            (Expr::Static(one), Expr::Static(other)) => (one == other).then_some(()),
            (Expr::Con(ctor, fields), Expr::Con(other, others)) => (ctor == other
                && !self.is_recursive(self.program.ctor(ctor).owner))
            .then(|| atoms(fields, others, read))?,
            (Expr::Call(called, args), Expr::Call(other, others)) => (called == other
                && (self.recognised.is_recognised(called) || self.shareable(called)))
            .then(|| atoms(args, others, read))?,
            (Expr::Match(on, arms), Expr::Match(other_on, others)) => {
                locals(on, other_on)?;
                let (arms, others) = (self.program.arms(arms), self.program.arms(others));
                (arms.len() == others.len()).then_some(())?;
                *read += 1;
                for (arm, other_arm) in arms.iter().zip(others) {
                    (arm.ctor == other_arm.ctor).then_some(())?;
                    *read += 2;
                    self.bodies_alike((arm.body, one.base), (other_arm.body, other.base), read)?;
                }
                Some(())
            }
            _ => None,
        }
    }

    fn bodies_alike(
        &self,
        (one, one_base): (Body, usize),
        (other, other_base): (Body, usize),
        read: &mut usize,
    ) -> Option<()> {
        let ones = self.program.bindings(one.bindings);
        let others = self.program.bindings(other.bindings);
        (ones.len() == others.len()).then_some(())?;
        let ones = ones.iter().chain([&one.tail]);
        for (&one, &other) in ones.zip(others.iter().chain([&other.tail])) {
            let shape = |id, base| Shape {
                expr: self.program.expr(id),
                base,
            };
            self.alike_within(shape(one, one_base), shape(other, other_base), read)?;
        }
        Some(())
    }

    fn shared_call(&self, scope: &Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        self.shared(&self.sharing(called, args)?, scope).map(Done)
    }

    fn evaluated_call(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        self.evaluated(Some(called), args, scope, |evaluator, args, budget| {
            evaluator.call(called, args, budget)
        })
        .map(Done)
    }

    fn inlined(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let body = self.callee(called, args)?;
        self.inline_depth += 1;
        let result = self.into(body, &mut Locals::of(args.to_vec()), scope);
        self.inline_depth -= 1;
        Some(Done(result))
    }

    fn call(&mut self, site: Called, scope: &mut Scope) -> Atom {
        let Called(called, args) = match rules::rewrite(site, |s| self.call_rule(scope, s)) {
            Ok(result) => return result,
            Err(site) => site,
        };
        let call = self.sharing(called, &args);
        let args = self.store_operands(&args);
        let value = self.push(Expr::Call(called, args), scope);
        if let Some(call) = call {
            let wrote = self.wrote(value).expect("a call just written");
            self.calls.insert(call, (value, wrote));
        }
        value
    }

    fn counted(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let (Some(SequenceOperation::Length), &[sequence]) =
            (self.recognised.sequences[called.index()], args)
        else {
            return None;
        };
        let Expr::Static(value) = self.written_as(sequence)? else {
            return None;
        };
        let value = super::single_field_constant(self.program, self.program.constant(value));
        let super::ConstantView::Spine(spine) = value.view() else {
            return None;
        };
        let length = u64::try_from(spine.length()).ok()?;
        self.number_of(called, length, scope).map(Done)
    }

    fn opened(
        &mut self,
        value: super::ConstId,
        scope: &mut Scope,
    ) -> Option<(super::CtorId, Vec<Atom>)> {
        let (ctor, fields) = self.known_fields(value)?;
        let atoms = fields
            .into_iter()
            .map(|field| self.push(Expr::Static(field), scope))
            .collect();
        Some((ctor, atoms))
    }

    /// A known value's constructor and its fields, each a known value.
    fn known_fields(
        &mut self,
        value: super::ConstId,
    ) -> Option<(super::CtorId, Vec<super::ConstId>)> {
        let constant = self.program.constant(value);
        let ctor = constant.constructor();
        let owner = constant.owner();
        let fields: Vec<_> = match constant.view() {
            super::ConstantView::Constructor(view) => {
                let mut budget = Budget::new(FoldLimits::default());
                let fields = view.fields_within(&mut budget).ok()?;
                fields
                    .into_iter()
                    .map(|field| field.to_owned(&mut budget))
                    .collect::<Result<Vec<_>, _>>()
                    .ok()?
                    .into_iter()
                    .map(|value| self.program.intern_owned(&value))
                    .collect()
            }
            super::ConstantView::Natural(number) => {
                let number = number.to_biguint();
                if number == num_bigint::BigUint::default() {
                    Vec::new()
                } else {
                    let before = number - 1u8;
                    vec![self.program.intern_natural(owner, &before).ok()?]
                }
            }
            super::ConstantView::Spine(_) => return None,
        };
        Some((ctor, fields))
    }

    /// The arm binds no fields, so its local levels already match the insertion
    /// point.
    fn spliced(&mut self, body: Body, scope: &mut Scope) -> Atom {
        for &binding in &self.program.bindings(body.bindings).to_vec() {
            self.bind(binding, scope);
        }
        match self.program.expr(body.tail) {
            Expr::Atom(atom) => atom,
            tail => self.push(tail, scope),
        }
    }
    fn known_as<T>(
        &mut self,
        atom: Atom,
        ctor: super::CtorId,
        fields: &[Atom],
        write: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let level = atom.0.index();
        let Some(&before) = self.written.get(level) else {
            return write(self);
        };
        let fields = self.program.terms.store_atoms(fields.iter().copied());
        let known = self.program.terms.push(Expr::Con(ctor, fields));
        self.written[level] = Some(known);
        if let Some(before) = before {
            self.shadowed.push((level, before));
        }
        let written = write(self);
        if before.is_some() {
            self.shadowed.pop();
        }
        if let Some(entry) = self.written.get_mut(level) {
            *entry = before;
        }
        written
    }

    /// What follows a length check reads the checked length, which is the
    /// same number known to fit, so the number is not held unbounded past it.
    fn read_checked(&self, locals: &mut Locals, value: Atom) {
        let Some(Expr::Call(called, args)) = self.written_as(value) else {
            return;
        };
        if !super::split::as_length(self.program, called) {
            return;
        }
        let unchecked = self.program.atoms(args)[0];
        locals.replace(unchecked, value);
    }

    /// Whether `atom` is a length checked before. In an arm of a match on it,
    /// what wrote it stands behind the constructor it has there.
    fn is_checked_length(&self, atom: Atom) -> bool {
        let shadowed = self.shadowed.iter();
        let shadowed = shadowed.filter(|(level, _)| *level == atom.0.index());
        self.wrote(atom)
            .into_iter()
            .chain(shadowed.map(|&(_, wrote)| wrote))
            .any(|wrote| match self.program.expr(wrote) {
                Expr::Static(_) => true,
                Expr::Call(called, _) => super::split::as_length(self.program, called),
                _ => false,
            })
    }

    /// Keep argument bindings so simplifying a call preserves eager evaluation.
    fn identity(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        if super::split::as_length(self.program, called) && self.is_checked_length(args[0]) {
            return Some(Done(args[0]));
        }
        if let Some(op) = self.recognised.sequences[called.index()] {
            return self.sequence_identity(op, called, args, scope).map(Done);
        }
        let (op, &[a, b]) = (self.op(called)?, args) else {
            return None;
        };
        let (x, y) = (self.small(a), self.small(b));
        Some(Done(match op {
            Add | Or | Xor if x == Some(0) => b,
            Add | Monus | Mod | Or | Xor if y == Some(0) => a,
            Mul if x == Some(1) => b,
            Mul | Div | Pow if y == Some(1) => a,
            And | Or if a == b => a,
            Monus if x == Some(0) => self.number_of(called, 0, scope)?,
            Monus | Xor if a == b => self.number_of(called, 0, scope)?,
            Mul | Div | And if x == Some(0) || y == Some(0) => self.number_of(called, 0, scope)?,
            Mod if x == Some(0) || y == Some(1) || a == b => self.number_of(called, 0, scope)?,
            Mod if self.remainder_by(a, b) => a,
            Equals { yes, .. } if a == b => self.nullary(yes, scope),
            LessThan { no, .. } if a == b || y == Some(0) => self.nullary(no, scope),
            // Division by zero prevents simplifying `x / x` to one.
            _ => return None,
        }))
    }

    fn sequence_identity(
        &mut self,
        op: SequenceOperation,
        called: FnId,
        args: &[Atom],
        scope: &mut Scope,
    ) -> Option<Atom> {
        use SequenceOperation::{Drop, Length, Prepend, Replace, ReverseOnto, Take};
        let params = self.program.params(called).to_vec();
        let empty = |at: usize| self.empty(args[at], params[at]);
        Some(match op {
            ReverseOnto | Prepend if empty(0) => args[1],
            Prepend if empty(1) => args[0],
            ReverseOnto => return self.short_reverse(called, args, scope),
            Drop if self.small(args[1]) == Some(0) => args[0],
            Drop | Take | Replace if empty(0) => args[0],
            Replace => return self.overwritten(called, args, scope),
            Length if empty(0) => self.number_of(called, 0, scope)?,
            _ => return None,
        })
    }

    /// Two writes to the same position have the effect of the last alone,
    /// even out of bounds.
    fn overwritten(&mut self, called: FnId, args: &[Atom], scope: &mut Scope) -> Option<Atom> {
        let &[list, at, value] = args else {
            return None;
        };
        let Expr::Call(first, inputs) = self.written_as(list)? else {
            return None;
        };
        let &[original, place, _] = self.program.atoms(inputs) else {
            return None;
        };
        if called != first || at != place || self.shadowed.iter().any(|&(i, _)| i > list.0.index())
        {
            return None;
        }
        Some(self.emit(called, &[original, at, value], scope))
    }

    fn empty(&self, atom: Atom, ty: super::TypeId) -> bool {
        let Some(crate::sequence::SequenceConstructors { empty: nil, .. }) =
            super::sequence::sequence(self.program, ty)
        else {
            return false;
        };
        match self.written_as(atom) {
            Some(Expr::Con(ctor, _)) => ctor == nil,
            Some(Expr::Static(value)) => self.program.constant(value).constructor() == nil,
            _ => false,
        }
    }

    fn one_less(&self, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let (Monus, &[atom, by]) = (self.op(called)?, args) else {
            return None;
        };
        let Expr::Con(ctor, fields) = self
            .written_as(atom)
            .filter(|_| self.small(by) == Some(1))?
        else {
            return None;
        };
        let owner = self.program.ctor(ctor).owner;
        let (_, step) = super::arithmetic::natural(self.program, owner)?;
        (ctor == step && self.program.function(called).result == owner)
            .then(|| Done(self.program.atoms(fields)[0]))
    }

    fn small(&self, atom: Atom) -> Option<u8> {
        match self.written_as(atom)? {
            Expr::Static(value) => {
                let super::ConstantView::Natural(number) = self.program.constant(value).view()
                else {
                    return None;
                };
                u8::try_from(number.try_u64().ok()?)
                    .ok()
                    .filter(|&n| n <= 1)
            }
            Expr::Con(ctor, fields) => {
                let owner = self.program.ctor(ctor).owner;
                let (nil, _) = super::arithmetic::natural(self.program, owner)?;
                if ctor == nil {
                    Some(0)
                } else {
                    (self.small(self.program.atoms(fields)[0]) == Some(0)).then_some(1)
                }
            }
            Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => None,
        }
    }

    /// Truncating monus at zero and defining division by zero as zero make the
    /// nested monus and quotient identities total.
    fn chained(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let (op @ (Monus | Div), &[inner, outer]) = (self.op(called)?, args) else {
            return None;
        };
        self.constant(scope, outer)?;
        let BinaryCall {
            operation: inner_op,
            operands: [dynamic, inner_constant],
            ..
        } = self.op_call(scope, inner)?;
        self.constant(scope, inner_constant)
            .filter(|_| inner_op == op)?;
        let combine = if op == Monus { Add } else { Mul };
        let combined = self.calculate(combine, called, inner_constant, outer, scope)?;
        Some(Again(Called(called, vec![dynamic, combined])))
    }

    /// `(x + a) monus b` is `x + (a - b)` where `a` is at least `b`, since
    /// the sum is then never below what is taken, and `x monus (b - a)`
    /// where it is less, which stops at zero exactly where the sum would.
    fn offset(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let (Monus, &[sum, by]) = (self.op(called)?, args) else {
            return None;
        };
        let BinaryCall {
            callee: add,
            operation: Add,
            operands: [left, right],
        } = self.op_call(scope, sum)?
        else {
            return None;
        };
        let ConstantOperand {
            dynamic, constant, ..
        } = self.one_constant(scope, left, right)?;
        let result = self.program.function(called).result;
        if self.program.function(add).result != result {
            return None;
        }
        let (added, taken) = (self.number(scope, constant)?, self.number(scope, by)?);
        Some(Again(if added >= taken {
            let rest = self.calculate(Monus, called, constant, by, scope)?;
            Called(add, vec![dynamic, rest])
        } else {
            let rest = self.calculate(Monus, called, by, constant, scope)?;
            Called(called, vec![dynamic, rest])
        }))
    }

    /// Division by zero is zero and leaves the whole remainder, so a number
    /// is always its quotient's multiple and its remainder.
    fn divided(&self, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let (op @ (Add | Monus), &[left, right]) = (self.op(called)?, args) else {
            return None;
        };
        let result = self.program.function(called).result;
        if op == Monus {
            let (number, by) = self.floored(right)?;
            let params = self.program.params(called);
            let modulo = self
                .recognised
                .operation_over(self.program, Mod, params, result)
                .filter(|_| number == left)?;
            return Some(Again(Called(modulo, vec![number, by])));
        }
        [(left, right), (right, left)]
            .into_iter()
            .find_map(|(rest, floor)| {
                let (number, by) = self.floored(floor)?;
                let BinaryCall {
                    callee,
                    operation: Mod,
                    operands,
                } = self.known_operation(rest)?
                else {
                    return None;
                };
                (operands == [number, by] && self.program.params(callee)[0] == result)
                    .then_some(Done(number))
            })
    }

    /// The number and divisor of `number / divisor * divisor`.
    fn floored(&self, atom: Atom) -> Option<(Atom, Atom)> {
        let BinaryCall {
            operation: Mul,
            operands: [left, right],
            ..
        } = self.known_operation(atom)?
        else {
            return None;
        };
        [(left, right), (right, left)]
            .into_iter()
            .find_map(|(quotient, by)| match self.known_operation(quotient)? {
                BinaryCall {
                    operation: Div,
                    operands: [number, divisor],
                    ..
                } if divisor == by => Some((number, by)),
                _ => None,
            })
    }

    fn known_operation(&self, atom: Atom) -> Option<BinaryCall> {
        self.operation(self.written_as(atom)?)
    }

    /// Recognition proves both nested calls are pure and total, so combining
    /// constants preserves observable work.
    fn associated(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let (op @ (Add | Mul), &[left, right]) = (self.op(called)?, args) else {
            return None;
        };
        let ConstantOperand {
            dynamic: inner,
            constant,
            side,
        } = self.one_constant(scope, left, right)?;
        let commuted = matches!(side, ConstantSide::Left)
            .then(|| Again(Called(called, vec![inner, constant])));
        let Some(BinaryCall {
            operation: inner_op,
            operands: [l, r],
            ..
        }) = self.op_call(scope, inner)
        else {
            return commuted;
        };
        if inner_op != op {
            return commuted;
        }
        let ConstantOperand {
            dynamic,
            constant: inner_constant,
            ..
        } = self.one_constant(scope, l, r)?;
        let combined = self.calculate(op, called, constant, inner_constant, scope)?;
        Some(Again(Called(called, vec![dynamic, combined])))
    }

    fn calculate(
        &mut self,
        op: Operation,
        called: FnId,
        left: Atom,
        right: Atom,
        scope: &mut Scope,
    ) -> Option<Atom> {
        let (left, right) = (self.constant(scope, left)?, self.constant(scope, right)?);
        let budget = &mut self.budget;
        let left = self.program.constant(left).to_owned(budget).ok()?;
        let right = self.program.constant(right).to_owned(budget).ok()?;
        let value = Evaluator {
            program: self.program,
            operations: &self.recognised.operations,
        }
        .arithmetic(
            op,
            self.program.function(called).result,
            [&left, &right],
            budget,
        )
        .ok()?;
        let value = self.program.intern_owned(&value);
        Some(self.push(Expr::Static(value), scope))
    }

    /// Evaluate on known `args`, remembering a call of `called` by its
    /// values.
    fn evaluated(
        &mut self,
        called: Option<FnId>,
        args: &[Atom],
        scope: &mut Scope,
        evaluate: impl FnOnce(&Evaluator, Vec<OwnedConstant>, &mut Budget) -> Evaluation,
    ) -> Option<Atom> {
        if !self.rules.evaluates() || self.budget.remaining == 0 {
            return None;
        }
        let known = args
            .iter()
            .map(|&atom| self.known(atom))
            .collect::<Option<Vec<_>>>()?;
        let key = called.map(|called| (called, known.clone()));
        let evaluated = match key.as_ref().and_then(|key| self.evaluations.get(key)) {
            Some(&Evaluated::Value(value)) => Evaluated::Value(value),
            Some(&Evaluated::Declined(declined))
                if self.budget.remaining <= declined.saturating_mul(2) =>
            {
                return None;
            }
            _ => self.evaluate_known(called, known, evaluate),
        };
        if let Some(key) = key {
            self.evaluations.insert(key, evaluated);
        }
        match evaluated {
            Evaluated::Value(value) => Some(self.push(Expr::Static(value), scope)),
            Evaluated::Declined(_) => None,
        }
    }

    /// The value of `evaluate` on `known` values, unless it is out of
    /// reach or larger than the code it would replace (see [`outgrows`]).
    fn evaluate_known(
        &mut self,
        called: Option<FnId>,
        known: Vec<super::ConstId>,
        evaluate: impl FnOnce(&Evaluator, Vec<OwnedConstant>, &mut Budget) -> Evaluation,
    ) -> Evaluated {
        let given = self.budget.remaining;
        let evaluator = Evaluator {
            program: self.program,
            operations: &self.recognised.operations,
        };
        let mut given_bytes = 0;
        let evaluation = self.budget.evaluate(|budget| {
            let values = known
                .into_iter()
                .map(|value| evaluator.program.constant(value).to_owned(budget))
                .collect::<Result<Vec<_>, _>>()?;
            given_bytes = values.iter().map(OwnedConstant::encoded_len).sum();
            evaluate(&evaluator, values, budget)
        });
        match evaluation {
            Ok(value)
                if outgrows(
                    value.encoded_len(),
                    given_bytes,
                    called
                        .and_then(|called| self.program.function(called).body())
                        .map_or(0, |body| self.program.code_size(body)),
                ) =>
            {
                // One the program holds already costs it nothing more.
                self.program
                    .find_owned(&value)
                    .map_or(Evaluated::Declined(u64::MAX), Evaluated::Value)
            }
            Ok(value) => Evaluated::Value(self.program.intern_owned(&value)),
            Err(CannotFold::Limit(_)) => Evaluated::Declined(given),
            Err(CannotFold::DynamicInput | CannotFold::ExternalCall) => {
                Evaluated::Declined(u64::MAX)
            }
        }
    }

    /// Evaluate a match on a known sequence as a whole to avoid copying all but
    /// the first element.
    fn evaluated_match(
        &mut self,
        scope: &mut Scope,
        locals: &Locals,
        &Matching { id, scrutinee, .. }: &Matching,
    ) -> Option<MatchStep> {
        if self.budget.remaining == 0 {
            return None;
        }
        self.known(scrutinee)?;
        let mut read = vec![false; locals.len()];
        for expr in super::walk::nested(self.program, [id]) {
            for atom in super::walk::operands(self.program, expr) {
                if let Some(read) = read.get_mut(atom.0.index()) {
                    *read = true;
                }
            }
        }
        let known: Vec<_> = locals
            .iter()
            .zip(read)
            .map(|(atom, read)| self.known(atom).filter(|_| read))
            .collect();
        let evaluator = Evaluator {
            program: self.program,
            operations: &self.recognised.operations,
        };
        let value = self.budget.evaluate(|budget| {
            let mut env = Vec::with_capacity(known.len());
            for value in known {
                env.push(match value {
                    Some(value) => Ok(evaluator.program.constant(value).to_owned(budget)?),
                    None => Err(CannotFold::DynamicInput),
                });
            }
            evaluator.expr(id, env, budget)
        });
        let value = value.ok()?;
        let value = self.program.intern_owned(&value);
        Some(Done(self.push(Expr::Static(value), scope)))
    }

    /// Purity and totality let equal operands identify equivalent calls.
    fn sharing(&self, called: FnId, args: &[Atom]) -> Option<Call> {
        if !self.rules.shares_calls()
            || !(self.recognised.is_recognised(called) || self.shareable(called))
        {
            return None;
        }
        let mut operands: Vec<_> = args
            .iter()
            .map(|&atom| {
                self.known(atom)
                    .map_or_else(|| Operand::Local(atom.0.index()), Operand::Value)
            })
            .collect();
        if matches!(
            self.recognised.operations[called.index()],
            Some(Add | Mul | And | Or | Xor | Equals { .. })
        ) {
            operands.sort();
        }
        Some(Call(called, operands))
    }

    fn shared(&self, call: &Call, scope: &Scope) -> Option<Atom> {
        let &(atom, wrote) = self.calls.get(call)?;
        self.stands(atom, wrote, scope).then_some(atom)
    }

    /// Equal branches can share a subtree at every depth. Keep linear
    /// builders separate so each buffer can still grow in place.
    fn shareable(&self, called: FnId) -> bool {
        let result = self.program.function(called).result;
        self.pure.get(called.index()) == Some(&true)
            && (!self.is_recursive(result) || self.program.branches(result))
    }

    fn is_recursive(&self, ty: super::TypeId) -> bool {
        !matches!(
            super::type_shape(self.program, ty),
            super::TypeShape::Natural { .. }
        ) && self
            .program
            .ctors(ty)
            .iter()
            .any(|ctor| self.program.types_of(ctor.fields).contains(&ty))
    }

    fn stands(&self, atom: Atom, wrote: ExprId, scope: &Scope) -> bool {
        let level = atom.0.index();
        level < scope.level && self.written.get(level) == Some(&Some(wrote))
            || self.shadowed.contains(&(level, wrote))
    }

    /// Folding successive pushes copies the sequence at each step and spends
    /// quadratic work on one constant.
    fn long_push(&self, ctor: super::CtorId, fields: &[Atom]) -> bool {
        let owner = self.program.ctor(ctor).owner;
        let super::TypeShape::Sequence {
            push, recursive, ..
        } = super::type_shape(self.program, owner)
        else {
            return false;
        };
        ctor == push
            && self
                .known(fields[recursive])
                .is_some_and(|rest| self.program.constant(rest).encoded_len() > LONG_REST)
    }

    fn known(&self, atom: Atom) -> Option<super::ConstId> {
        let Expr::Static(value) = self.written_as(atom)? else {
            return None;
        };
        Some(value)
    }

    fn constant(&self, scope: &Scope, atom: Atom) -> Option<super::ConstId> {
        let Expr::Static(value) = self.program.expr(self.wrote_within(scope, atom)?) else {
            return None;
        };
        Some(value)
    }

    /// Addition and multiplication commute with reduction modulo a power of
    /// two, which keeps intermediates narrow. Other moduli would add divisions.
    fn reduced(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let (Mod, &[dividend, modulus]) = (self.op(called)?, args) else {
            return None;
        };
        self.number(scope, modulus)
            .filter(|m| m.is_power_of_two())?;
        let BinaryCall {
            callee: inner,
            operation: Add | Mul,
            operands: [left, right],
        } = self.op_call(scope, dividend)?
        else {
            return None;
        };
        if self.within(scope, left, modulus) && self.within(scope, right, modulus) {
            return None;
        }
        let low = self.remainder(called, left, modulus, scope);
        let high = if left == right {
            low
        } else {
            self.remainder(called, right, modulus, scope)
        };
        let sum = self.call(Called(inner, vec![low, high]), scope);
        Some(Again(Called(called, vec![sum, modulus])))
    }

    fn remainder(&mut self, called: FnId, side: Atom, modulus: Atom, scope: &mut Scope) -> Atom {
        if self.within(scope, side, modulus) {
            side
        } else {
            self.call(Called(called, vec![side, modulus]), scope)
        }
    }

    /// Exclude already reduced operands to prevent nested reductions and
    /// already small constants to avoid widening them for the reduction.
    fn within(&self, scope: &Scope, atom: Atom, modulus: Atom) -> bool {
        let reduced = matches!(self.op_call(scope, atom), Some(BinaryCall { operation: Mod, operands: [_, m], .. }) if m == modulus);
        let under = (self.number(scope, atom))
            .zip(self.number(scope, modulus))
            .is_some_and(|(value, limit)| value < limit);
        reduced || under
    }

    fn number(&self, scope: &Scope, atom: Atom) -> Option<u64> {
        let value = self.constant(scope, atom)?;
        let super::ConstantView::Natural(number) = self.program.constant(value).view() else {
            return None;
        };
        number.try_u64().ok()
    }

    fn op(&self, called: FnId) -> Option<Operation> {
        self.recognised.operations[called.index()]
    }

    fn op_call(&self, scope: &Scope, atom: Atom) -> Option<BinaryCall> {
        self.operation(self.program.expr(self.wrote_within(scope, atom)?))
    }

    fn operation(&self, expr: Expr) -> Option<BinaryCall> {
        let Expr::Call(called, args) = expr else {
            return None;
        };
        let &[a, b] = self.program.atoms(args) else {
            return None;
        };
        Some(BinaryCall {
            callee: called,
            operation: self.op(called)?,
            operands: [a, b],
        })
    }

    fn one_constant(&self, scope: &Scope, a: Atom, b: Atom) -> Option<ConstantOperand> {
        match (self.constant(scope, a), self.constant(scope, b)) {
            (Some(_), None) => Some(ConstantOperand {
                dynamic: b,
                constant: a,
                side: ConstantSide::Left,
            }),
            (None, Some(_)) => Some(ConstantOperand {
                dynamic: a,
                constant: b,
                side: ConstantSide::Right,
            }),
            _ => None,
        }
    }

    fn number_of(&mut self, called: FnId, n: u64, scope: &mut Scope) -> Option<Atom> {
        let result = self.program.function(called).result;
        let number = self.program.intern_number(result, n).ok()?;
        Some(self.push(Expr::Static(number), scope))
    }

    fn written_as(&self, atom: Atom) -> Option<Expr> {
        Some(self.program.expr(self.wrote(atom)?))
    }

    fn wrote(&self, atom: Atom) -> Option<ExprId> {
        *self.written.get(atom.0.index())?
    }

    /// [`Self::wrote`], for a binding of the body being written itself.
    fn wrote_within(&self, scope: &Scope, atom: Atom) -> Option<ExprId> {
        (atom.0.index() >= scope.base).then(|| self.wrote(atom))?
    }

    fn remainder_by(&self, atom: Atom, modulus: Atom) -> bool {
        let Some(Expr::Call(called, args)) = self.written_as(atom) else {
            return false;
        };
        self.op(called) == Some(Mod) && self.program.atoms(args).get(1) == Some(&modulus)
    }

    fn emit(&mut self, called: FnId, args: &[Atom], scope: &mut Scope) -> Atom {
        let args = self.store_operands(args);
        self.push(Expr::Call(called, args), scope)
    }

    fn nullary(&mut self, ctor: super::CtorId, scope: &mut Scope) -> Atom {
        self.push(Expr::Con(ctor, Range::default()), scope)
    }

    fn store_operands(&mut self, atoms: &[Atom]) -> Range {
        self.program.terms.store_atoms(atoms.iter().copied())
    }

    fn push(&mut self, expr: Expr, scope: &mut Scope) -> Atom {
        let id = self.program.terms.push(expr);
        self.bind(id, scope)
    }

    fn bind(&mut self, binding: ExprId, scope: &mut Scope) -> Atom {
        let value = Atom(Local::at(scope.level));
        self.written.truncate(scope.level);
        self.written.push(Some(binding));
        scope.level += 1;
        value
    }

    fn callee(&mut self, called: FnId, args: &[Atom]) -> Option<Body> {
        if self.recognised.is_recognised(called) {
            return None;
        }
        if self.inlining.as_ref()?.breaks_cycle(called) {
            let body = self.short_fold(called, args)?;
            self.inlining
                .as_mut()?
                .callee(self.program, called, self.inline_depth)?;
            return Some(body);
        }
        self.inlining
            .as_mut()?
            .callee(self.program, called, self.inline_depth)
    }

    fn args(&self, args: Range, locals: &Locals) -> Vec<Atom> {
        self.program
            .atoms(args)
            .iter()
            .map(|&a| locals.read(a))
            .collect()
    }
}
