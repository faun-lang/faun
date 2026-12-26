//! Structural normalization substitutes aliases while preserving eager
//! bindings. Expansion follows the policy in `inline`. Both preserve recognized
//! arithmetic equations.
//!
//! Match composition requires each downstream arm to be reached from at most
//! one upstream arm, so composition never duplicates a body.

mod arms;
mod locals;
mod matches;
mod semantic;

use super::pure::Pure;
use std::rc::Rc;

use self::locals::{Locals, Mark};
use super::program::FunctionBody;
use rustc_hash::FxHashMap as HashMap;

use super::Operation::{Add, And, Div, Equals, LessThan, Mod, Monus, Mul, Or, Pow, Xor};
use super::budget::{Budget, FoldLimits, outgrows};
use super::constant::{DecodedConstructor, OwnedConstant};
use super::evaluate::{CannotFold, Evaluation, Evaluator};
use super::inline::{InlineLimits, Inlining};
use super::recognised::Recognised;
use super::rules::{self, Step::Again, Step::Done};
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Intrinsic, Operation, Program, Range, SequenceOperation,
};

/// The longest shape of a match worth looking up.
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
    /// Repeating what follows a match in its arms, where [`arms`] says to.
    Arms,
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
            Self::Inline | Self::Arms | Self::Simplify | Self::Reread => true,
            _ => false,
        }
    }

    const fn evaluates(self) -> bool {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Fold => true,
            Self::Simplify | Self::Reread => true,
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

pub(super) fn inline_with_identities(program: &mut Program, limits: InlineLimits) {
    super::sequence::write_appends(program);
    let inlining = Inlining::new(program, limits);
    let rules = Rules::Inline;
    rewrite(program, inlining, rules, FoldLimits::default(), None);
    let choosing = arms::choosing(program);
    if !choosing.is_empty() {
        let rules = Rules::Arms;
        rewrite(program, None, rules, FoldLimits::default(), Some(&choosing));
    }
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
        let recognised = program.recognised();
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

/// Move what follows a match of one arm into the arm, in `changed`, as every
/// rewrite does for a match it is given. Inlining writes new ones.
pub(super) fn float(program: &mut Program, changed: &[FnId]) {
    if !changed.is_empty() {
        let rules = Rules::Recognition;
        rewrite(program, None, rules, FoldLimits::default(), Some(changed));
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
    let mut locals = Locals::default();
    for id in order {
        if rewrite.recognised.is_recognised(id) {
            continue;
        }
        let Some(body) = rewrite.program.function(id).body() else {
            continue;
        };
        if let Some(inlining) = &mut rewrite.inlining {
            inlining.begin_function();
        }
        rewrite.budget.begin_definition();
        rewrite.arms_of = matches!(rules, Rules::Arms).then_some(id);
        let count = rewrite.program.params(id).len();
        rewrite.written.clear();
        rewrite.calls.clear();
        rewrite.shapes.clear();
        if rewrite.rules.reads_through() {
            rewrite.sole_readers.find(rewrite.program, body, count);
        }
        locals.reset(count);
        let body = rewrite.body(body, &mut locals, count);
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
    fn call_rule(
        &mut self,
        scope: &mut Scope,
        site: &Called,
        pending: &mut Option<Call>,
    ) -> Option<Step> {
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
        if let Some(step) = self.inlined(scope, site) {
            return Some(step);
        }
        let (called, args) = site.parts();
        let key = self.sharing(called, args);
        if let Some(atom) = key.as_ref().and_then(|key| self.shared(key, scope)) {
            return Some(Done(atom));
        }
        if self.rules.simplifies()
            && self.op(called).is_some()
            && let Some(step) = self
                .chained(scope, site)
                .or_else(|| self.offset(scope, site))
                .or_else(|| self.divided(site))
                .or_else(|| self.associated(scope, site))
                .or_else(|| self.reduced(scope, site))
        {
            return Some(step);
        }
        // Only the site that survives rewriting needs an entry in the table.
        *pending = key;
        None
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
    pure: Pure,
    /// The matches of the definition being rewritten that are the only
    /// reader of what they take apart, in the passes that read through.
    sole_readers: super::walk::Readers,
    /// Reuse each inlined body's local map once the call returns.
    available: Vec<Locals>,
    /// The definition being rewritten, where [`arms`] repeats what follows a
    /// match.
    arms_of: Option<FnId>,
    /// Whether what is being written is an arm read through to.
    reading_through: bool,
    shapes: HashMap<Vec<usize>, (Atom, ExprId)>,
    /// A constructor refined by an arm still has its original binding identity.
    shadowed: Vec<(usize, ExprId)>,
}

/// What is left of a body from a binding on, with the locals it reads.
#[derive(Clone, Copy)]
struct Rest {
    body: Body,
    from: usize,
    before: Mark,
    /// Whether each way through the matches before it repeats it.
    repeated: bool,
}

#[derive(Clone, Copy)]
enum Evaluated {
    Value(super::ConstId),
    /// Declined when given this much work. Only twice as much is worth
    /// trying again: a little more seldom finishes what ran out.
    Declined(u64),
}

/// Keep common arities inline both while rewriting and in the sharing table.
#[derive(PartialEq, Eq, Hash)]
enum Arguments<T> {
    One([T; 1]),
    Two([T; 2]),
    Other(Vec<T>),
}

impl<T> Arguments<T> {
    fn mapped(args: &[Atom], map: impl Fn(Atom) -> T) -> Self {
        match *args {
            [a] => Self::One([map(a)]),
            [a, b] => Self::Two([map(a), map(b)]),
            _ => Self::Other(args.iter().copied().map(map).collect()),
        }
    }
}

pub(super) struct Called(FnId, Arguments<Atom>);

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
    const fn binary(called: FnId, a: Atom, b: Atom) -> Self {
        Self(called, Arguments::Two([a, b]))
    }

    fn parts(&self) -> (FnId, &[Atom]) {
        let args: &[Atom] = match &self.1 {
            Arguments::One(args) => args,
            Arguments::Two(args) => args,
            Arguments::Other(args) => args,
        };
        (self.0, args)
    }
}

type Step = rules::Step<Called, Atom>;

pub(super) struct Matching {
    id: ExprId,
    scrutinee: Atom,
    arms: Range,
}

type MatchStep = rules::Step<Matching, Atom>;

#[derive(PartialEq, Eq, Hash)]
struct Call(FnId, Arguments<Operand>);

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Operand {
    Local(super::Local),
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
            Rc::default()
        } else {
            program.recognised()
        };
        let pure = if rules.simplifies() || rules.reads_through() {
            Pure::of(program)
        } else {
            Pure::default()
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
            sole_readers: super::walk::Readers::default(),
            available: Vec::new(),
            arms_of: None,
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
        let bindings = self.written[level..scope.level]
            .iter()
            .map(|binding| binding.expect("a binding of the body"));
        self.program.terms.body_from(bindings, tail)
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
            let repeats = self.repeats_in_arms(body, at, locals.len());
            if let Some(arms) = repeats.or_else(|| self.floats(binding, locals, false)) {
                then.push(Rest {
                    body,
                    from: at + 1,
                    before: locals.mark(),
                    repeated: repeats.is_some(),
                });
                return self.floated(binding, arms, locals, &then, scope);
            }
            let value = self.expr(binding, locals, scope);
            self.read_checked(locals, value);
            locals.push(value);
        }
        if let Some(rest) = then.last()
            && let Some(arms) = self.floats(body.tail, locals, rest.repeated)
        {
            return self.floated(body.tail, arms, locals, &then, scope);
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
        let Some(rest) = then.pop() else {
            return value;
        };
        locals.restore(rest.before);
        locals.push(value);
        self.rest_of(rest.body, rest.from, locals, scope, then)
    }

    /// The arms of `binding` where what follows it goes into them: its one
    /// arm, or each where that is `repeated`.
    fn floats(&self, binding: ExprId, locals: &Locals, repeated: bool) -> Option<Range> {
        let (value, arms) = self.program.expr(binding).matched()?;
        let one = self.program.arms(arms).len() == 1;
        ((one || repeated) && !self.decided(locals.read(value))).then_some(arms)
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
        arms: Range,
        locals: &mut Locals,
        then: &[Rest],
        scope: &mut Scope,
    ) -> Atom {
        let Expr::Match(value, _) = self.program.expr(binding) else {
            unreachable!("a floated binding is a match");
        };
        let scrutinee = locals.read(value);
        let before = locals.clone();
        let mut written = Vec::with_capacity(arms.range().len());
        for at in arms.range() {
            let arm = self.program.terms.arm(at);
            locals.clone_from(&before);
            let body = self.continued(scrutinee, arm, locals, then.to_vec(), scope);
            written.push(Arm { body, ..arm });
        }
        self.written.truncate(scope.level);
        let arms = self.program.terms.store_arms(&written);
        self.push(Expr::Match(scrutinee, arms), scope)
    }

    /// `arm` of a match on `scrutinee`, then each of `then`.
    fn continued(
        &mut self,
        scrutinee: Atom,
        arm: Arm,
        locals: &mut Locals,
        then: Vec<Rest>,
        scope: &Scope,
    ) -> Body {
        let fields = self.program.fields(arm.ctor).len();
        let taken: Vec<_> = (0..fields).map(|at| Atom::at(scope.level + at)).collect();
        self.written.truncate(scope.level);
        self.known_as(scrutinee, arm.ctor, &taken, |rewrite| {
            rewrite.body_with(scope.level + fields, |rewrite, arm_scope| {
                locals.extend(taken.iter().copied());
                let from = arm.body.bindings.range().start;
                rewrite.rest_of(arm.body, from, locals, arm_scope, then)
            })
        })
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
            Expr::Con(ctor, fields) if !self.rules.evaluates() => Expr::Con(
                ctor,
                self.program.terms.map_atoms(fields, |a| locals.read(a)),
            ),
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
                Expr::Con(ctor, self.program.terms.store_atoms(fields))
            }
            // Canonicalization runs before recognition, with no call rules.
            Expr::Call(called, args) if matches!(self.rules, Rules::Recognition) => Expr::Call(
                called,
                self.program.terms.map_atoms(args, |a| locals.read(a)),
            ),
            Expr::Call(called, args) => {
                let args = Arguments::mapped(self.program.atoms(args), |a| locals.read(a));
                return self.call(Called(called, args), scope);
            }
            Expr::Match(value, arms) => match self.match_site(id, value, arms, locals, scope) {
                Ok(rebuilt) => rebuilt,
                Err(result) => return result,
            },
        };
        self.share_or_push(expr, scope)
    }

    fn share_or_push(&mut self, expr: Expr, scope: &mut Scope) -> Atom {
        let Some(shape) = self.shape(expr, scope.level) else {
            return self.push(expr, scope);
        };
        if let Some(&(value, wrote)) = self.shapes.get(&shape)
            && self.stands(value, wrote, scope)
        {
            return value;
        }
        let value = self.push(expr, scope);
        let wrote = self.wrote(value).expect("a value just written");
        self.shapes.insert(shape, (value, wrote));
        value
    }

    /// Compare arm bindings relative to `base` so alpha-equivalent matches
    /// share a shape.
    fn shape(&self, expr: Expr, base: usize) -> Option<Vec<usize>> {
        if !self.rules.simplifies() || matches!(expr, Expr::Atom(_) | Expr::Static(_)) {
            return None;
        }
        let mut shape = Vec::with_capacity(16);
        self.shaped(expr, base, &mut shape)?;
        Some(shape)
    }

    fn shaped(&self, expr: Expr, base: usize, shape: &mut Vec<usize>) -> Option<()> {
        // Matches nested to any depth would each be written out whole.
        (shape.len() <= MOST_SHARED).then_some(())?;
        let local = |atom: Atom| {
            let level = atom.0.index();
            level
                .checked_sub(base)
                .map_or(level * 2, |past| past * 2 + 1)
        };
        let atoms = |shape: &mut Vec<usize>, range| {
            let atoms = self.program.atoms(range);
            shape.push(atoms.len());
            shape.extend(atoms.iter().map(|&atom| local(atom)));
        };
        match expr {
            Expr::Atom(atom) => shape.extend([0, local(atom)]),
            Expr::Static(value) => shape.extend([1, value.index()]),
            Expr::Con(ctor, fields) => {
                (!self.is_recursive(self.program.ctor(ctor).owner)).then_some(())?;
                shape.extend([2, ctor.index()]);
                atoms(shape, fields);
            }
            Expr::Call(called, args) => {
                (self.recognised.is_recognised(called) || self.shareable(called)).then_some(())?;
                shape.extend([3, called.index()]);
                atoms(shape, args);
            }
            Expr::Match(on, arms) => {
                let arms = self.program.arms(arms);
                shape.extend([4, local(on), arms.len()]);
                for arm in arms {
                    shape.push(arm.ctor.index());
                    self.shaped_body(arm.body, base, shape)?;
                }
            }
        }
        Some(())
    }

    fn shaped_body(&self, body: Body, base: usize, shape: &mut Vec<usize>) -> Option<()> {
        let bindings = self.program.bindings(body.bindings);
        shape.push(bindings.len());
        for &binding in bindings {
            self.shaped(self.program.expr(binding), base, shape)?;
        }
        self.shaped(self.program.expr(body.tail), base, shape)
    }

    fn evaluated_call(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        // Whatever else is worth evaluating was, when it was simplified.
        if matches!(self.rules, Rules::Reread) && !self.recognised.is_recognised(called) {
            return None;
        }
        self.evaluated(Some(called), args, scope, |evaluator, args, budget| {
            evaluator.call(called, args, budget)
        })
        .map(Done)
    }

    fn inlined(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let body = self.callee(called, args)?;
        self.inline_depth += 1;
        let mut locals = self.available.pop().unwrap_or_default();
        locals.reset(0);
        locals.extend(args.iter().copied());
        let result = self.into(body, &mut locals, scope);
        self.available.push(locals);
        self.inline_depth -= 1;
        Some(Done(result))
    }

    fn call(&mut self, site: Called, scope: &mut Scope) -> Atom {
        let mut pending = None;
        let site = match rules::rewrite(site, |s| self.call_rule(scope, s, &mut pending)) {
            Ok(result) => return result,
            Err(site) => site,
        };
        // Running out of fuel can leave a final site that no rule saw.
        let (called, args) = site.parts();
        let call = pending.or_else(|| self.sharing(called, args));
        let args = self.store_operands(args);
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
            (self.recognised.sequence(called), args)
        else {
            return None;
        };
        let value = self.written_as(sequence)?.constant()?;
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

    /// Returns the constructor and fields of a known value. A long list isn't
    /// split, because each of its fields would be a copy.
    fn known_fields(
        &mut self,
        value: super::ConstId,
    ) -> Option<(super::CtorId, Vec<super::ConstId>)> {
        let constant = self.program.constant(value);
        if matches!(constant.view(), super::ConstantView::Spine(_))
            && constant.encoded_len() > LONG_REST
        {
            return None;
        }
        let mut budget = Budget::new(FoldLimits::default());
        let DecodedConstructor { ctor, fields } = constant.parts(&mut budget).ok()?;
        let fields = fields.iter().map(|field| self.program.intern_owned(field));
        Some((ctor, fields.collect()))
    }

    /// The arm binds no fields, so its local levels already match the insertion
    /// point.
    fn spliced(&mut self, body: Body, scope: &mut Scope) -> Atom {
        for at in body.bindings.range() {
            self.bind(self.program.terms.binding(at), scope);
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
        if self.program.intrinsic(called) != Some(Intrinsic::AsLength) {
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
                Expr::Call(called, _) => {
                    self.program.intrinsic(called) == Some(Intrinsic::AsLength)
                }
                _ => false,
            })
    }

    /// Keep argument bindings so simplifying a call preserves eager evaluation.
    fn identity(&mut self, scope: &mut Scope, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        if self.program.intrinsic(called) == Some(Intrinsic::AsLength)
            && self.is_checked_length(args[0])
        {
            return Some(Done(args[0]));
        }
        if let Some(op) = self.recognised.sequence(called) {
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
            Prepend => return self.one_joined(called, args, scope),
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
        let (first, inputs) = self.written_as(list)?.call()?;
        let [original, place, _] = self.program.operands(inputs)?;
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
        Some(Again(Called::binary(called, dynamic, combined)))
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
            Called::binary(add, dynamic, rest)
        } else {
            let rest = self.calculate(Monus, called, by, constant, scope)?;
            Called::binary(called, dynamic, rest)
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
            return Some(Again(Called::binary(modulo, number, by)));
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
            .then(|| Again(Called::binary(called, inner, constant)));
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
        Some(Again(Called::binary(called, dynamic, combined)))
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
            recognised: &self.recognised,
        }
        .arithmetic(
            op,
            self.program.function(called).result,
            &[left, right],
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
        let evaluated = if let Some(id) = called {
            let key = (id, known);
            match self.evaluations.get(&key) {
                Some(&Evaluated::Value(value)) => Evaluated::Value(value),
                Some(&Evaluated::Declined(declined))
                    if self.budget.remaining <= declined.saturating_mul(2) =>
                {
                    return None;
                }
                _ => {
                    let result = self.evaluate_known(called, &key.1, evaluate);
                    self.evaluations.insert(key, result);
                    result
                }
            }
        } else {
            self.evaluate_known(called, &known, evaluate)
        };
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
        known: &[super::ConstId],
        evaluate: impl FnOnce(&Evaluator, Vec<OwnedConstant>, &mut Budget) -> Evaluation,
    ) -> Evaluated {
        let given = self.budget.remaining;
        let evaluator = Evaluator {
            program: self.program,
            recognised: &self.recognised,
        };
        let mut given_bytes = 0;
        let evaluation = self.budget.evaluate(|budget| {
            let values = known
                .iter()
                .map(|&value| evaluator.program.constant(value).to_owned(budget))
                .collect::<Result<Vec<_>, _>>()?;
            given_bytes = values.iter().map(OwnedConstant::encoded_len).sum();
            evaluate(&evaluator, values, budget)
        });
        match evaluation {
            Ok(value)
                if outgrows(value.encoded_len(), given_bytes, 0)
                    && outgrows(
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
            recognised: &self.recognised,
        };
        let value = self.budget.evaluate(|budget| {
            let mut env = Vec::with_capacity(known.len());
            for value in known {
                env.push(match value {
                    Some(value) => Ok(evaluator.program.constant(value).to_owned(budget)?),
                    None => Err(CannotFold::DynamicInput),
                });
            }
            evaluator.expr(id, &mut env, budget)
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
        let mut operands = Arguments::mapped(args, |atom| {
            self.known(atom)
                .map_or(Operand::Local(atom.0), Operand::Value)
        });
        if let Arguments::Two(pair) = &mut operands
            && matches!(
                self.recognised.operation(called),
                Some(Add | Mul | And | Or | Xor | Equals { .. })
            )
        {
            pair.sort_unstable();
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
        self.pure.contains(called) && (!self.is_recursive(result) || self.program.branches(result))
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
        let value = self.written_as(atom)?.constant()?;
        Some(value)
    }

    fn constant(&self, scope: &Scope, atom: Atom) -> Option<super::ConstId> {
        let value = self
            .program
            .expr(self.wrote_within(scope, atom)?)
            .constant()?;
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
        let sum = self.call(Called::binary(inner, low, high), scope);
        Some(Again(Called::binary(called, sum, modulus)))
    }

    fn remainder(&mut self, called: FnId, side: Atom, modulus: Atom, scope: &mut Scope) -> Atom {
        if self.within(scope, side, modulus) {
            side
        } else {
            self.call(Called::binary(called, side, modulus), scope)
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
        self.recognised.operation(called)
    }

    fn op_call(&self, scope: &Scope, atom: Atom) -> Option<BinaryCall> {
        self.operation(self.program.expr(self.wrote_within(scope, atom)?))
    }

    fn operation(&self, expr: Expr) -> Option<BinaryCall> {
        let (called, args) = expr.call()?;
        let [a, b] = self.program.operands(args)?;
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
        let value = Atom::at(scope.level);
        self.written.truncate(scope.level);
        self.written.push(Some(binding));
        scope.level += 1;
        value
    }

    fn callee(&mut self, called: FnId, args: &[Atom]) -> Option<Body> {
        // Reversing onto an accumulator is itself a fold. Its body can
        // be unfolded over a short input under the same limits.
        if self.recognised.is_recognised(called)
            && self.recognised.sequence(called) != Some(SequenceOperation::ReverseOnto)
        {
            return None;
        }
        if self.inlining.as_ref()?.breaks_cycle(called) {
            self.inlining
                .as_ref()?
                .can_unfold(called, self.inline_depth, 1)
                .then_some(())?;
            let body = self.partial(called, args)?;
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
