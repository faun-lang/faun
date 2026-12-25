//! Recognize arithmetic and sequence length from induction equations.
//!
//! Bounded normalization removes aliases and expands nonrecursive helpers. A
//! bodyless call prevents recognition.

use num_bigint::BigUint;
use num_traits::{One, Zero};

use super::constant::{ConstantView, Shape};
use super::shape;
use super::walk::within;
use super::{
    Body, CtorId, Expr, FnId, Operation, Program, SequenceOperation, TypeId, TypeShape, type_shape,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Term {
    Variable(u8),
    Number(BigUint),
    Succ(Box<Self>),
    Constructor(CtorId, Vec<Self>),
    Recursive(Vec<Self>),
    Known(Operation, Vec<Self>),
    /// The recursive bitwise call remains opaque during normalization.
    Walk(Operation, Vec<Self>),
    Match(Box<Self>, Vec<(CtorId, Self)>),
}

fn zero() -> Term {
    Term::Number(BigUint::zero())
}
fn succ(value: Term) -> Term {
    match value {
        Term::Number(n) => Term::Number(n + BigUint::one()),
        value => Term::Succ(Box::new(value)),
    }
}
fn recur(a: Term, b: Term) -> Term {
    Term::Recursive(vec![a, b])
}
fn known(op: Operation, a: Term, b: Term) -> Term {
    Term::Known(op, vec![a, b])
}
const fn tag(ctor: CtorId) -> Term {
    Term::Constructor(ctor, vec![])
}

pub(super) fn natural(program: &Program, ty: TypeId) -> Option<(CtorId, CtorId)> {
    let Shape::Spine { nil, cons, .. } = shape(program, ty) else {
        return None;
    };
    (program.fields(cons).len() == 1).then_some((nil, cons))
}

pub(super) fn recognise(program: &Program) -> Vec<Option<Operation>> {
    let mut found = vec![None; program.functions().len()];
    let mut walks = vec![None; found.len()];
    let mut unknown: Vec<_> = (0..found.len())
        .map(FnId::at)
        .filter(|&id| combines_naturals(program, id))
        .map(|id| Candidate::of(program, id))
        .collect();
    let mut recognised = Vec::new();
    // Arithmetic dependencies can be declared in either order.
    loop {
        let before = recognised.len();
        unknown.retain_mut(|candidate| {
            if !candidate.worth_trying(&recognised) {
                return true;
            }
            let id = candidate.id;
            let known = if program.params(id).len() > 2 {
                let walk = || {
                    accumulator(program, id, &found).or_else(|| exponentiation(program, id, &found))
                };
                walks[id.index()] = candidate.comes_back.then(walk).flatten();
                walks[id.index()]
            } else {
                let equation = || recognise_equation(program, id, &found);
                let starts = || {
                    (candidate.may_reach(|callee| walks[callee.index()].is_some()))
                        .then(|| started(program, id, &found, &walks))
                        .flatten()
                };
                found[id.index()] = (candidate.comes_back.then(equation).flatten()).or_else(starts);
                found[id.index()]
            };
            if known.is_some() {
                recognised.push(id);
            }
            known.is_none()
        });
        if recognised.len() == before {
            return found;
        }
    }
}

fn recognise_equation(
    program: &Program,
    id: FnId,
    facts: &[Option<Operation>],
) -> Option<Operation> {
    recognise_one(program, id, facts).or_else(|| recognise_columns(program, id, facts))
}

/// A definition that may be an operation on naturals.
struct Candidate {
    id: FnId,
    /// Whether it may call itself, itself or through what it calls. Every
    /// equation but that of starting a walk needs it to.
    comes_back: bool,
    /// What its equation may read: what it calls, and what that calls, or
    /// `None` where that is too much to look through.
    reached: Option<Vec<FnId>>,
    /// How many definitions were recognized when it was last tried.
    tried: Option<usize>,
}

impl Candidate {
    fn of(program: &Program, id: FnId) -> Self {
        /// The most definitions looked through.
        const REACHED: usize = 32;
        let mut candidate = Self {
            id,
            comes_back: false,
            reached: None,
            tried: None,
        };
        let mut reached = vec![id];
        let mut at = 0;
        while let Some(&from) = reached.get(at) {
            at += 1;
            let Some(body) = program.function(from).body() else {
                continue;
            };
            for expr in within(program, body) {
                let Expr::Call(callee, _) = program.expr(expr) else {
                    continue;
                };
                candidate.comes_back |= callee == id;
                if !reached.contains(&callee) {
                    if reached.len() == REACHED {
                        candidate.comes_back = true;
                        return candidate;
                    }
                    reached.push(callee);
                }
            }
        }
        candidate.reached = Some(reached);
        candidate
    }

    fn may_reach(&self, is: impl Fn(FnId) -> bool) -> bool {
        (self.reached.as_ref()).is_none_or(|reached| reached.iter().any(|&callee| is(callee)))
    }

    /// Whether it is untried, or may read something in `recognised` that was
    /// not there when it was tried.
    fn worth_trying(&mut self, recognised: &[FnId]) -> bool {
        let since = self.tried.replace(recognised.len());
        since.is_none_or(|since| self.may_reach(|callee| recognised[since..].contains(&callee)))
    }
}

/// Whether `id` could be an operation on two naturals, or a walk working
/// one out: it takes two to four of one natural type.
fn combines_naturals(program: &Program, id: FnId) -> bool {
    let Some((ty, rest)) = program.params(id).split_first() else {
        return false;
    };
    let answers = program.function(id).result;
    matches!(rest.len(), 1..=3)
        && rest.iter().all(|other| other == ty)
        && (rest.len() == 1 || answers == *ty)
        && natural(program, *ty).is_some()
}

fn recognise_one(program: &Program, id: FnId, facts: &[Option<Operation>]) -> Option<Operation> {
    let [a, b] = program.params(id) else {
        return None;
    };
    if a != b {
        return None;
    }
    let normal = Normal::new(program, id, facts, *a)?;
    let result = program.function(id).result;
    if result != *a {
        return comparison(&normal, result);
    }
    let (a, b) = (Term::Variable(0), Term::Variable(1));
    for counted in [0, 1] {
        let args = |step| {
            if counted == 0 {
                vec![step, b.clone()]
            } else {
                vec![b.clone(), step]
            }
        };
        let (Some(base), Some(step)) =
            (normal.run(args(zero())), normal.run(args(succ(a.clone()))))
        else {
            continue;
        };
        if base == b && step == succ(Term::Recursive(args(a.clone()))) {
            return Some(Operation::Add);
        }
        let rest = Term::Recursive(args(a.clone()));
        if base == zero()
            && [
                known(Operation::Add, b.clone(), rest.clone()),
                known(Operation::Add, rest, b.clone()),
            ]
            .contains(&step)
        {
            return Some(Operation::Mul);
        }
    }
    None
}

fn started(
    program: &Program,
    id: FnId,
    facts: &[Option<Operation>],
    walks: &[Option<Operation>],
) -> Option<Operation> {
    let normal = walk(program, id, facts, 2)?.walking(walks);
    let (a, b) = (Term::Variable(0), Term::Variable(1));
    let Term::Walk(op, args) = normal.run(vec![a.clone(), b.clone()])? else {
        return None;
    };
    let one = Term::Number(BigUint::one());
    let start = if op == Operation::Pow {
        vec![one]
    } else {
        vec![one, zero()]
    };
    (args[..2] == [a, b] && args[2..] == start).then_some(op)
}

fn walk<'a>(
    program: &'a Program,
    id: FnId,
    facts: &'a [Option<Operation>],
    arity: usize,
) -> Option<Normal<'a>> {
    let params = program.params(id);
    let [ty, ..] = params else {
        return None;
    };
    if params.len() != arity
        || params.iter().any(|param| param != ty)
        || program.function(id).result != *ty
    {
        return None;
    }
    Normal::new(program, id, facts, *ty)
}

/// The bitwise invariant is `built + place * (a op b)`.
fn accumulator(program: &Program, id: FnId, facts: &[Option<Operation>]) -> Option<Operation> {
    let normal = walk(program, id, facts, 4)?;
    let [a, b, place, built] = [0, 1, 2, 3].map(Term::Variable);
    let zero_input =
        canonical(normal.run(vec![zero(), b.clone(), place.clone(), built.clone()])?);
    let zero_output =
        canonical(normal.run(vec![succ(a.clone()), zero(), place.clone(), built.clone()])?);
    let bit = halving(&normal)?;
    let two = Term::Number(BigUint::from(2u8));
    let low = |x: &Term| canonical(known(Operation::Mod, succ(x.clone()), two.clone()));
    let (low_a, low_b) = (low(&a), low(&b));
    let table = BITS.map(|(x, y)| simplify(replace(&bit, &[(&low_a, x), (&low_b, y)])));
    let product = |x: &Term| canonical(known(Operation::Mul, x.clone(), place.clone()));
    let sum_with = |x: Term| canonical(known(Operation::Add, built.clone(), x));
    [Operation::And, Operation::Or, Operation::Xor]
        .into_iter()
        .find(|&op| {
            let (from, to) = if op == Operation::And {
                (built.clone(), built.clone())
            } else {
                (sum_with(product(&b)), sum_with(product(&succ(a.clone()))))
            };
            let results = BITS.map(|(x, y)| {
                let set = op.calculate(&BigUint::from(x), &BigUint::from(y));
                if set.is_some_and(|n| !n.is_zero()) {
                    place.clone()
                } else {
                    zero()
                }
            });
            zero_input == from && zero_output == to && table == results
        })
}

const BITS: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];

fn halving(normal: &Normal<'_>) -> Option<Term> {
    let [a, b, place, built] = [0, 1, 2, 3].map(Term::Variable);
    let two = Term::Number(BigUint::from(2u8));
    let Term::Recursive(step) = normal.run(vec![
        succ(a.clone()),
        succ(b.clone()),
        place.clone(),
        built.clone(),
    ])?
    else {
        return None;
    };
    let [halved_a, halved_b, doubled, sum] = <[Term; 4]>::try_from(step).ok()?.map(canonical);
    let halves = |x: &Term| canonical(known(Operation::Div, succ(x.clone()), two.clone()));
    let twice = [
        canonical(known(Operation::Mul, place.clone(), two.clone())),
        canonical(known(Operation::Add, place.clone(), place)),
    ];
    if halved_a != halves(&a) || halved_b != halves(&b) || !twice.contains(&doubled) {
        return None;
    }
    let Term::Known(Operation::Add, sum) = sum else {
        return None;
    };
    match sum.as_slice() {
        [x, bit] | [bit, x] if *x == built => Some(distribute(bit.clone())),
        _ => None,
    }
}

/// Exponentiation by squaring maintains `built * base^exponent`.
fn exponentiation(program: &Program, id: FnId, facts: &[Option<Operation>]) -> Option<Operation> {
    let normal = walk(program, id, facts, 3)?;
    let [base, exponent, built] = [0, 1, 2].map(Term::Variable);
    let two = Term::Number(BigUint::from(2u8));
    let one = Term::Number(BigUint::one());
    let times = |x: &Term| canonical(known(Operation::Mul, x.clone(), base.clone()));
    if canonical(normal.run(vec![base.clone(), zero(), built.clone()])?) != built {
        return None;
    }
    let squared = times(&base);
    let stepped = |e: Term, odd: &[u8]| {
        let Some(Term::Recursive(step)) = normal.run(vec![base.clone(), e.clone(), built.clone()])
        else {
            return false;
        };
        let Ok([next_base, next_exponent, kept]) = <[Term; 3]>::try_from(step) else {
            return false;
        };
        let low = canonical(known(Operation::Mod, e.clone(), two.clone()));
        canonical(next_base) == squared
            && canonical(next_exponent) == canonical(known(Operation::Div, e, two.clone()))
            && odd.iter().all(|&bit| {
                let chosen = simplify(replace(&distribute(kept.clone()), &[(&low, bit)]));
                canonical(chosen)
                    == if bit == 1 {
                        times(&built)
                    } else {
                        built.clone()
                    }
            })
    };
    let at_one = canonical(normal.run(vec![base.clone(), one.clone(), built.clone()])?);
    if at_one != times(&built) && !stepped(one, &[1]) {
        return None;
    }
    stepped(succ(succ(exponent)), &[0, 1]).then_some(Operation::Pow)
}

/// Sort commutative operands so the written operand order cannot prevent
/// recognition.
fn canonical(term: Term) -> Term {
    match term {
        Term::Known(op, args) => {
            let mut args: Vec<_> = args.into_iter().map(canonical).collect();
            if matches!(
                op,
                Operation::Add | Operation::Mul | Operation::And | Operation::Or | Operation::Xor
            ) {
                args.sort_unstable();
            }
            Term::Known(op, args)
        }
        Term::Succ(n) => succ(canonical(*n)),
        Term::Constructor(ctor, fields) => {
            Term::Constructor(ctor, fields.into_iter().map(canonical).collect())
        }
        Term::Recursive(args) => Term::Recursive(args.into_iter().map(canonical).collect()),
        Term::Walk(op, args) => Term::Walk(op, args.into_iter().map(canonical).collect()),
        Term::Match(value, arms) => Term::Match(
            Box::new(canonical(*value)),
            arms.into_iter()
                .map(|(ctor, arm)| (ctor, canonical(arm)))
                .collect(),
        ),
        term @ (Term::Variable(_) | Term::Number(_)) => term,
    }
}

fn distribute(term: Term) -> Term {
    let each = |args: Vec<Term>| args.into_iter().map(distribute).collect::<Vec<_>>();
    match term {
        Term::Known(Operation::Mod, args) => {
            let args = each(args);
            if let [
                Term::Known(inner @ (Operation::Add | Operation::Mul), operands),
                m @ Term::Number(_),
            ] = args.as_slice()
            {
                let operands = operands
                    .iter()
                    .map(|operand| known(Operation::Mod, operand.clone(), m.clone()))
                    .collect();
                return known(Operation::Mod, Term::Known(*inner, operands), m.clone());
            }
            Term::Known(Operation::Mod, args)
        }
        Term::Known(op, args) => Term::Known(op, each(args)),
        Term::Succ(n) => succ(distribute(*n)),
        Term::Constructor(ctor, fields) => Term::Constructor(ctor, each(fields)),
        Term::Recursive(args) => Term::Recursive(each(args)),
        Term::Walk(op, args) => Term::Walk(op, each(args)),
        Term::Match(value, arms) => Term::Match(
            Box::new(distribute(*value)),
            arms.into_iter()
                .map(|(ctor, arm)| (ctor, distribute(arm)))
                .collect(),
        ),
        term @ (Term::Variable(_) | Term::Number(_)) => term,
    }
}

/// `term` with each operation in `by` replaced by its number.
fn replace(term: &Term, by: &[(&Term, u8)]) -> Term {
    if let Term::Known(..) = term {
        let canon = canonical(term.clone());
        if let Some((_, n)) = by.iter().find(|(from, _)| **from == canon) {
            return Term::Number(BigUint::from(*n));
        }
    }
    let each = |args: &[Term]| args.iter().map(|arg| replace(arg, by)).collect();
    match term {
        Term::Known(op, args) => Term::Known(*op, each(args)),
        Term::Succ(n) => succ(replace(n, by)),
        Term::Constructor(ctor, fields) => Term::Constructor(*ctor, each(fields)),
        Term::Recursive(args) => Term::Recursive(each(args)),
        Term::Walk(op, args) => Term::Walk(*op, each(args)),
        Term::Match(value, arms) => Term::Match(
            Box::new(replace(value, by)),
            arms.iter()
                .map(|(ctor, arm)| (*ctor, replace(arm, by)))
                .collect(),
        ),
        Term::Variable(_) | Term::Number(_) => term.clone(),
    }
}

fn simplify(term: Term) -> Term {
    match term {
        Term::Known(op, args) => simplify_known(op, args.into_iter().map(simplify).collect()),
        Term::Succ(n) => succ(simplify(*n)),
        Term::Match(value, arms) => {
            let value = simplify(*value);
            if let Term::Constructor(ctor, fields) = &value
                && fields.is_empty()
                && let Some((_, arm)) = arms.iter().find(|(arm, _)| arm == ctor)
            {
                return simplify(arm.clone());
            }
            Term::Match(
                Box::new(value),
                arms.into_iter()
                    .map(|(ctor, arm)| (ctor, simplify(arm)))
                    .collect(),
            )
        }
        term => term,
    }
}

fn simplify_known(op: Operation, args: Vec<Term>) -> Term {
    let number = |term: &Term| match term {
        Term::Number(n) => Some(n.clone()),
        _ => None,
    };
    if let [x, y] = args.as_slice() {
        if let (Some(x), Some(y)) = (number(x), number(y)) {
            if let Some(n) = op.calculate(&x, &y) {
                return Term::Number(n);
            }
            if let Some(ctor) = op.compare(&x, &y) {
                return tag(ctor);
            }
        }
        let is = |term: &Term, n: u8| number(term) == Some(BigUint::from(n));
        match op {
            Operation::Mul if is(x, 0) || is(y, 0) => return zero(),
            Operation::Mul if is(x, 1) => return y.clone(),
            Operation::Add if is(x, 0) => return y.clone(),
            Operation::Mul if is(y, 1) => return x.clone(),
            Operation::Add if is(y, 0) => return x.clone(),
            _ => {}
        }
    }
    Term::Known(op, args)
}

pub(super) fn recognise_sequences(
    program: &Program,
    facts: &[Option<Operation>],
) -> Vec<Option<SequenceOperation>> {
    let counts: Vec<_> = (0..program.functions().len())
        .map(|at| length(program, FnId::at(at), facts))
        .collect();
    super::sequence::recognise(program, &counts)
}

fn length(program: &Program, id: FnId, facts: &[Option<Operation>]) -> bool {
    let [sequence] = program.params(id) else {
        return false;
    };
    let TypeShape::Sequence {
        empty,
        push,
        recursive,
        ..
    } = type_shape(program, *sequence)
    else {
        return false;
    };
    let Some(normal) = Normal::new(program, id, facts, program.function(id).result) else {
        return false;
    };
    let (element, rest) = (Term::Variable(1), Term::Variable(0));
    let mut fields = vec![element.clone(), element];
    fields[recursive] = rest.clone();
    let counts = one_more(Term::Recursive(vec![rest]));
    normal.run(vec![Term::Constructor(empty, vec![])]) == Some(zero())
        && normal
            .run(vec![Term::Constructor(push, fields)])
            .is_some_and(|step| counts.contains(&step))
}

/// Whether `id` rebuilds a natural as the same number of another natural
/// type, one unit for each of its own.
pub(super) fn is_conversion(program: &Program, id: FnId, facts: &[Option<Operation>]) -> bool {
    let (&[from], to) = (program.params(id), program.function(id).result) else {
        return false;
    };
    let (Some(normal), Some(result)) = (
        Normal::new(program, id, facts, from),
        natural(program, to).filter(|_| from != to),
    ) else {
        return false;
    };
    let normal = Normal {
        result: Some(result),
        ..normal
    };
    let converted = Term::Recursive(vec![Term::Variable(0)]);
    normal.run(vec![zero()]) == Some(zero())
        && normal
            .run(vec![succ(Term::Variable(0))])
            .is_some_and(|step| one_more(converted).contains(&step))
}

fn one_more(than: Term) -> [Term; 3] {
    let one = Term::Number(BigUint::one());
    [
        succ(than.clone()),
        known(Operation::Add, one.clone(), than.clone()),
        known(Operation::Add, than, one),
    ]
}

// Failure to normalize a single-column equation does not rule out a two-column
// equation.
pub(super) fn recognise_columns(
    program: &Program,
    id: FnId,
    facts: &[Option<Operation>],
) -> Option<Operation> {
    let [a, b] = program.params(id) else {
        return None;
    };
    if a != b || program.function(id).result != *a {
        return None;
    }
    let normal = Normal::new(program, id, facts, *a)?;
    let (a, b) = (Term::Variable(0), Term::Variable(1));
    let at = |x, y| normal.run(vec![x, y]);
    if at(zero(), b.clone()) == Some(zero())
        && at(succ(a.clone()), zero()) == Some(succ(a.clone()))
        && at(succ(a.clone()), succ(b.clone())) == Some(recur(a, b))
    {
        return Some(Operation::Monus);
    }
    division(&normal)
}

fn division(normal: &Normal<'_>) -> Option<Operation> {
    let (a, b) = (Term::Variable(0), Term::Variable(1));
    let at = |x, y| normal.run(vec![x, y]);
    if at(zero(), zero()) != Some(zero()) || at(zero(), succ(b.clone())) != Some(zero()) {
        return None;
    }
    let base = at(succ(a.clone()), zero())?;
    let step = at(succ(a.clone()), succ(b.clone()))?;
    for equality in normal.facts.iter().flatten().copied() {
        let Operation::Equals { yes, no } = equality else {
            continue;
        };
        let rest = recur(a.clone(), succ(b.clone()));
        let select = |test, yes_value, no_value| {
            let mut arms = vec![(yes, yes_value), (no, no_value)];
            arms.sort_by_key(|(ctor, _)| ctor.index());
            Term::Match(Box::new(test), arms)
        };
        let test = known(equality, rest.clone(), b.clone());
        if base == succ(a.clone()) && step == select(test, zero(), succ(rest.clone())) {
            return Some(Operation::Mod);
        }
        let remainder = known(Operation::Mod, a.clone(), succ(b.clone()));
        let test = known(equality, remainder, b.clone());
        if base == zero() && step == select(test, succ(rest.clone()), rest) {
            return Some(Operation::Div);
        }
    }
    None
}

fn comparison(normal: &Normal<'_>, result: TypeId) -> Option<Operation> {
    let ctors = normal.program.ctors(result);
    if ctors.len() != 2
        || ctors
            .iter()
            .any(|c| !normal.program.types_of(c.fields).is_empty())
    {
        return None;
    }
    let (a, b) = (Term::Variable(0), Term::Variable(1));
    let zz = normal.run(vec![zero(), zero()])?;
    let zs = normal.run(vec![zero(), succ(b.clone())])?;
    let sz = normal.run(vec![succ(a.clone()), zero()])?;
    let ss = normal.run(vec![succ(a.clone()), succ(b.clone())])?;
    if ss != recur(a, b) {
        return None;
    }
    for yes_tag in 0..2 {
        let yes = normal.program.ctor_at(result, yes_tag);
        let no = normal.program.ctor_at(result, 1 - yes_tag);
        if zz == tag(yes) && zs == tag(no) && sz == tag(no) {
            return Some(Operation::Equals { yes, no });
        }
        if zz == tag(no) && zs == tag(yes) && sz == tag(no) {
            return Some(Operation::LessThan { yes, no });
        }
    }
    None
}

struct Normal<'a> {
    program: &'a Program,
    id: FnId,
    facts: &'a [Option<Operation>],
    walks: &'a [Option<Operation>],
    nil: CtorId,
    cons: CtorId,
    /// The zero and successor of a second natural type, where a definition
    /// answers one type's numbers in another's.
    result: Option<(CtorId, CtorId)>,
}
impl<'a> Normal<'a> {
    fn new(
        program: &'a Program,
        id: FnId,
        facts: &'a [Option<Operation>],
        ty: TypeId,
    ) -> Option<Self> {
        let (nil, cons) = natural(program, ty)?;
        Some(Self {
            program,
            id,
            facts,
            walks: &[],
            nil,
            cons,
            result: None,
        })
    }

    fn is_zero(&self, ctor: CtorId) -> bool {
        ctor == self.nil || self.result.is_some_and(|(nil, _)| ctor == nil)
    }

    fn is_successor(&self, ctor: CtorId) -> bool {
        ctor == self.cons || self.result.is_some_and(|(_, cons)| ctor == cons)
    }

    const fn walking(self, walks: &'a [Option<Operation>]) -> Self {
        Self { walks, ..self }
    }

    /// The budget bounds normalization of expanded helper calls.
    fn run(&self, mut args: Vec<Term>) -> Option<Term> {
        self.body(self.program.function(self.id).body()?, &mut args, &mut 1024)
    }
    fn body(&self, body: Body, locals: &mut Vec<Term>, fuel: &mut u32) -> Option<Term> {
        let mark = locals.len();
        let result = self.bound(body, locals, fuel);
        locals.truncate(mark);
        result
    }
    fn bound(&self, body: Body, locals: &mut Vec<Term>, fuel: &mut u32) -> Option<Term> {
        for &binding in self.program.bindings(body.bindings) {
            let bound = self.expr(binding, locals, fuel)?;
            locals.push(bound);
        }
        self.expr(body.tail, locals, fuel)
    }
    fn expr(&self, id: super::ExprId, locals: &mut Vec<Term>, fuel: &mut u32) -> Option<Term> {
        *fuel = fuel.checked_sub(1)?;
        let mut args = |range| {
            self.program
                .atoms(range)
                .iter()
                .map(|a| copied(&locals[a.0.index()], fuel))
                .collect::<Option<Vec<_>>>()
        };
        match self.program.expr(id) {
            Expr::Atom(a) => copied(&locals[a.0.index()], fuel),
            Expr::Static(value) => self.constant(value),
            Expr::Con(ctor, fields) => {
                let mut fields = args(fields)?;
                Some(if self.is_zero(ctor) {
                    zero()
                } else if self.is_successor(ctor) {
                    succ(fields.remove(0))
                } else {
                    Term::Constructor(ctor, fields)
                })
            }
            Expr::Call(called, fields) => {
                let mut fields = args(fields)?;
                if called == self.id {
                    return Some(Term::Recursive(fields));
                }
                if let Some(op) = self.facts[called.index()] {
                    return Some(Term::Known(op, fields));
                }
                if let Some(Some(op)) = self.walks.get(called.index()) {
                    return Some(Term::Walk(*op, fields));
                }
                self.body(self.program.function(called).body()?, &mut fields, fuel)
            }
            Expr::Match(value, arms) => self.branch(value.0.index(), arms, locals, fuel),
        }
    }

    fn constant(&self, value: super::ConstId) -> Option<Term> {
        let value = self.program.constant(value);
        match value.view() {
            ConstantView::Natural(n) => Some(Term::Number(n.to_biguint())),
            ConstantView::Constructor(ctor)
                if self
                    .program
                    .ctors(value.owner())
                    .iter()
                    .all(|ctor| self.program.types_of(ctor.fields).is_empty()) =>
            {
                Some(tag(ctor.constructor()))
            }
            ConstantView::Constructor(_) | ConstantView::Spine(_) => None,
        }
    }

    fn branch(
        &self,
        value: usize,
        arms: super::Range,
        locals: &mut Vec<Term>,
        fuel: &mut u32,
    ) -> Option<Term> {
        let (case, fields) = match &locals[value] {
            Term::Number(n) if n.is_zero() => (Case::Zero, vec![]),
            Term::Number(n) => (Case::Successor, vec![Term::Number(n - BigUint::one())]),
            Term::Succ(n) => (Case::Successor, vec![*n.clone()]),
            Term::Constructor(ctor, fields) => (Case::Constructor(*ctor), fields.clone()),
            _ => return self.choices(value, arms, locals, fuel),
        };
        let arm = self.program.arms(arms).iter().find(|arm| match case {
            Case::Zero => self.is_zero(arm.ctor),
            Case::Successor => self.is_successor(arm.ctor),
            Case::Constructor(ctor) => arm.ctor == ctor,
        })?;
        let mark = locals.len();
        locals.extend(fields);
        let result = self.body(arm.body, locals, fuel);
        locals.truncate(mark);
        result
    }

    /// Only enums can be normalized without a known scrutinee.
    fn choices(
        &self,
        value: usize,
        arms: super::Range,
        locals: &mut Vec<Term>,
        fuel: &mut u32,
    ) -> Option<Term> {
        let mut choices = Vec::new();
        for arm in self.program.arms(arms) {
            if !self.program.fields(arm.ctor).is_empty() {
                return None;
            }
            choices.push((arm.ctor, self.body(arm.body, locals, fuel)?));
        }
        Some(Term::Match(Box::new(locals[value].clone()), choices))
    }
}

enum Case {
    Zero,
    Successor,
    Constructor(CtorId),
}

fn copied(term: &Term, fuel: &mut u32) -> Option<Term> {
    paid(term, fuel)?;
    Some(term.clone())
}

fn paid(term: &Term, fuel: &mut u32) -> Option<()> {
    *fuel = fuel.checked_sub(1)?;
    match term {
        Term::Variable(_) | Term::Number(_) => Some(()),
        Term::Succ(inner) => paid(inner, fuel),
        Term::Constructor(_, parts)
        | Term::Recursive(parts)
        | Term::Known(_, parts)
        | Term::Walk(_, parts) => parts.iter().try_for_each(|part| paid(part, fuel)),
        Term::Match(value, arms) => {
            paid(value, fuel)?;
            arms.iter().try_for_each(|(_, arm)| paid(arm, fuel))
        }
    }
}

pub(super) fn write_monus(program: &mut Program, number: TypeId) -> FnId {
    let TypeShape::Natural { empty, push, .. } = type_shape(program, number) else {
        unreachable!("monus is over a natural");
    };
    let id = program.declare("monus", &[number, number], number);
    program.define(id, |b, args| {
        let (a, c) = (args[0], args[1]);
        b.match_(a, number, |b, ctor, fields| {
            if ctor == empty {
                return b.con(empty, &[]);
            }
            let x = fields[0];
            b.match_(c, number, |b, ctor, fields| {
                if ctor == empty {
                    b.con(push, &[x])
                } else {
                    b.call(id, &[x, fields[0]])
                }
            })
        })
    });
    id
}
