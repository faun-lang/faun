//! Matches on signs that compute one sum of products of signed numbers.
//!
//! An integer is a sign and a magnitude, so adding two asks for both signs
//! and compares the magnitudes, and a target runs a branch for each. The
//! arms compute one polynomial all the same: where `a` is `x` or `-(y + 1)`
//! by its sign, each arm of `a + b` returns `a + b` in terms of its own
//! fields. Where a word holds the result, a target can add in two's
//! complement and never branch.
//!
//! Nothing is recognized by name. A type of two constructors over one
//! natural each is read as the integers, `n` for the first and `-(n + 1)`
//! for the second, and a match counts where every arm returns the same
//! polynomial of the names in scope around it. An arm for nought may differ
//! by a multiple of what it found to be nought.

use std::collections::BTreeMap;

use super::facts::Recognised;
use super::{
    Arm, Atom, Body, ConstantView, CtorId, Expr, ExprId, FnId, Local, Operation, Program, Range,
    TypeId, TypeShape, type_shape,
};

/// Enough for a dot product of three and an offset.
const MOST_TERMS: usize = 8;
const MOST_FACTORS: usize = 3;

/// An integer as a sum of products of names in scope, each read as the
/// integer it stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedSum {
    pub owner: TypeId,
    pub terms: Vec<SignedTerm>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedTerm {
    pub coefficient: i64,
    /// Empty for the constant term.
    pub factors: Vec<Atom>,
}

/// Coefficients by the levels of the locals multiplied, in order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Polynomial(BTreeMap<Vec<usize>, i64>);

impl Polynomial {
    fn local(level: usize) -> Self {
        Self(BTreeMap::from([(vec![level], 1)]))
    }

    fn constant(value: i64) -> Self {
        Self(
            Some((Vec::new(), value))
                .filter(|&(_, value)| value != 0)
                .into_iter()
                .collect(),
        )
    }

    fn insert(&mut self, factors: Vec<usize>, coefficient: i64) -> Option<()> {
        let stored = self.0.entry(factors).or_default();
        *stored = stored.checked_add(coefficient)?;
        self.0.retain(|_, coefficient| *coefficient != 0);
        (self.0.len() <= MOST_TERMS).then_some(())
    }

    fn plus(&self, other: &Self) -> Option<Self> {
        let mut sum = self.clone();
        for (factors, &coefficient) in &other.0 {
            sum.insert(factors.clone(), coefficient)?;
        }
        Some(sum)
    }

    fn times(&self, other: &Self) -> Option<Self> {
        let mut product = Self::default();
        for (left, &a) in &self.0 {
            for (right, &b) in &other.0 {
                let mut factors = [left.as_slice(), right].concat();
                if factors.len() > MOST_FACTORS {
                    return None;
                }
                factors.sort_unstable();
                product.insert(factors, a.checked_mul(b)?)?;
            }
        }
        Some(product)
    }

    fn minus(&self, other: &Self) -> Option<Self> {
        self.plus(&other.times(&Self::constant(-1))?)
    }

    fn plus_constant(&self, value: i64) -> Option<Self> {
        self.plus(&Self::constant(value))
    }
}

#[derive(Clone, Debug)]
struct Integer {
    value: Polynomial,
    /// The signed type a construction shows it to be of.
    owner: Option<TypeId>,
}

#[derive(Clone, Debug)]
enum Value {
    Integer(Integer),
    /// The first less the second, or nought where that is more.
    Difference(Polynomial, Polynomial),
    Opaque,
}

impl From<Option<Polynomial>> for Value {
    fn from(value: Option<Polynomial>) -> Self {
        value.map_or(Self::Opaque, |value| {
            Self::Integer(Integer { value, owner: None })
        })
    }
}

impl Value {
    const fn polynomial(&self) -> Option<&Polynomial> {
        match self {
            Self::Integer(integer) => Some(&integer.value),
            Self::Difference(..) | Self::Opaque => None,
        }
    }
}

/// Pairs of which the first is at most the second.
type Ordered = Vec<(Polynomial, Polynomial)>;

/// The sum each match computes, by expression, where every lexical
/// occurrence agrees.
pub(super) fn analyze(program: &Program, recognised: &Recognised) -> Vec<Option<SignedSum>> {
    let signed: Vec<_> = (0..program.types().len())
        .map(|at| is_signed(program, TypeId::at(at)))
        .collect();
    if !signed.contains(&true) {
        return Vec::new();
    }
    let mut analysis = Analysis {
        program,
        recognised,
        signed,
        found: vec![Finding::Unseen; program.exprs_count()],
    };
    for (at, function) in program.functions().iter().enumerate() {
        if recognised.is_recognised(FnId::at(at)) {
            continue;
        }
        if let Some(body) = function.body() {
            let level = program.params(FnId::at(at)).len();
            let mut scope = (0..level).map(own).collect();
            analysis.search(body, &mut scope);
        }
    }
    let found = analysis.found.into_iter();
    found
        .map(|found| match found {
            Finding::Unseen => None,
            Finding::Seen(sum) => sum,
        })
        .collect()
}

/// Whether a type is a choice of two naturals.
fn is_signed(program: &Program, ty: TypeId) -> bool {
    let [positive, negative] = program.ctors(ty) else {
        return false;
    };
    [positive, negative].iter().all(|ctor| {
        matches!(program.types_of(ctor.fields), &[field]
            if matches!(type_shape(program, field), TypeShape::Natural { .. }))
    })
}

#[derive(Clone)]
enum Finding {
    Unseen,
    Seen(Option<SignedSum>),
}

/// What a name stands for where nothing is known of it: itself.
fn own(level: usize) -> Value {
    Some(Polynomial::local(level)).into()
}

struct Analysis<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    signed: Vec<bool>,
    found: Vec<Finding>,
}

impl Analysis<'_> {
    /// Try each match of `body`, then those within the ones that are not a
    /// sum.
    fn search(&mut self, body: Body, scope: &mut Vec<Value>) {
        let program = self.program;
        let outside = scope.len();
        let bindings = program.bindings(body.bindings);
        for &expr in bindings.iter().chain([&body.tail]) {
            if let Expr::Match(on, arms) = program.expr(expr) {
                let sum = match self.matched(on, arms, scope, &Ordered::new()) {
                    Value::Integer(Integer {
                        value,
                        owner: Some(owner),
                    }) => Some(summed(owner, value)),
                    _ => None,
                };
                if sum.is_none() {
                    for arm in program.arms(arms) {
                        let level = scope.len();
                        let fields = program.fields(arm.ctor).len();
                        scope.extend((level..level + fields).map(own));
                        self.search(arm.body, scope);
                        scope.truncate(level);
                    }
                }
                self.record(expr, sum);
            }
            scope.push(own(scope.len()));
        }
        scope.truncate(outside);
    }

    fn record(&mut self, expr: ExprId, sum: Option<SignedSum>) {
        let slot = &mut self.found[expr.index()];
        match slot {
            Finding::Unseen => *slot = Finding::Seen(sum),
            Finding::Seen(found) if *found == sum => {}
            Finding::Seen(_) => *slot = Finding::Seen(None),
        }
    }

    fn body(&self, body: Body, scope: &mut Vec<Value>, ordered: &Ordered) -> Value {
        for &expr in self.program.bindings(body.bindings) {
            let value = self.expr(expr, scope, ordered);
            scope.push(value);
        }
        self.expr(body.tail, scope, ordered)
    }

    fn expr(&self, id: ExprId, scope: &mut Vec<Value>, ordered: &Ordered) -> Value {
        let program = self.program;
        match program.expr(id) {
            Expr::Atom(atom) => scope[atom.0.index()].clone(),
            Expr::Static(value) => self.constant(program.constant(value)),
            Expr::Con(ctor, args) => match program.atoms(args) {
                &[field] => self.built(ctor, &scope[field.0.index()]),
                _ => Value::Opaque,
            },
            Expr::Call(callee, args) => match program.atoms(args) {
                &[left, right] => {
                    let operands = [&scope[left.0.index()], &scope[right.0.index()]];
                    self.operation(callee, operands, ordered)
                }
                _ => Value::Opaque,
            },
            Expr::Match(on, arms) => self.matched(on, arms, scope, ordered),
        }
    }

    fn constant(&self, value: super::Constant<'_>) -> Value {
        match value.view() {
            ConstantView::Natural(number) => {
                let number = number.try_u64().ok().and_then(|n| i64::try_from(n).ok());
                number.map(Polynomial::constant).into()
            }
            ConstantView::Constructor(constructor) if self.signed[value.owner().index()] => {
                let field = self.constant(constructor.fields()[0]);
                self.built(constructor.constructor(), &field)
            }
            ConstantView::Constructor(_) | ConstantView::Spine(_) => Value::Opaque,
        }
    }

    fn built(&self, ctor: CtorId, field: &Value) -> Value {
        let owner = self.program.ctor(ctor).owner;
        let Some(field) = field.polynomial() else {
            return Value::Opaque;
        };
        if self.signed[owner.index()] {
            let value = if self.program.tag(ctor) == 0 {
                Some(field.clone())
            } else {
                complement(field)
            };
            let owner = Some(owner);
            return value.map_or(Value::Opaque, |value| {
                Value::Integer(Integer { value, owner })
            });
        }
        match type_shape(self.program, owner) {
            TypeShape::Natural { push, .. } if push == ctor => field.plus_constant(1).into(),
            _ => Value::Opaque,
        }
    }

    fn operation(&self, callee: FnId, operands: [&Value; 2], ordered: &Ordered) -> Value {
        let [Some(left), Some(right)] = operands.map(Value::polynomial) else {
            return Value::Opaque;
        };
        // A definition written since recognition has no entry.
        match self.recognised.operations.get(callee.index()) {
            Some(Some(Operation::Add)) => left.plus(right).into(),
            Some(Some(Operation::Mul)) => left.times(right).into(),
            Some(Some(Operation::Monus)) => {
                if ordered.iter().any(|(a, b)| (a, b) == (right, left)) {
                    left.minus(right).into()
                } else {
                    Value::Difference(left.clone(), right.clone())
                }
            }
            _ => Value::Opaque,
        }
    }

    fn matched(&self, on: Atom, arms: Range, scope: &mut Vec<Value>, ordered: &Ordered) -> Value {
        let &[first, second] = self.program.arms(arms) else {
            return Value::Opaque;
        };
        let on = &scope[on.0.index()].clone();
        let owner = self.program.ctor(first.ctor).owner;
        if self.signed[owner.index()] {
            return self.matched_sign(on, [first, second], scope, ordered);
        }
        let TypeShape::Natural { empty, .. } = type_shape(self.program, owner) else {
            return Value::Opaque;
        };
        let [zero, step] = if first.ctor == empty {
            [first, second]
        } else {
            [second, first]
        };
        match on {
            Value::Integer(on) => {
                let less = on.value.plus_constant(-1);
                self.stepped(step, less, scope, ordered, |scope| {
                    (self.arm(zero, None, scope, ordered), Some(&on.value))
                })
            }
            Value::Difference(left, right) => {
                let within = |low: &Polynomial, high: &Polynomial| {
                    let mut ordered = ordered.clone();
                    ordered.push((low.clone(), high.clone()));
                    ordered
                };
                let less = left
                    .minus(right)
                    .and_then(|difference| difference.plus_constant(-1));
                self.stepped(step, less, scope, &within(right, left), |scope| {
                    (self.arm(zero, None, scope, &within(left, right)), None)
                })
            }
            Value::Opaque => Value::Opaque,
        }
    }

    /// What a match on a signed number returns, where both arms agree.
    fn matched_sign(
        &self,
        on: &Value,
        arms: [Arm; 2],
        scope: &mut Vec<Value>,
        ordered: &Ordered,
    ) -> Value {
        let Some(on) = on.polynomial() else {
            return Value::Opaque;
        };
        let results = arms.map(|arm| {
            let field = if self.program.tag(arm.ctor) == 0 {
                Some(on.clone())
            } else {
                complement(on)
            };
            self.arm(arm, Some(field.into()), scope, ordered)
        });
        joined(results, None)
    }

    /// What a match on a natural returns, by its arm for a step over `less`
    /// and what the arm for zero is, read only where the first is known.
    fn stepped<'p>(
        &self,
        step: Arm,
        less: Option<Polynomial>,
        scope: &mut Vec<Value>,
        ordered: &Ordered,
        zero: impl FnOnce(&mut Vec<Value>) -> (Value, Option<&'p Polynomial>),
    ) -> Value {
        let stepped = self.arm(step, Some(less.into()), scope, ordered);
        if matches!(stepped, Value::Opaque) {
            return stepped;
        }
        let (zero, on) = zero(scope);
        joined([stepped, zero], on)
    }

    fn arm(
        &self,
        arm: Arm,
        field: Option<Value>,
        scope: &mut Vec<Value>,
        ordered: &Ordered,
    ) -> Value {
        let outside = scope.len();
        scope.extend(field);
        let value = self.body(arm.body, scope, ordered);
        scope.truncate(outside);
        value
    }
}

/// `-(value + 1)`, which is what a negative number's field stands for, and
/// what its field is of the number.
fn complement(value: &Polynomial) -> Option<Polynomial> {
    Polynomial::constant(-1).minus(value)
}

/// The value both arms return, the second where `zero` is nought.
fn joined(results: [Value; 2], zero: Option<&Polynomial>) -> Value {
    let [Value::Integer(first), Value::Integer(second)] = results else {
        return Value::Opaque;
    };
    let same = first.value == second.value
        || zero.is_some_and(|zero| {
            first.value.plus(zero).as_ref() == Some(&second.value)
                || first.value.minus(zero).as_ref() == Some(&second.value)
        });
    if same {
        Value::Integer(Integer {
            value: first.value,
            owner: first.owner.or(second.owner),
        })
    } else {
        Value::Opaque
    }
}

fn summed(owner: TypeId, value: Polynomial) -> SignedSum {
    let terms = value.0.into_iter();
    SignedSum {
        owner,
        terms: terms
            .map(|(factors, coefficient)| SignedTerm {
                coefficient,
                factors: factors.into_iter().map(|at| Atom(Local::at(at))).collect(),
            })
            .collect(),
    }
}

impl super::Facts {
    /// The sum of products the match `id` returns, whichever arms it takes.
    #[must_use]
    pub fn signed_sum(&self, id: ExprId) -> Option<&SignedSum> {
        self.signed.get(id.index())?.as_ref()
    }
}
