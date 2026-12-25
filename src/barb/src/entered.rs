//! Skips a loop that divides by a parameter if the parameter is zero, so that
//! range analysis knows the divisor is at least one.
//!
//! A fold over `range(d * 8)` that divides by `d` is an example. It counts down
//! from `n` and passes `d` on unchanged:
//!
//! ```text
//! f(n, acc, d) = match n
//!   zero => acc
//!   succ(left) => f(left, acc + x % d, d)
//! f(d * 8, 0, d)
//! ```
//!
//! If `d` is zero then so is `n`, and the loop returns its initial `acc`. So
//! the call can be put under a match:
//!
//! ```text
//! match d
//!   zero => 0
//!   succ(_) => f(d * 8, 0, d)
//! ```
//!
//! Every call of `f` then has a `d` of at least one, so `x % d` is less than
//! `d`. In Faun `x % 0` is `x`, so without this the remainder could be as large
//! as `x`.

use rustc_hash::FxHashMap as HashMap;

use super::recognised::Recognised;
use super::scoped::{self, Origin};
use super::walk::{TopMatch, split_arms, top_match};
use super::{
    Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Intrinsic, Operation, Program, TypeId, TypeShape,
    type_shape,
};

/// Puts each call of such a loop under a match on the parameter that it divides
/// by.
pub(crate) fn entered(program: &mut Program) {
    let recognised = program.recognised();
    let ids: Vec<FnId> = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id))
        .collect();
    let mut walks: HashMap<FnId, Option<Walk>> = HashMap::default();
    for id in ids {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let changes = entries(program, &recognised, &mut walks, id, body);
        if changes.is_empty() {
            continue;
        }
        let rewritten = program.terms.rewrite(body, &mut |terms, id| {
            let entry = changes.get(&id)?;
            let args = terms.store_atoms(entry.args.iter().copied());
            let call = terms.push(Expr::Call(entry.walk, args));
            let nought = terms.push(Expr::Atom(entry.args[entry.answer]));
            let arms = [(entry.ctors[0], nought), (entry.ctors[1], call)].map(|(ctor, tail)| Arm {
                ctor,
                body: terms.store_body(&[], tail),
            });
            Some(Expr::Match(entry.args[entry.by], terms.store_arms(&arms)))
        });
        program.replace_body(id, rewritten);
    }
}

/// Finds the calls in `body` to put under a match.
fn entries(
    program: &Program,
    recognised: &Recognised,
    walks: &mut HashMap<FnId, Option<Walk>>,
    id: FnId,
    body: Body,
) -> HashMap<ExprId, Entry> {
    let mut found = HashMap::default();
    scoped::visit(
        program,
        body,
        &mut scoped::parameters(program, id),
        &mut |expr, origins| {
            let Expr::Call(walk, args) = program.expr(expr) else {
                return;
            };
            if walk == id || recognised.is_recognised(walk) {
                return;
            }
            let Some(shape) = walks
                .entry(walk)
                .or_insert_with(|| Walk::of(program, recognised, walk))
            else {
                return;
            };
            let args = program.atoms(args);
            let nought = |by: &&usize| {
                nought_with(program, recognised, origins, args[shape.count], args[**by])
            };
            let Some(&by) = shape.divisors.iter().find(nought) else {
                return;
            };
            let Some(ctors) = naturals(program, program.params(walk)[by]) else {
                return;
            };
            let entry = Entry {
                walk,
                by,
                answer: shape.answer,
                args: args.to_vec(),
                ctors,
            };
            found.insert(expr, entry);
        },
    );
    found
}

/// A loop that counts down and divides by a parameter.
struct Walk {
    /// The parameters with the count and with the value returned when the count
    /// is zero.
    count: usize,
    answer: usize,
    /// The numbers that the loop passes on unchanged and divides by.
    divisors: Vec<usize>,
}

impl Walk {
    /// Returns the loop that `id` defines, if it matches on a count and returns
    /// one of its parameters when the count is zero.
    fn of(program: &Program, recognised: &Recognised, id: FnId) -> Option<Self> {
        let body = program.function(id).body()?;
        let params = program.params(id);
        let TopMatch {
            subject: count,
            arms,
        } = top_match(program, body)?;
        let TypeShape::Natural { empty, push, .. } = type_shape(program, params[count]) else {
            return None;
        };
        let [done, _] = split_arms(program, arms, empty, push)?.map(|arm| arm.body);
        let Expr::Atom(Atom(answer)) = program.expr(done.tail) else {
            return None;
        };
        let answer = answer.index();
        if answer >= params.len() {
            return None;
        }
        let divisors: Vec<usize> = divided_by(program, recognised, id, body)
            .into_iter()
            .filter(|&at| at != count && is_natural(program, id, at))
            .collect();
        (!divisors.is_empty()).then_some(Self {
            count,
            answer,
            divisors,
        })
    }
}

fn is_natural(program: &Program, id: FnId, at: usize) -> bool {
    naturals(program, program.params(id)[at]).is_some()
}

/// Returns the zero and successor constructors if `ty` is a natural.
fn naturals(program: &Program, ty: TypeId) -> Option<[CtorId; 2]> {
    let TypeShape::Natural { empty, push, .. } = type_shape(program, ty) else {
        return None;
    };
    Some([empty, push])
}

/// Returns the parameters that `body` divides by and that every recursive call
/// passes on unchanged. A division by a remainder of the parameter also counts,
/// because that is zero too if the parameter is.
fn divided_by(program: &Program, recognised: &Recognised, id: FnId, body: Body) -> Vec<usize> {
    let arity = program.params(id).len();
    let mut kept = vec![true; arity];
    // The parameter that each local is, or is a remainder of.
    let mut of: Vec<Option<usize>> = (0..arity).map(Some).collect();
    let mut divisors = Vec::new();
    scoped::visit(
        program,
        body,
        &mut scoped::parameters(program, id),
        &mut |expr, origins| {
            of.resize(origins.len(), None);
            let mut value = None;
            if let Expr::Call(called, args) = program.expr(expr) {
                let args = program.atoms(args);
                if called == id {
                    for (at, arg) in args.iter().enumerate() {
                        kept[at] &= arg.0.index() == at;
                    }
                }
                if let &[left, right] = args {
                    let left = of[left.0.index()];
                    let right = of[right.0.index()];
                    match recognised.operation(called) {
                        Some(Operation::Div) => divisors.extend(right),
                        Some(Operation::Mod) => {
                            divisors.extend(right);
                            value = left;
                        }
                        _ => {}
                    }
                }
            }
            of.push(value);
        },
    );
    divisors.sort_unstable();
    divisors.dedup();
    divisors.retain(|&at| kept[at]);
    divisors
}

/// Returns whether `count` is certainly zero if `by` is. It is if it is `by`, a
/// product with it, a quotient or remainder of it, or the length check of such
/// a value.
fn nought_with(
    program: &Program,
    recognised: &Recognised,
    origins: &[Origin],
    count: Atom,
    by: Atom,
) -> bool {
    if count == by {
        return true;
    }
    let Origin::Binding(wrote) = origins[count.0.index()] else {
        return false;
    };
    let Expr::Call(called, args) = program.expr(wrote) else {
        return false;
    };
    let next = |count: Atom| nought_with(program, recognised, origins, count, by);
    match (program.atoms(args), recognised.operation(called)) {
        (&[length], _) if program.intrinsic(called) == Some(Intrinsic::AsLength) => next(length),
        (&[left, right], Some(Operation::Mul)) => next(left) || next(right),
        (&[left, _], Some(Operation::Div | Operation::Mod)) => next(left),
        _ => false,
    }
}

/// A call to put under a match on its argument `by`. If that is zero, the
/// result is the argument `answer`.
struct Entry {
    walk: FnId,
    by: usize,
    answer: usize,
    args: Vec<Atom>,
    ctors: [CtorId; 2],
}
