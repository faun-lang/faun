//! A counted run of numbers reversed, counted down.
//!
//! A walk building `x, x + c, .. x + (n - 1) c` after a list, as `range`
//! does once built forwards,
//!
//! ```text
//! f(x, n, built) = match n
//!   zero => built
//!   succ(left) => f(x + c, left, built ++ [x])
//! ```
//!
//! started on nothing and reversed onto nothing, builds the same numbers
//! last first, which a walk counting down builds outright:
//!
//! ```text
//! reverse(f(x, n, []), [])  =>  f'(x, n, [])
//! f'(x, n, built) = match n
//!   zero => built
//!   succ(left) => f'(x, left, built ++ [x + left c])
//! ```
//!
//! No list is built to be reversed, and `f'` is a producer as `f` is, so a
//! fold or map reading it can take it in. The step `c` is a constant or a
//! parameter passed on unchanged. Nothing is recognized by name. Enter
//! through [`downward`].

use rustc_hash::FxHashMap as HashMap;

use super::facts::Recognised;
use super::scoped::{self, Origin, is_empty};
use super::walk::{TopMatch, split_arms, top_match};
use super::{
    Atom, Body, ConstId, ConstantView, Expr, ExprId, FnId, Operation, Program, SequenceOperation,
    TypeId, TypeShape, type_shape,
};

/// Rewrite every reversal onto nothing of such a walk started on nothing.
pub(crate) fn downward(program: &mut Program) {
    let recognised = program.recognised().clone();
    let ids: Vec<FnId> = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id))
        .collect();
    // Each walk read, with the parameter it builds on and its walk down.
    let mut downs: HashMap<FnId, Option<(usize, FnId)>> = HashMap::default();
    for id in ids {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let mut changes: HashMap<ExprId, (FnId, Vec<Atom>)> = HashMap::default();
        for (expr, Reversed { walk, args, empty }) in reversals(program, &recognised, id, body) {
            let down = *downs.entry(walk).or_insert_with(|| {
                let counted = Counted::of(program, &recognised, walk)?;
                Some((counted.built, write_down(program, walk, &counted)))
            });
            if let Some((built, down)) = down
                && empty[built]
            {
                changes.insert(expr, (down, args));
            }
        }
        if changes.is_empty() {
            continue;
        }
        let rewritten = program.terms.rewrite(body, &mut |terms, id| {
            let (down, args) = changes.get(&id)?;
            Some(Expr::Call(*down, terms.store_atoms(args.iter().copied())))
        });
        program.replace_body(id, rewritten);
    }
}

/// Every call of a walk reversed onto nothing in `body`.
fn reversals(
    program: &Program,
    recognised: &Recognised,
    id: FnId,
    body: Body,
) -> Vec<(ExprId, Reversed)> {
    let mut found = Vec::new();
    scoped::visit(
        program,
        body,
        &mut scoped::parameters(program, id),
        &mut |expr, origins| {
            if let Some(reversed) = reversed_walk(program, recognised, expr, origins) {
                found.push((expr, reversed));
            }
        },
    );
    found
}

/// A call reversed onto nothing by `expr`.
struct Reversed {
    walk: FnId,
    args: Vec<Atom>,
    /// Which arguments are empty lists.
    empty: Vec<bool>,
}

/// The call of a walk `expr` reverses onto nothing.
fn reversed_walk(
    program: &Program,
    recognised: &Recognised,
    expr: ExprId,
    origins: &[Origin],
) -> Option<Reversed> {
    let Expr::Call(reverse, args) = program.expr(expr) else {
        return None;
    };
    if recognised.sequences[reverse.index()] != Some(SequenceOperation::ReverseOnto) {
        return None;
    }
    let &[list, onto] = program.atoms(args) else {
        return None;
    };
    let Origin::Binding(built) = origins[list.0.index()] else {
        return None;
    };
    let Expr::Call(walk, walk_args) = program.expr(built) else {
        return None;
    };
    if !is_empty(program, origins, onto) || recognised.is_recognised(walk) {
        return None;
    }
    let args = program.atoms(walk_args).to_vec();
    let empty = args
        .iter()
        .map(|&arg| is_empty(program, origins, arg))
        .collect();
    Some(Reversed { walk, args, empty })
}

/// How a step goes from one number to the next.
#[derive(Clone, Copy)]
enum Step {
    One,
    /// A constant, or a parameter passed on unchanged, times the
    /// multiplication.
    Constant(ConstId, FnId),
    Parameter(usize, FnId),
}

/// The parts of a counted walk this rewrites.
#[derive(Clone, Copy)]
struct Counted {
    number: TypeId,
    /// Which parameters are the next number, the count and the list built.
    next: usize,
    count: usize,
    built: usize,
    step: Step,
    append: FnId,
    add: FnId,
}

impl Counted {
    /// The walk `id`, where it matches on a count, answers the list built
    /// once it is nought, and otherwise takes one step.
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
        let [done, more] = split_arms(program, arms, empty, push)?.map(|arm| arm.body);
        let Expr::Atom(Atom(answer)) = program.expr(done.tail) else {
            return None;
        };
        let constants = program
            .bindings(done.bindings)
            .iter()
            .all(|&wrote| matches!(program.expr(wrote), Expr::Con(..) | Expr::Static(_)));
        let built = answer.index();
        if built >= params.len() || !constants {
            return None;
        }
        Self::stepped(program, recognised, id, count, built, more)
    }

    /// The step `more` takes: the number appended, the next one that
    /// number and the step added, and the walk again on one fewer, with
    /// nothing else worked out on the way.
    fn stepped(
        program: &Program,
        recognised: &Recognised,
        id: FnId,
        count: usize,
        built: usize,
        more: Body,
    ) -> Option<Self> {
        let params = program.params(id);
        let arity = params.len();
        // The count's predecessor is the first local of the arm.
        let bindings = program.bindings(more.bindings);
        let bound = |level: usize| bindings.get(level.checked_sub(arity + 1)?).copied();
        let Expr::Call(again, args) = program.expr(more.tail) else {
            return None;
        };
        let args = program.atoms(args);
        (again == id && args.len() == arity && args[count].0.index() == arity).then_some(())?;
        let Expr::Call(append, appended) = program.expr(bound(args[built].0.index())?) else {
            return None;
        };
        let &[onto, Atom(next)] = program.atoms(appended) else {
            return None;
        };
        let next = next.index();
        (next < arity && params[next] == params[count]).then_some(())?;
        let kept = [count, next, built];
        let (add, step) = added(program, recognised, (id, kept), args[next], &bound)?;
        let worked_out = 3 - usize::from(matches!(step, Step::Parameter(..)));
        let unchanged = (0..arity)
            .filter(|at| !kept.contains(at))
            .all(|at| args[at].0.index() == at);
        (recognised.sequences[append.index()] == Some(SequenceOperation::Append)
            && onto.0.index() == built
            && unchanged
            && bindings.len() == worked_out)
            .then_some(Self {
                number: params[count],
                next,
                count,
                built,
                step,
                append,
                add,
            })
    }
}

/// The addition binding `passed`, the number `kept[1]` of walk `id`
/// passes on, where it adds a step to that number, and the step: a
/// constant `bound` in the arm, or a parameter other than those `kept`
/// changes.
fn added(
    program: &Program,
    recognised: &Recognised,
    (id, kept): (FnId, [usize; 3]),
    passed: Atom,
    bound: &impl Fn(usize) -> Option<ExprId>,
) -> Option<(FnId, Step)> {
    let Expr::Call(add, added) = program.expr(bound(passed.0.index())?) else {
        return None;
    };
    let next = kept[1];
    let by = match program.atoms(added) {
        &[Atom(x), Atom(by)] | &[Atom(by), Atom(x)] if x.index() == next => by.index(),
        _ => return None,
    };
    let params = program.params(id);
    let number = params[next];
    let step = match by {
        by if by >= params.len() => step(program, recognised, number, bound(by)?)?,
        by if kept.contains(&by) => return None,
        by => Step::Parameter(by, multiply(program, recognised, number)?),
    };
    (recognised.operations[add.index()] == Some(Operation::Add)).then_some((add, step))
}

/// The constant step `wrote` binds.
fn step(program: &Program, recognised: &Recognised, number: TypeId, wrote: ExprId) -> Option<Step> {
    let Expr::Static(value) = program.expr(wrote) else {
        return None;
    };
    let one = matches!(program.constant(value).view(),
        ConstantView::Natural(number) if number.try_u64().ok() == Some(1));
    Some(if one {
        Step::One
    } else {
        Step::Constant(value, multiply(program, recognised, number)?)
    })
}

fn multiply(program: &Program, recognised: &Recognised, number: TypeId) -> Option<FnId> {
    recognised.operation_over(program, Operation::Mul, &[number, number], number)
}

/// The walk counting down that builds what `walk` builds, reversed.
fn write_down(program: &mut Program, walk: FnId, counted: &Counted) -> FnId {
    let Counted {
        number,
        next,
        count,
        built,
        step,
        append,
        add,
    } = *counted;
    let params = program.params(walk).to_vec();
    let result = program.function(walk).result;
    let name = format!("{}.down", program.name(program.function(walk).name));
    let down = program.declare(&name, &params, result);
    program.define(down, |b, args| {
        b.match_(args[count], number, |b, _, fields| {
            let &[left] = fields else {
                return args[built];
            };
            let offset = match step {
                Step::One => left,
                Step::Constant(value, mul) => {
                    let by = b.known(value);
                    b.call(mul, &[left, by])
                }
                Step::Parameter(by, mul) => b.call(mul, &[left, args[by]]),
            };
            let element = b.call(add, &[args[next], offset]);
            let appended = b.call(append, &[args[built], element]);
            let mut again = args.to_vec();
            again[count] = left;
            again[built] = appended;
            b.call(down, &again)
        })
    });
    down
}
