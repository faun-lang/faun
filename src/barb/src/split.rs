//! Splits a counted loop into a copy for small numbers and the original.
//!
//! A test before the loop checks that its counts are small, and then calls the
//! copy, where a target can use narrower numbers. This saves work in every
//! round, such as allocating large naturals. Only innermost loops are split,
//! because the test runs once for each time the loop starts.

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::{
    Arm, Atom, Body, ConstId, ConstantView, CtorId, Expr, ExprId, FnId, Local, Operation, Program,
    Range, SequenceOperation, TypeId, TypeShape, type_shape, walk,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Counted {
    pub most: u64,
    pub longest: Option<u64>,
    pub sequences: CountedSequences,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CountedSequences {
    Preserve,
    Rewrite,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fallback {
    Original,
    OutOfMemory,
}

struct GuardedWalk {
    id: FnId,
    positions: Vec<usize>,
    fallback: Fallback,
}

#[must_use]
pub(crate) fn counted(program: &Program, options: Counted) -> Option<Program> {
    let recognised = program.recognition();
    let found: Vec<_> = (0..program.functions().len())
        .map(FnId::at)
        .filter(|&id| id != program.entry())
        .filter_map(|id| guarded(program, &recognised, id, options.sequences))
        .collect();
    if found.is_empty() {
        return None;
    }
    let mut split = program.clone();
    let walks: Vec<Walk> = found
        .into_iter()
        .filter_map(|found| {
            // A loop that builds a list can't take more steps than a list can
            // have elements.
            let most = match found.fallback {
                Fallback::Original => options.most,
                Fallback::OutOfMemory => options.longest?,
            };
            declared(&mut split, &recognised, &found, most)
        })
        .collect();
    let bodies = redirect_calls(&mut split, &recognised, &walks);
    if bodies.is_empty() {
        return None;
    }
    split.replace_bodies(bodies);
    let copies = walks
        .iter()
        .flat_map(|walk| [copied(&mut split, walk), dispatch(&mut split, walk)])
        .collect();
    split.replace_bodies(copies);
    debug_assert!(super::validate(&split).is_ok(), "a split program validates");
    Some(split)
}

fn declared(
    split: &mut Program,
    recognised: &Recognised,
    found: &GuardedWalk,
    most: u64,
) -> Option<Walk> {
    let id = found.id;
    let below = most.checked_add(1)?;
    let tests: Vec<Test> = found
        .positions
        .iter()
        .map(|&at| {
            let ty = split.params(id)[at];
            let less = less_than(split, recognised, ty)?;
            let bound = split.intern_number(ty, below).ok()?;
            Some(Test { at, less, bound })
        })
        .collect::<Option<_>>()?;
    let name = format!("{}.counted", split.name(split.function(id).name));
    let params = split.params(id).to_vec();
    let result = split.function(id).result;
    let copy = split.declare(&name, &params, result);
    let dispatch = split.declare(&format!("{name}.asked"), &params, result);
    let fails =
        (found.fallback == Fallback::OutOfMemory).then(|| split.declare(TOO_LONG, &[], result));
    Some(Walk {
        id,
        copy,
        dispatch,
        tests,
        most,
        fails,
    })
}

/// Read every body before replacing any, so that all the original calls are
/// found.
fn redirect_calls(
    split: &mut Program,
    recognised: &Recognised,
    walks: &[Walk],
) -> Vec<FunctionBody> {
    let mut bodies = Vec::new();
    for at in 0..split.functions().len() {
        let id = FnId::at(at);
        let Some(body) = split.function(id).body() else {
            continue;
        };
        if recognised.is_recognised(id) || !calls_a_walk(split, body, id, walks) {
            continue;
        }
        let arity = split.params(id).len();
        let known = known_arguments(split, body, arity);
        let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let mut edit = |program: &mut Program, scope: &mut Scope, from: ExprId, expr: Expr| {
            let Expr::Call(callee, args) = expr else {
                return expr;
            };
            let Some(walk) = walks.iter().find(|walk| walk.id == callee && callee != id) else {
                return expr;
            };
            let known_args = known
                .iter()
                .find(|(call, _)| *call == from)
                .map(|(_, known)| known.as_slice());
            let check = dispatch_check(program, walk, known_args, walk.most);
            redirected(program, scope, walk, check, args).unwrap_or(expr)
        };
        bodies.push(FunctionBody::new(
            id,
            copy::body(split, body, locals, arity, Some(&mut edit)),
        ));
    }
    bodies
}

/// Returns the replacement for a call of `walk` with `args`, or nothing if the
/// call stays.
fn redirected(
    program: &mut Program,
    scope: &mut Scope,
    walk: &Walk,
    check: DispatchCheck,
    args: Range,
) -> Option<Expr> {
    Some(match check {
        // If the count is too large, the test stops the program. Testing in the
        // caller lets the code after the call rely on the count being small.
        DispatchCheck::Unknown if walk.fails.is_some() => {
            let args = program.atoms(args).to_vec();
            let tests: Vec<&Test> = walk.tests.iter().collect();
            build_dispatch(program, scope, walk, &tests, &args)
        }
        DispatchCheck::Unknown => Expr::Call(walk.dispatch, args),
        DispatchCheck::Fits => Expr::Call(walk.copy, args),
        DispatchCheck::Outside if walk.fails.is_some() => Expr::Call(walk.dispatch, args),
        DispatchCheck::Outside => return None,
    })
}

fn copied(split: &mut Program, walk: &Walk) -> FunctionBody {
    let arity = split.params(walk.id).len();
    let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
    let mut edit = |_: &mut Program, _: &mut Scope, _: ExprId, expr: Expr| match expr {
        Expr::Call(callee, args) if callee == walk.id => Expr::Call(walk.copy, args),
        Expr::Call(..) | Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) | Expr::Match(..) => expr,
    };
    let body = split.function(walk.id).body().expect("a walk has a body");
    FunctionBody::new(
        walk.copy,
        copy::body(split, body, locals, arity, Some(&mut edit)),
    )
}

fn dispatch(split: &mut Program, walk: &Walk) -> FunctionBody {
    let arity = split.params(walk.id).len();
    let params: Vec<Atom> = (0..arity).map(|at| Atom(Local::at(at))).collect();
    let tests: Vec<&Test> = walk.tests.iter().collect();
    let mut scope = Scope::at(arity);
    let result = build_dispatch(split, &mut scope, walk, &tests, &params);
    let result = copy::push(split, &mut scope, result);
    FunctionBody::new(walk.dispatch, copy::close(split, scope, result))
}

struct Walk {
    id: FnId,
    copy: FnId,
    /// Tests the inputs before calling `copy`. It is a separate definition so
    /// that `copy` gets its small inputs as parameters.
    dispatch: FnId,
    tests: Vec<Test>,
    most: u64,
    /// The call to make if the count is too large for a list, when the loop
    /// builds one. Such a loop can't finish.
    fails: Option<FnId>,
}

/// The external that a loop calls if the list it would build is too long.
///
/// Lowering reports it as a failed allocation. It never returns, so the
/// analysis gives it no result.
pub const TOO_LONG: &str = "faun.too_long";

/// The external that checks that a number fits as a list length on the target.
///
/// Fusion calls it when it removes a list, because building a list that is too
/// long would have failed. Lowering reports a failed allocation if the number
/// doesn't fit.
pub const AS_LENGTH: &str = "faun.as_length";

pub(crate) fn as_length(program: &Program, id: FnId) -> bool {
    match &program.function(id).definition {
        super::Definition::External { symbol } => program.name(*symbol) == AS_LENGTH,
        super::Definition::Body(_) => false,
    }
}

pub(crate) fn never_returns(program: &Program, id: FnId) -> bool {
    match &program.function(id).definition {
        super::Definition::External { symbol } => program.name(*symbol) == TOO_LONG,
        super::Definition::Body(_) => false,
    }
}

struct Test {
    at: usize,
    less: (FnId, CtorId, CtorId),
    bound: ConstId,
}

#[derive(Clone, Copy)]
enum DispatchCheck {
    Fits,
    Outside,
    Unknown,
}

fn dispatch_check(
    program: &Program,
    walk: &Walk,
    known: Option<&[Option<ConstId>]>,
    most: u64,
) -> DispatchCheck {
    let mut needs_check = false;
    for test in &walk.tests {
        match known.and_then(|known| known[test.at]) {
            Some(value) => {
                let ConstantView::Natural(natural) = program.constant(value).view() else {
                    return DispatchCheck::Outside;
                };
                if !natural.try_u64().is_ok_and(|value| value <= most) {
                    return DispatchCheck::Outside;
                }
            }
            None => needs_check = true,
        }
    }
    if needs_check {
        DispatchCheck::Unknown
    } else {
        DispatchCheck::Fits
    }
}

fn build_dispatch(
    program: &mut Program,
    scope: &mut Scope,
    walk: &Walk,
    tests: &[&Test],
    args: &[Atom],
) -> Expr {
    let operands = program.terms.store_atoms(args.iter().copied());
    let Some((test, rest)) = tests.split_first() else {
        return Expr::Call(walk.copy, operands);
    };
    let bound = copy::push(program, scope, Expr::Static(test.bound));
    let (less, yes, no) = test.less;
    let compared = program
        .terms
        .store_atoms([args[test.at], bound].into_iter());
    let below = copy::push(program, scope, Expr::Call(less, compared));
    let mut inner = Scope::at(scope.level);
    let result = build_dispatch(program, &mut inner, walk, rest, args);
    let result = copy::push(program, &mut inner, result);
    let yes_body = copy::close(program, inner, result);
    let tail = match walk.fails {
        Some(fail) => {
            let none = program.terms.store_atoms(std::iter::empty());
            program.terms.push(Expr::Call(fail, none))
        }
        None => program.terms.push(Expr::Call(walk.id, operands)),
    };
    let no_body = program.terms.store_body(&[], tail);
    let mut arms = [
        Arm {
            ctor: yes,
            body: yes_body,
        },
        Arm {
            ctor: no,
            body: no_body,
        },
    ];
    arms.sort_by_key(|arm| program.tag(arm.ctor));
    let arms = program.terms.store_arms(&arms);
    Expr::Match(below, arms)
}

fn calls_a_walk(program: &Program, body: Body, id: FnId, walks: &[Walk]) -> bool {
    walk::within(program, body).any(|expr| {
        matches!(program.expr(expr), Expr::Call(callee, _)
            if callee != id && walks.iter().any(|walk| walk.id == callee))
    })
}

fn known_arguments(
    program: &Program,
    body: Body,
    arity: usize,
) -> Vec<(ExprId, Vec<Option<ConstId>>)> {
    let mut found = Vec::new();
    scoped(program, body, &mut vec![None; arity], &mut |expr, bound| {
        if let Expr::Call(_, args) = program.expr(expr) {
            let known = program
                .atoms(args)
                .iter()
                .map(|atom| match bound.get(atom.0.index()) {
                    Some(Some(binding)) => match program.expr(*binding) {
                        Expr::Static(value) => Some(value),
                        _ => None,
                    },
                    _ => None,
                })
                .collect();
            found.push((expr, known));
        }
    });
    found
}

pub(super) fn scoped(
    program: &Program,
    body: Body,
    bound: &mut Vec<Option<ExprId>>,
    visit: &mut impl FnMut(ExprId, &[Option<ExprId>]),
) {
    let depth = bound.len();
    for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
        visit(expr, bound);
        if let Expr::Match(_, arms) = program.expr(expr) {
            for arm in program.arms(arms) {
                let fields = program.fields(arm.ctor).len();
                bound.extend(std::iter::repeat_n(None, fields));
                scoped(program, arm.body, bound, visit);
                bound.truncate(bound.len() - fields);
            }
        }
        bound.push(Some(expr));
    }
    bound.truncate(depth);
}

fn less_than(
    program: &Program,
    recognised: &Recognised,
    ty: TypeId,
) -> Option<(FnId, CtorId, CtorId)> {
    (0..program.functions().len()).map(FnId::at).find_map(|id| {
        let Some(Operation::LessThan { yes, no }) = recognised.operations[id.index()] else {
            return None;
        };
        (program.params(id) == [ty, ty]).then_some((id, yes, no))
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Kept,
    Down,
    Up(Stride),
}

/// The amount that a count goes up by.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stride {
    Constant,
    /// The kept parameter at this position.
    Kept(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RecursiveArgument {
    Local(usize),
    Step(usize),
    /// The sum of two parameters.
    StepBy(usize, usize),
    Other,
}

fn guarded(
    program: &Program,
    recognised: &Recognised,
    id: FnId,
    sequences: CountedSequences,
) -> Option<GuardedWalk> {
    if recognised.is_recognised(id) {
        return None;
    }
    let body = program.function(id).body()?;
    if walks_within(program, recognised, id, body) {
        return None;
    }
    let params = program.params(id);
    let calls = self_calls(program, recognised, id, body);
    if calls.is_empty() {
        return None;
    }
    // A loop that passes a sequence on unchanged may be counting its positions,
    // which the sequence's length already limits.
    let keeps_a_sequence = (0..params.len()).any(|at| {
        let original = RecursiveArgument::Local(at);
        matches!(type_shape(program, params[at]), TypeShape::Sequence { .. })
            && (sequences == CountedSequences::Preserve
                || calls.iter().all(|call| call[at] == original))
    });
    if keeps_a_sequence {
        return None;
    }
    let down = counted_down(program, id, body, &calls);
    let roles = roles(program, id, down, &calls);
    let function = FunctionBody::new(id, body);
    let fallback = if roles.iter().any(|role| matches!(role, Some(Role::Up(_)))) {
        Fallback::Original
    } else if counts_a_growing_list(program, recognised, function, down, &calls) {
        Fallback::OutOfMemory
    } else {
        return None;
    };
    Some(GuardedWalk {
        id,
        positions: guarded_positions(program, recognised, body, down, &roles)?,
        fallback,
    })
}

fn guarded_positions(
    program: &Program,
    recognised: &Recognised,
    body: Body,
    down: Option<usize>,
    roles: &[Option<Role>],
) -> Option<Vec<usize>> {
    // A count that goes up by an unchanged parameter is limited only if that
    // parameter is too.
    let mut guarded: Vec<usize> = (0..roles.len())
        .flat_map(|at| match roles[at] {
            Some(Role::Down | Role::Up(Stride::Constant)) => vec![at],
            Some(Role::Up(Stride::Kept(by))) => vec![at, by],
            Some(Role::Kept) | None => vec![],
        })
        .collect();
    if down.is_none() {
        let kept = compared(program, recognised, body, roles.len(), roles);
        if kept.is_empty() {
            return None;
        }
        guarded.extend(kept);
    }
    guarded.sort_unstable();
    guarded.dedup();
    Some(guarded)
}

fn counts_a_growing_list(
    program: &Program,
    recognised: &Recognised,
    FunctionBody { function: id, body }: FunctionBody,
    down: Option<usize>,
    calls: &[Vec<RecursiveArgument>],
) -> bool {
    let arity = program.params(id).len();
    down.is_some_and(|on| only_counts(program, body, on, arity, calls.len()))
        && grows_a_list(program, recognised, id, body)
}

fn grows_a_list(program: &Program, recognised: &Recognised, id: FnId, body: Body) -> bool {
    let params = program.params(id);
    let arity = params.len();
    let mut grown: Vec<Vec<bool>> = Vec::new();
    scoped(program, body, &mut vec![None; arity], &mut |expr, bound| {
        if let Expr::Call(callee, args) = program.expr(expr)
            && callee == id
        {
            let args = program.atoms(args);
            let pushed = (0..arity)
                .map(|at| pushes_onto(program, recognised, bound, args[at], at))
                .collect();
            grown.push(pushed);
        }
    });
    !grown.is_empty() && (0..arity).any(|at| grown.iter().all(|call| call[at]))
}

fn pushes_onto(
    program: &Program,
    recognised: &Recognised,
    bound: &[Option<ExprId>],
    atom: Atom,
    at: usize,
) -> bool {
    let Some(Some(expr)) = bound.get(atom.0.index()) else {
        return false;
    };
    let is_param = |atom: Atom| atom.0.index() == at && matches!(bound.get(at), Some(None));
    match program.expr(*expr) {
        Expr::Con(ctor, fields) => {
            let owner = program.ctor(ctor).owner;
            let TypeShape::Sequence {
                push, recursive, ..
            } = type_shape(program, owner)
            else {
                return false;
            };
            ctor == push && is_param(program.atoms(fields)[recursive])
        }
        Expr::Call(callee, args) => {
            recognised.sequences.get(callee.index()) == Some(&Some(SequenceOperation::Append))
                && is_param(program.atoms(args)[0])
        }
        Expr::Atom(_) | Expr::Static(_) | Expr::Match(..) => false,
    }
}

fn only_counts(program: &Program, body: Body, on: usize, arity: usize, calls: usize) -> bool {
    let Some(walk::TopMatch { arms, .. }) = walk::top_match(program, body) else {
        return false;
    };
    let reads = |level: usize| {
        program
            .arms(arms)
            .iter()
            .map(|arm| walk::reads(program, walk::within(program, arm.body), level))
            .sum::<usize>()
    };
    reads(on) == 0 && reads(arity) == calls
}

fn walks_within(program: &Program, recognised: &Recognised, id: FnId, body: Body) -> bool {
    walk::within(program, body).any(|expr| {
        matches!(program.expr(expr), Expr::Call(callee, _) if callee != id
            && !recognised.is_recognised(callee)
            && program.function(callee).body().is_some_and(|inner| walk::calls(program, inner, callee)))
    })
}

pub(super) fn self_calls(
    program: &Program,
    recognised: &Recognised,
    id: FnId,
    body: Body,
) -> Vec<Vec<RecursiveArgument>> {
    let mut calls = Vec::new();
    let arity = program.params(id).len();
    scoped(program, body, &mut vec![None; arity], &mut |expr, bound| {
        if let Expr::Call(callee, args) = program.expr(expr)
            && callee == id
        {
            let arguments = program
                .atoms(args)
                .iter()
                .map(|&atom| argument_source(program, recognised, bound, atom))
                .collect();
            calls.push(arguments);
        }
    });
    calls
}

fn counted_down(
    program: &Program,
    id: FnId,
    body: Body,
    calls: &[Vec<RecursiveArgument>],
) -> Option<usize> {
    let params = program.params(id);
    let walk::TopMatch { subject: on, arms } = walk::top_match(program, body)?;
    let TypeShape::Natural { empty, push, .. } = type_shape(program, params[on]) else {
        return None;
    };
    let [zero, _] = walk::split_arms(program, arms, empty, push)?;
    let again = walk::calls(program, zero.body, id);
    let stepped = calls
        .iter()
        .all(|call| call[on] == RecursiveArgument::Local(params.len()));
    (!again && stepped).then_some(on)
}

fn roles(
    program: &Program,
    id: FnId,
    down: Option<usize>,
    calls: &[Vec<RecursiveArgument>],
) -> Vec<Option<Role>> {
    let params = program.params(id);
    let natural = |at: usize| matches!(type_shape(program, params[at]), TypeShape::Natural { .. });
    // `at` can be a field that a match bound. Its level is after the
    // parameters.
    let kept = |at: usize| {
        at < params.len()
            && natural(at)
            && down != Some(at)
            && calls
                .iter()
                .all(|call| call[at] == RecursiveArgument::Local(at))
    };
    (0..params.len())
        .map(|at| {
            if !natural(at) {
                None
            } else if down == Some(at) {
                Some(Role::Down)
            } else if kept(at) {
                Some(Role::Kept)
            } else {
                stepped_up(calls, at, kept).map(Role::Up)
            }
        })
        .collect()
}

/// Returns the amount that every recursive call adds to parameter `at`. This is
/// a constant, or the same parameter in every call if the loop passes that
/// parameter on unchanged.
fn stepped_up(
    calls: &[Vec<RecursiveArgument>],
    at: usize,
    kept: impl Fn(usize) -> bool,
) -> Option<Stride> {
    if calls
        .iter()
        .all(|call| call[at] == RecursiveArgument::Step(at))
    {
        return Some(Stride::Constant);
    }
    let by = calls.iter().map(|call| match call[at] {
        RecursiveArgument::StepBy(from, by) if from == at && kept(by) => Some(by),
        RecursiveArgument::StepBy(by, from) if from == at && kept(by) => Some(by),
        _ => None,
    });
    let mut by = by.collect::<Option<Vec<usize>>>()?;
    by.dedup();
    match by.as_slice() {
        &[by] => Some(Stride::Kept(by)),
        _ => None,
    }
}

fn argument_source(
    program: &Program,
    recognised: &Recognised,
    bound: &[Option<ExprId>],
    atom: Atom,
) -> RecursiveArgument {
    let level = atom.0.index();
    let Some(Some(expr)) = bound.get(level) else {
        return RecursiveArgument::Local(level);
    };
    let Expr::Call(callee, args) = program.expr(*expr) else {
        return RecursiveArgument::Other;
    };
    if recognised.operations[callee.index()] != Some(Operation::Add) {
        return RecursiveArgument::Other;
    }
    let constant = |atom: Atom| {
        matches!(bound.get(atom.0.index()), Some(Some(expr))
            if matches!(program.expr(*expr), Expr::Static(_)))
    };
    let param =
        |atom: Atom| matches!(bound.get(atom.0.index()), Some(None)).then_some(atom.0.index());
    match *program.atoms(args) {
        [a, b] if constant(b) => param(a).map_or(RecursiveArgument::Other, RecursiveArgument::Step),
        [a, b] if constant(a) => param(b).map_or(RecursiveArgument::Other, RecursiveArgument::Step),
        [a, b] => match (param(a), param(b)) {
            (Some(a), Some(b)) => RecursiveArgument::StepBy(a, b),
            _ => RecursiveArgument::Other,
        },
        _ => RecursiveArgument::Other,
    }
}

fn compared(
    program: &Program,
    recognised: &Recognised,
    body: Body,
    arity: usize,
    roles: &[Option<Role>],
) -> Vec<usize> {
    let mut kept = Vec::new();
    for expr in walk::within(program, body) {
        let Expr::Call(callee, args) = program.expr(expr) else {
            continue;
        };
        if !matches!(
            recognised.operations[callee.index()],
            Some(Operation::LessThan { .. })
        ) {
            continue;
        }
        let &[a, b] = program.atoms(args) else {
            continue;
        };
        let (a, b) = (a.0.index(), b.0.index());
        if a >= arity || b >= arity {
            continue;
        }
        match (roles[a], roles[b]) {
            (Some(Role::Up(_)), Some(Role::Kept)) => kept.push(b),
            (Some(Role::Kept), Some(Role::Up(_))) => kept.push(a),
            _ => {}
        }
    }
    kept
}

#[cfg(test)]
mod tests {
    use super::super::fixture::{Library, enter};
    use super::super::{Expr, FnId, Program, validate, walk};
    use super::counted;
    use crate::constructor;

    fn program(most: u64) -> (Program, FnId, [FnId; 3]) {
        let mut lib = Library::new();
        let (one, scale) = (lib.number(1), lib.number(7919));
        let (zero, small, large) = (lib.number(0), lib.number(5), lib.number(most + 1));
        let nat = lib.nat;
        let p = &mut lib.program;
        let w = p.declare("w", &[nat, nat, nat], nat);
        p.define(w, |b, args| {
            let [i, n, total] = [args[0], args[1], args[2]];
            b.match_(n, nat, |b, ctor, fields| {
                if ctor == lib.zero {
                    return total;
                }
                let one = b.known(one);
                let next = b.call(lib.add, &[i, one]);
                let scale = b.known(scale);
                let step = b.call(lib.mul, &[i, scale]);
                let total = b.call(lib.add, &[total, step]);
                b.call(w, &[next, fields[0], total])
            })
        });
        let mut callers = [w; 3];
        for (at, count) in [None, Some(small), Some(large)].into_iter().enumerate() {
            let caller = p.declare(&format!("caller{at}"), &[nat], nat);
            p.define(caller, |b, args| {
                let start = b.known(zero);
                let n = count.map_or(args[0], |count| b.known(count));
                b.call(w, &[start, n, start])
            });
            callers[at] = caller;
        }
        let entry = enter(p, &callers);
        p.set_entry(entry);
        validate(p).expect("a valid program");
        (lib.program, w, callers)
    }

    fn called(program: &Program, from: FnId) -> Vec<String> {
        let body = program.function(from).body().expect("a body");
        walk::within(program, body)
            .filter_map(|expr| match program.expr(expr) {
                Expr::Call(callee, _) => {
                    Some(program.name(program.function(callee).name).to_owned())
                }
                _ => None,
            })
            .collect()
    }

    #[test]
    fn guards_narrow_counted_copy() {
        let most = 1000;
        let (program, w, [outside, small, large]) = program(most);
        let split = counted(
            &program,
            super::Counted {
                most,
                longest: None,
                sequences: super::CountedSequences::Rewrite,
            },
        )
        .expect("a counted walk to split");
        validate(&split).expect("a valid split program");
        assert_eq!(called(&split, outside), ["w.counted.asked"]);
        assert_eq!(called(&split, small), ["w.counted"]);
        assert_eq!(called(&split, large), ["w"]);
        let copy = (0..split.functions().len())
            .map(FnId::at)
            .find(|&id| split.name(split.function(id).name) == "w.counted")
            .expect("the copy");
        let facts = split.analyze();
        let counted_up = facts.parameter_bounds(copy)[0]
            .high
            .expect("a bound on the copy's count up");
        assert!(counted_up <= 2 * most, "{counted_up}");
        assert_eq!(facts.parameter_bounds(w)[0].high, None);
        assert!(
            counted(
                &program,
                super::Counted {
                    most,
                    longest: None,
                    sequences: super::CountedSequences::Preserve
                }
            )
            .is_some()
        );
    }

    #[test]
    fn splits_only_counted_loops() {
        let mut lib = Library::new();
        let nat = lib.nat;
        let p = &mut lib.program;
        let down = p.declare("down", &[nat, nat], nat);
        p.define(down, |b, args| {
            b.match_(args[0], nat, |b, ctor, fields| {
                if ctor == lib.zero {
                    return args[1];
                }
                let total = b.call(lib.add, &[args[1], args[1]]);
                b.call(down, &[fields[0], total])
            })
        });
        let entry = enter(p, &[down]);
        p.set_entry(entry);
        validate(p).expect("a valid program");
        assert!(
            counted(
                &lib.program,
                super::Counted {
                    most: 1000,
                    longest: Some(1 << 20),
                    sequences: super::CountedSequences::Rewrite
                }
            )
            .is_none()
        );
    }

    /// `stride(j, p, max, total)` adds `j`, `j + p` and so on to `total`, up to
    /// `max`. If `grows` is set, `p` goes up by one in each call.
    fn strided(grows: bool) -> (Program, FnId) {
        let mut lib = Library::new();
        let (nat, one) = (lib.nat, lib.number(1));
        let p = &mut lib.program;
        let stride = p.declare("stride", &[nat, nat, nat, nat], nat);
        p.define(stride, |b, args| {
            let [j, step, most, total] = [args[0], args[1], args[2], args[3]];
            let past = b.call(lib.less_than, &[most, j]);
            b.match_(past, lib.bool_, |b, ctor, _| {
                if ctor == lib.true_ {
                    return total;
                }
                let next = b.call(lib.add, &[j, step]);
                let wider = if grows {
                    let one = b.known(one);
                    b.call(lib.add, &[step, one])
                } else {
                    step
                };
                let total = b.call(lib.add, &[total, j]);
                b.call(stride, &[next, wider, most, total])
            })
        });
        let caller = p.declare("caller", &[nat, nat, nat], nat);
        p.define(caller, |b, args| {
            b.call(stride, &[args[0], args[1], args[2], args[0]])
        });
        let entry = enter(p, &[caller]);
        p.set_entry(entry);
        validate(p).expect("a valid program");
        (lib.program, caller)
    }

    #[test]
    fn splits_walk_stepped_by_kept_parameter() {
        let options = super::Counted {
            most: 1000,
            longest: None,
            sequences: super::CountedSequences::Rewrite,
        };
        let (program, caller) = strided(false);
        let split = counted(&program, options).expect("a walk stepped by its stride to split");
        validate(&split).expect("a valid split program");
        assert_eq!(called(&split, caller), ["stride.counted.asked"]);
        let copy = (0..split.functions().len())
            .map(FnId::at)
            .find(|&id| split.name(split.function(id).name) == "stride.counted")
            .expect("the copy");
        let counted_up = split.analyze().parameter_bounds(copy)[0]
            .high
            .expect("a bound on the copy's position");
        assert!(counted_up <= 2 * 1000, "{counted_up}");
        let (program, _) = strided(true);
        assert!(counted(&program, options).is_none(), "a stride that grows");
    }

    /// `sums(total, n)` adds a field of its match on `n` to `total`. The field
    /// isn't a parameter that the loop passes on unchanged.
    #[test]
    fn steps_by_no_field_of_a_match() {
        let mut lib = Library::new();
        let nat = lib.nat;
        let p = &mut lib.program;
        let sums = p.declare("sums", &[nat, nat], nat);
        p.define(sums, |b, args| {
            b.match_(args[1], nat, |b, ctor, fields| {
                if ctor == lib.zero {
                    return args[0];
                }
                let total = b.call(lib.add, &[args[0], fields[0]]);
                b.call(sums, &[total, fields[0]])
            })
        });
        let entry = enter(p, &[sums]);
        p.set_entry(entry);
        validate(p).expect("a valid program");
        let split = counted(
            &lib.program,
            super::Counted {
                most: 1000,
                longest: None,
                sequences: super::CountedSequences::Rewrite,
            },
        );
        assert!(split.is_none());
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "two walks building lists, one counting alone, and their callers"
    )]
    fn splits_counted_list_producer() {
        let mut lib = Library::new();
        let (nat, zero) = (lib.nat, lib.zero);
        let p = &mut lib.program;
        let list = p.declare_type("List");
        p.define_type(
            list,
            &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
        );
        let (nil, cons) = (p.ctor_at(list, 0), p.ctor_at(list, 1));
        let repeat = p.declare("repeat", &[nat, nat, list], list);
        p.define(repeat, |b, args| {
            b.match_(args[1], nat, |b, ctor, fields| {
                if ctor == zero {
                    return args[2];
                }
                let built = b.con(cons, &[args[0], args[2]]);
                b.call(repeat, &[args[0], fields[0], built])
            })
        });
        let placed = p.declare("placed", &[nat, nat, list], list);
        p.define(placed, |b, args| {
            b.match_(args[1], nat, |b, ctor, fields| {
                if ctor == zero {
                    return args[2];
                }
                let built = b.con(cons, &[fields[0], args[2]]);
                b.call(placed, &[args[0], fields[0], built])
            })
        });
        let callers = [repeat, placed].map(|walk| {
            let caller = p.declare("caller", &[nat, nat], list);
            p.define(caller, |b, args| {
                let empty = b.con(nil, &[]);
                b.call(walk, &[args[0], args[1], empty])
            });
            caller
        });
        let entry = enter(p, &callers);
        p.set_entry(entry);
        validate(p).expect("a valid program");
        let split = counted(
            &lib.program,
            super::Counted {
                most: 1000,
                longest: Some(1 << 20),
                sequences: super::CountedSequences::Rewrite,
            },
        )
        .expect("a counted walk to split");
        // The caller tests the count itself, so the code after the call can
        // rely on the count being small.
        assert_eq!(
            called(&split, callers[0]),
            ["less_than", "faun.too_long", "repeat.counted"]
        );
        assert_eq!(called(&split, callers[1]), ["placed"]);
    }
}
