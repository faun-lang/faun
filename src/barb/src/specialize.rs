//! Moves known arguments into the definition that receives them.
//!
//! A recursive definition often passes some parameters on to itself unchanged.
//! If a caller passes a known value there, the definition can bind that value
//! itself. Expressions on it, such as its length, can then be folded, and known
//! bytes can be read from the executable instead of being built.
//!
//! If every outside call passes the same value, the definition binds it first
//! and reads it from there:
//!
//! ```text
//! f(k, n) = ... f(k, n') ...        called as f(K, a), f(K, b)
//! f(k, n) = k' = K; ... f(k', n') ...
//! ```
//!
//! The parameter is still there but is never read, so no caller changes.
//! Machine IR keeps nothing for a parameter that isn't read.
//!
//! If callers pass different values, each value gets its own copy of the
//! definition:
//!
//! ```text
//! f(k, n) = ... f(k, n') ...        called as f(K, a), f(L, b)
//! f.1(k, n) = k' = K; ... f.1(k', n') ...     called as f.1(K, a)
//! f.2(k, n) = k' = L; ... f.2(k', n') ...     called as f.2(L, b)
//! ```
//!
//! A copy is kept only if simplifying it decides a match with two or more arms,
//! which shows as fewer such matches than in the original. Without this rule, a
//! program that writes many known strings through one loop would get a copy of
//! the loop for each string. Calls that pass the value are redirected to a kept
//! copy. A rejected copy has no callers and is swept.
//!
//! The copies are made first. Then shared values are bound, and the calls are
//! read again until there is nothing more to bind, because a definition that
//! binds a value may pass it to the next one.
//!
//! Only calls from definitions that the entry reaches count, since the others
//! are swept. Constants are compared by identity, so equal constants that were
//! interned separately count as different.

use super::program::FunctionBody;
use rustc_hash::FxHashSet as HashSet;

use super::{Atom, Body, ConstId, Expr, ExprId, FnId, Program};
use super::{Scope, copy};

const COPIES: usize = 4;
/// The size of the largest definition that is copied, as `inline::cost`
/// measures.
const LARGEST: usize = 4096;
/// A copy up to this size is kept if it decides any match.
pub(super) const SMALL: usize = 256;

/// Copies definitions for the different values that callers pass, then binds
/// the values that all callers share. Simplifies every definition that got a
/// value.
pub(crate) fn specialize(program: &mut Program) {
    let mut sites = collect_sites(program);
    if copy_for_values(program, &sites) {
        sites = collect_sites(program);
    }
    // A definition that binds a value may pass it on to its callees.
    let mut bound_parameters = HashSet::default();
    let mut changed = Vec::new();
    loop {
        let more = bind_shared_constants(program, &sites, &mut bound_parameters);
        if more.is_empty() {
            break;
        }
        changed.extend(more);
        sites = collect_sites(program);
    }
    changed.sort_unstable();
    changed.dedup();
    super::normalize::resimplify(program, &changed);
}

struct Candidate<'a> {
    original: FnId,
    copy: FnId,
    key: &'a Key,
}

fn distinct_keys(calls: &[Call]) -> Vec<&Key> {
    let mut keys = Vec::new();
    for call in calls {
        if !keys.contains(&&call.key) {
            keys.push(&call.key);
            // At most one distinct key has no known values.
            if keys.len() > COPIES {
                break;
            }
        }
    }
    keys
}

/// Returns whether any calls changed. Rejected copies are unreachable, so
/// their calls don't invalidate the existing sites.
fn copy_for_values(program: &mut Program, sites: &[Vec<Call>]) -> bool {
    let mut candidates = Vec::new();
    for (at, calls) in sites.iter().enumerate() {
        let id = FnId::at(at);
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let keys = distinct_keys(calls);
        // If there is only one key, bind it in the original.
        if keys.len() < 2
            || super::inline::cost(program, body) > LARGEST
            || branches(program, body) == 0
        {
            continue;
        }
        for key in keys.into_iter().filter(|key| key.known()).take(COPIES) {
            candidates.push(Candidate {
                original: id,
                copy: copied(program, id, body, key),
                key,
            });
        }
    }
    let copies: Vec<_> = candidates.iter().map(|candidate| candidate.copy).collect();
    super::normalize::resimplify(program, &copies);
    let mut changed = false;
    for candidate in candidates {
        if useful(
            program,
            candidate.original,
            candidate.copy,
            Budget::Constants,
        ) {
            candidate.redirect(program, &sites[candidate.original.index()]);
            changed = true;
        }
    }
    changed
}

impl Candidate<'_> {
    fn redirect(&self, program: &mut Program, calls: &[Call]) {
        for call in calls {
            if &call.key == self.key {
                let Expr::Call(_, args) = program.expr(call.expr) else {
                    unreachable!("a call site is a call");
                };
                program.write(call.expr, Expr::Call(self.copy, args));
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Budget {
    Constants,
    Constructions(usize),
}

/// Both kinds of copy must decide a match. For a constructor tree, charge
/// the size of the simplified copy for each construction. A large constant
/// copy must shrink by at least a quarter.
pub(super) fn useful(program: &Program, original: FnId, copy: FnId, budget: Budget) -> bool {
    let body = |id| program.function(id).body().expect("copied a body");
    let (original, copy) = (body(original), body(copy));
    if branches(program, copy) >= branches(program, original) {
        return false;
    }
    let cost = super::inline::cost(program, copy);
    match budget {
        Budget::Constants => {
            cost <= SMALL || cost * 4 <= super::inline::cost(program, original) * 3
        }
        Budget::Constructions(nodes) => nodes.max(1).saturating_mul(cost) <= SMALL,
    }
}

/// Binds each parameter for which every outside call passes the same value.
/// Returns the definitions that changed.
fn bind_shared_constants(
    program: &mut Program,
    sites: &[Vec<Call>],
    bound_parameters: &mut HashSet<(FnId, usize)>,
) -> Vec<FnId> {
    let mut bodies = Vec::new();
    for (at, calls) in sites.iter().enumerate() {
        let id = FnId::at(at);
        let Some((first, rest)) = calls.split_first() else {
            continue;
        };
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let shared = Key(first
            .key
            .0
            .iter()
            .enumerate()
            .map(|(param, &value)| {
                value.filter(|&value| {
                    rest.iter().all(|call| call.key.0[param] == Some(value))
                        && bound_parameters.insert((id, param))
                })
            })
            .collect());
        if shared.known() {
            bodies.push(FunctionBody::new(
                id,
                bind_constants(program, body, &shared, None),
            ));
        }
    }
    let changed = bodies.iter().map(|body| body.function).collect();
    program.replace_bodies(bodies);
    changed
}

/// The known values that a call passes for the parameters that a definition
/// passes on unchanged.
#[derive(PartialEq, Eq)]
struct Key(Vec<Option<ConstId>>);

impl Key {
    fn at_call(args: &[Atom], known: &[Argument]) -> Self {
        Self(
            args.iter()
                .map(|atom| match known[atom.0.index()] {
                    Argument::Constant(value) => Some(value),
                    _ => None,
                })
                .collect(),
        )
    }

    fn known(&self) -> bool {
        self.0.iter().any(Option::is_some)
    }
}

struct Call {
    expr: ExprId,
    key: Key,
}

/// Collect outside calls, then discard arguments changed by any self-call.
fn collect_sites(program: &Program) -> Vec<Vec<Call>> {
    let recognised = program.recognised();
    let entry = program.entry();
    let reached = program.graph().reached(entry);
    let mut sites: Vec<Vec<Call>> = program.function_ids().map(|_| Vec::new()).collect();
    let mut passed: Vec<_> = program
        .function_ids()
        .map(|id| vec![true; program.params(id).len()])
        .collect();
    for id in program.function_ids().filter(|id| reached[id.index()]) {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let mut known = vec![Argument::Unknown; program.params(id).len()];
        visit_calls(
            program,
            body,
            Inputs::Constants,
            &mut known,
            &mut |expr, callee, args, known| {
                if callee == id {
                    for (at, atom) in args.iter().enumerate() {
                        passed[id.index()][at] &= atom.0.index() == at;
                    }
                } else if callee != entry && !recognised.is_recognised(callee) {
                    let key = Key::at_call(args, known);
                    sites[callee.index()].push(Call { expr, key });
                }
            },
        );
    }
    for (calls, passed) in sites.iter_mut().zip(passed) {
        for call in calls {
            for (value, &unchanged) in call.key.0.iter_mut().zip(&passed) {
                if !unchanged {
                    *value = None;
                }
            }
        }
    }
    sites
}

#[derive(Clone, Copy)]
pub(super) enum Argument {
    Unknown,
    Constant(ConstId),
    Built(ExprId),
}

#[derive(Clone, Copy)]
pub(super) enum Inputs {
    Constants,
    Constructors,
}

/// Constants can be shared through aliases. A constructor can be taken
/// apart only when the call is its sole live reader.
pub(super) fn visit_calls(
    program: &Program,
    body: Body,
    inputs: Inputs,
    known: &mut Vec<Argument>,
    visit: &mut impl FnMut(ExprId, FnId, &[Atom], &[Argument]),
) {
    let depth = known.len();
    let reads = matches!(inputs, Inputs::Constructors)
        .then(|| super::walk::live_reads(program, body, depth));
    for (at, expr) in program.expressions(body).enumerate() {
        let value = match program.expr(expr) {
            Expr::Static(value) => Argument::Constant(value),
            Expr::Atom(atom) if matches!(inputs, Inputs::Constants) => known[atom.0.index()],
            Expr::Con(..) if reads.as_ref().and_then(|r| r.get(at)) == Some(&1) => {
                Argument::Built(expr)
            }
            Expr::Call(callee, args) => {
                visit(expr, callee, program.atoms(args), known);
                Argument::Unknown
            }
            Expr::Match(_, arms) => {
                let level = known.len();
                for arm in program.arms(arms) {
                    known.resize(level + program.fields(arm.ctor).len(), Argument::Unknown);
                    visit_calls(program, arm.body, inputs, known, visit);
                    known.truncate(level);
                }
                Argument::Unknown
            }
            _ => Argument::Unknown,
        };
        known.push(value);
    }
    known.truncate(depth);
}

/// Declares a copy of `id` that binds the values in `key` and calls itself
/// where `id` called itself.
fn copied(program: &mut Program, id: FnId, body: Body, key: &Key) -> FnId {
    let suffix = program.functions().len().to_string();
    let copy = program.declare_variant(id, &suffix, |_| {});
    let known = key
        .0
        .iter()
        .enumerate()
        .filter_map(|(at, &value)| value.map(|value| (at, value)))
        .collect();
    let variant = program.functions[copy]
        .variant
        .as_mut()
        .expect("a declared variant");
    std::rc::Rc::make_mut(variant).reason = super::model::VariantReason::Constants(known);
    let mut rename = |_: &mut Program, _: &mut Scope, _: ExprId, expr: Expr| match expr {
        Expr::Call(callee, args) if callee == id => Expr::Call(copy, args),
        _ => expr,
    };
    let body = bind_constants(program, body, key, Some(&mut rename));
    program.replace_body(copy, body);
    copy
}

/// Rewrites `body` to bind each value in `key` first and read it instead of the
/// parameter.
fn bind_constants(
    program: &mut Program,
    body: Body,
    key: &Key,
    edit: Option<&mut copy::Edit<'_>>,
) -> Body {
    let mut scope = Scope::at(key.0.len());
    let locals: Vec<_> = key
        .0
        .iter()
        .enumerate()
        .map(|(at, value)| {
            value.map_or_else(
                || Atom::at(at),
                |value| scope.push(program, Expr::Static(value)),
            )
        })
        .collect();
    let result = copy::into(program, body, locals, &mut scope, edit);
    scope.close(program, result)
}

/// Counts the matches in `body` that have two or more arms. If a copy with a
/// known value has fewer than its original, the value decided a match.
fn branches(program: &Program, body: Body) -> usize {
    super::walk::within(program, body)
        .filter(|&expr| matches!(program.expr(expr), Expr::Match(_, arms) if arms.len() > 1))
        .count()
}
