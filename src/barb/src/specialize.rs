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

use super::copy::{self, Scope};
use super::{Atom, Body, ConstId, Expr, ExprId, FnId, Local, Program};

const COPIES: usize = 4;
/// The size of the largest definition that is copied, as `inline::cost`
/// measures.
const LARGEST: usize = 4096;
/// A copy up to this size is kept if it decides any match.
const SMALL: usize = 256;

/// Copies definitions for the different values that callers pass, then binds
/// the values that all callers share. Simplifies every definition that got a
/// value.
pub(crate) fn specialize(program: &mut Program) {
    copy_for_values(program);
    // A definition that binds a value passes it on, so its callees may then get
    // one value from every caller. Repeat until nothing changes.
    let mut bound_parameters: HashSet<(FnId, usize)> = HashSet::default();
    let mut changed = Vec::new();
    loop {
        let more = bind_shared_constants(program, &mut bound_parameters);
        if more.is_empty() {
            break;
        }
        changed.extend(more);
    }
    changed.sort_unstable();
    changed.dedup();
    super::normalize::resimplify(program, &changed);
}

struct Candidate {
    original: FnId,
    copy: FnId,
    key: Key,
}

fn copy_for_values(program: &mut Program) {
    let mut candidates = Vec::new();
    let sites = Sites::of(program);
    for (at, calls) in sites.calls.iter().enumerate() {
        let id = FnId::at(at);
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let passed = &sites.passed[at];
        let mut keys: Vec<Key> = Vec::new();
        let mut seen: HashSet<Key> = HashSet::default();
        for call in calls {
            let key = call.key(passed);
            if seen.insert(key.clone()) {
                keys.push(key);
            }
        }
        // If there is only one key, `bind_shared_constants` handles it.
        if keys.len() < 2 || super::inline::cost(program, body) > LARGEST {
            continue;
        }
        if branches(program, body) == 0 {
            continue;
        }
        for key in keys.into_iter().filter(Key::known).take(COPIES) {
            let copy = copied(program, id, body, &key);
            candidates.push(Candidate {
                original: id,
                copy,
                key,
            });
        }
    }
    // Simplify all the copies in one call, so that purity and recognition are
    // computed only once.
    let copies: Vec<_> = candidates.iter().map(|candidate| candidate.copy).collect();
    super::normalize::resimplify(program, &copies);
    for candidate in candidates {
        candidate.redirect(program, &sites);
    }
}

impl Candidate {
    fn redirect(self, program: &mut Program, sites: &Sites) {
        let original = program
            .function(self.original)
            .body()
            .expect("copied a body");
        let body = program
            .function(self.copy)
            .body()
            .expect("a copy has a body");
        if branches(program, body) >= branches(program, original)
            || !worth_copying(
                super::inline::cost(program, original),
                super::inline::cost(program, body),
            )
        {
            return;
        }
        let at = self.original.index();
        for call in &sites.calls[at] {
            if call.key(&sites.passed[at]) == self.key {
                let Expr::Call(_, args) = program.expr(call.expr) else {
                    unreachable!("a call site is a call");
                };
                program.write(call.expr, Expr::Call(self.copy, args));
            }
        }
    }
}

/// Returns whether a copy that decided a match is worth its size. A small copy
/// always is. A larger one must be at least a quarter smaller than the
/// original.
///
/// A copy that decides one match deep in a large loop saves a branch per round,
/// but repeats the whole loop.
const fn worth_copying(original: usize, copy: usize) -> bool {
    copy <= SMALL || copy * 4 <= original * 3
}

/// Binds each parameter for which every outside call passes the same value.
/// Returns the definitions that changed.
fn bind_shared_constants(
    program: &mut Program,
    bound_parameters: &mut HashSet<(FnId, usize)>,
) -> Vec<FnId> {
    let sites = Sites::of(program);
    let mut bodies = Vec::new();
    for (at, calls) in sites.calls.iter().enumerate() {
        let id = FnId::at(at);
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let shared = Key(sites.passed[at]
            .iter()
            .enumerate()
            .map(|(param, &passed)| {
                let (first, rest) = calls.split_first()?;
                let value = first.constants[param]
                    .filter(|_| passed && !bound_parameters.contains(&(id, param)))?;
                rest.iter()
                    .all(|call| call.constants[param] == Some(value))
                    .then_some(value)
            })
            .collect());
        if shared.known() {
            bound_parameters.extend(
                shared
                    .0
                    .iter()
                    .enumerate()
                    .filter(|(_, value)| value.is_some())
                    .map(|(param, _)| (id, param)),
            );
            bodies.push(FunctionBody::new(
                id,
                bind_constants(program, body, &shared),
            ));
        }
    }
    let changed = bodies.iter().map(|body| body.function).collect();
    program.replace_bodies(bodies);
    changed
}

/// The known values that a call passes for the parameters that a definition
/// passes on unchanged.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Key(Vec<Option<ConstId>>);

impl Key {
    fn known(&self) -> bool {
        self.0.iter().any(Option::is_some)
    }
}

struct Call {
    expr: ExprId,
    /// The value of each argument, if it is known.
    constants: Vec<Option<ConstId>>,
}

impl Call {
    fn key(&self, passed: &[bool]) -> Key {
        Key(self
            .constants
            .iter()
            .zip(passed)
            .map(|(&value, &passed)| value.filter(|_| passed))
            .collect())
    }
}

/// The calls of each definition from outside it, and the parameters that it
/// passes on to itself unchanged.
struct Sites {
    calls: Vec<Vec<Call>>,
    passed: Vec<Vec<bool>>,
}

impl Sites {
    fn of(program: &mut Program) -> Self {
        let recognised = program.recognised().clone();
        let entry = program.entry();
        let count = program.functions().len();
        let mut sites = Self {
            calls: (0..count).map(|_| Vec::new()).collect(),
            passed: (0..count)
                .map(|at| vec![true; program.params(FnId::at(at)).len()])
                .collect(),
        };
        let reached = super::sweep::reached(program, entry).functions;
        for (at, &reached) in reached.iter().enumerate() {
            let id = FnId::at(at);
            if let Some(body) = program.function(id).body()
                && reached
            {
                let mut known = vec![None; program.params(id).len()];
                sites.body(program, id, body, &mut known);
            }
        }
        // A recognized definition isn't specialized. The entry can also be
        // called from outside the program.
        for (at, calls) in sites.calls.iter_mut().enumerate() {
            let id = FnId::at(at);
            if recognised.is_recognised(id) || entry == id {
                calls.clear();
            }
        }
        sites
    }

    fn body(
        &mut self,
        program: &Program,
        within: FnId,
        body: Body,
        known: &mut Vec<Option<ConstId>>,
    ) {
        let depth = known.len();
        for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
            let value = match program.expr(expr) {
                Expr::Static(value) => Some(value),
                Expr::Atom(atom) => known[atom.0.index()],
                Expr::Con(..) => None,
                Expr::Call(callee, args) => {
                    let atoms = program.atoms(args);
                    if callee == within {
                        for (at, atom) in atoms.iter().enumerate() {
                            if atom.0.index() != at {
                                self.passed[callee.index()][at] = false;
                            }
                        }
                    } else {
                        self.calls[callee.index()].push(Call {
                            expr,
                            constants: atoms.iter().map(|atom| known[atom.0.index()]).collect(),
                        });
                    }
                    None
                }
                Expr::Match(_, arms) => {
                    for arm in program.arms(arms) {
                        let fields = program.fields(arm.ctor).len();
                        known.extend(std::iter::repeat_n(None, fields));
                        self.body(program, within, arm.body, known);
                        known.truncate(known.len() - fields);
                    }
                    None
                }
            };
            known.push(value);
        }
        known.truncate(depth);
    }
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
    let body = bind_constants(program, body, key);
    renamed(program, body, id, copy);
    program.replace_body(copy, body);
    copy
}

/// Rewrites `body` to bind each value in `key` first and read it instead of the
/// parameter.
fn bind_constants(program: &mut Program, body: Body, key: &Key) -> Body {
    let mut scope = Scope::at(key.0.len());
    let locals: Vec<_> = key
        .0
        .iter()
        .enumerate()
        .map(|(at, value)| {
            value.map_or_else(
                || Atom(Local::at(at)),
                |value| copy::push(program, &mut scope, Expr::Static(value)),
            )
        })
        .collect();
    let result = copy::into(program, body, locals, &mut scope, None);
    copy::close(program, scope, result)
}

/// Redirects the calls of `from` in `body` to `to`. No other definition may
/// share `body`, because its expressions are overwritten.
fn renamed(program: &mut Program, body: Body, from: FnId, to: FnId) {
    let calls: Vec<_> = super::walk::within(program, body)
        .filter_map(|expr| match program.expr(expr) {
            Expr::Call(callee, args) if callee == from => Some((expr, args)),
            _ => None,
        })
        .collect();
    for (expr, args) in calls {
        program.write(expr, Expr::Call(to, args));
    }
}

/// Counts the matches in `body` that have two or more arms. If a copy with a
/// known value has fewer than its original, the value decided a match.
pub(super) fn branches(program: &Program, body: Body) -> usize {
    super::walk::within(program, body)
        .filter(|&expr| matches!(program.expr(expr), Expr::Match(_, arms) if arms.len() > 1))
        .count()
}
