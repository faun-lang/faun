//! Known values a definition's callers hand it, held by the definition.
//!
//! A definition calling itself goes round with some of its parameters
//! changing and others passed on as they came. Where one of those passed
//! on is a value known before the program runs, the definition may as well
//! hold it itself, so that everything reading it inside reads something
//! known: its length folds, and a tier below can hand out known bytes where
//! they lie rather than build them.
//!
//! Where every call from outside hands the same value, the definition
//! binds it first and reads it there:
//!
//! ```text
//! f(k, n) = ... f(k, n') ...        called as f(K, a), f(K, b)
//! f(k, n) = k' = K; ... f(k', n') ...
//! ```
//!
//! The parameter stays, read by nothing, so no caller or signature changes;
//! a tier holding only what is read holds none of it.
//!
//! Where callers hand different ones, no single definition can hold it, so
//! each value gets a copy of its own, which holds it and goes round with
//! itself:
//!
//! ```text
//! f(k, n) = ... f(k, n') ...        called as f(K, a), f(L, b)
//! f.1(k, n) = k' = K; ... f.1(k', n') ...     called as f.1(K, a)
//! f.2(k, n) = k' = L; ... f.2(k', n') ...     called as f.2(L, b)
//! ```
//!
//! A copy is kept only where simplifying it decides a match between two or
//! more arms -- leaves fewer of them than its original -- a way the loop
//! could go that, for that value, it never does. A
//! copy that decides nothing is the same loop twice, which is what a
//! program writing many known strings through one loop must not become.
//! One kept takes over the calls handing its values; one refused is called
//! by nothing, and the sweep takes it away.
//!
//! Copies come first, and the calls are read again after: a copy holding a
//! value hands it on, so what it calls may now be handed one value
//! everywhere, and a definition holding one hands it on in turn, so the
//! calls are read again until nothing more is held: a value handed down a
//! chain of definitions is held by each of them. The candidates share one
//! folding budget, with the usual limit per definition.
//!
//! Only known values are followed, only parameters every call of the
//! definition by itself passes on as they came, and only calls from
//! definitions the entry reaches: one it does not is swept away, whatever
//! it hands. Constants are compared by identity, so two interned apart
//! count as two.

use super::program::FunctionBody;
use rustc_hash::FxHashSet as HashSet;

use super::copy::{self, Scope};
use super::{Atom, Body, ConstId, Expr, ExprId, FnId, Local, Program};

/// The most copies made of one definition.
const COPIES: usize = 4;
/// The largest definition copied, in what copying it allocates.
const LARGEST: usize = 4096;
/// A copy small enough to keep whatever it decided, in what copying it
/// allocates.
const SMALL: usize = 256;

/// Copy each such definition for the values its callers hand it, then bind
/// the values every caller hands alike, and simplify again what was given one.
pub(crate) fn specialize(program: &mut Program) {
    copy_for_values(program);
    // A definition holding a value hands it on, so what it calls may be
    // passed one value everywhere in turn: hold until nothing more is.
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
        // Every call hands the same key where none hands a known value.
        if calls.iter().all(|call| call.constants.is_empty()) {
            continue;
        }
        let passed = &sites.passed[at];
        // Each distinct key, in the order its first call hands it.
        let mut keys: Vec<Key> = Vec::new();
        let mut seen: HashSet<Key> = HashSet::default();
        for call in calls {
            let key = call.key(passed);
            if seen.insert(key.clone()) {
                keys.push(key);
            }
        }
        // One value everywhere is bound where it is, by `bind_shared_constants`.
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
    // All candidates see the same callers. Compute purity and recognition once.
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

/// Whether a copy costing `copy`, of a definition costing `original`, earns
/// the room it takes: a small one always does, and a larger one only where
/// what its value decided took away a good part of the work, at least a
/// quarter of it. A copy deciding one match deep in a large loop saves a
/// branch a round and holds the whole loop again.
const fn worth_copying(original: usize, copy: usize) -> bool {
    copy <= SMALL || copy * 4 <= original * 3
}

/// Bind in each definition the values every call of it from outside hands
/// alike: which definitions those are.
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
                let value = first
                    .constant(param)
                    .filter(|_| passed && !bound_parameters.contains(&(id, param)))?;
                rest.iter()
                    .all(|call| call.constant(param) == Some(value))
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

/// The known values a call hands the parameters a definition passes on.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Key(Vec<Option<ConstId>>);

impl Key {
    fn known(&self) -> bool {
        self.0.iter().any(Option::is_some)
    }
}

/// One call of a definition from outside it.
struct Call {
    expr: ExprId,
    /// What each argument is, where it is known, or nothing where none is.
    constants: Vec<Option<ConstId>>,
}

impl Call {
    fn constant(&self, param: usize) -> Option<ConstId> {
        self.constants.get(param).copied().flatten()
    }

    fn key(&self, passed: &[bool]) -> Key {
        Key(passed
            .iter()
            .enumerate()
            .map(|(param, &passed)| self.constant(param).filter(|_| passed))
            .collect())
    }
}

/// Every definition's calls from outside it, and which of its parameters it
/// passes on to itself as they came.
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
        // A recognised definition is answered rather than walked, and the
        // entry is called by nothing here.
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
                        let constants = atoms.iter().map(|atom| known[atom.0.index()]);
                        let constants = if constants.clone().any(|value| value.is_some()) {
                            constants.collect()
                        } else {
                            Vec::new()
                        };
                        self.calls[callee.index()].push(Call { expr, constants });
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

/// A copy of `id`, whose body is `body`, holding the values `key` knows and
/// calling itself where `id` called itself.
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

/// `body` with each parameter `key` knows read as that value, bound first.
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

/// Send the calls of `from` in `body`, which nothing else shares, to `to`.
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

/// How many matches between two or more arms `body` holds. Simplifying a
/// copy holding a value takes the arm a match on it selects, so a copy with
/// fewer than its original decided something.
pub(super) fn branches(program: &Program, body: Body) -> usize {
    super::walk::within(program, body)
        .filter(|&expr| matches!(program.expr(expr), Expr::Match(_, arms) if arms.len() > 1))
        .count()
}
