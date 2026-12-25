//! Rewrites what is between a list and its reader, so that fusion finds a
//! producer whose result has one consumer.
//!
//! A walk may return its list with another value that the caller ignores. A
//! copy of the walk then returns only the list:
//!
//! ```text
//! (_, xs) = f(..)      xs = f'(..)
//! ```
//!
//! A fold may read only the first elements of a list. A copy of the fold then
//! counts them down in its state and reads the whole list:
//!
//! ```text
//! fold(take(xs, n), s)  =  (_, s') = fold'(xs, (n, s)); s'
//! ```
//!
//! Once `n` is zero, the state no longer changes. The fold goes on to the end
//! of the list but doesn't use the elements, which are pure.

use super::together::projection;
use super::{
    Arm, Atom, Body, ConsumerStep, Expr, ExprId, FnId, Fusion, HashMap, Local, OriginalCall,
    Program, Scope, SequenceOperation, TypeShape, UNREAD, copy, walk,
};
use crate::{CtorId, TypeId};

/// The calls in one body to rewrite.
#[derive(Default)]
struct Returns {
    /// For each call whose caller reads only one field of the result, the copy
    /// that returns only that field.
    calls: HashMap<ExprId, FnId>,
    /// For each match that read such a field, the index of the field.
    opened: HashMap<ExprId, usize>,
}

/// The copy made for each walk and field, or `None` if there can't be one.
type Fields = HashMap<(FnId, usize), Option<FnId>>;

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

impl Fusion<'_> {
    pub(super) fn expose(&mut self) {
        self.float();
        let ids: Vec<_> = self
            .program
            .function_ids()
            .filter(|&id| !self.recognised.is_recognised(id))
            .collect();
        let mut fields = HashMap::default();
        for id in ids {
            self.single_fields(id, &mut fields);
            self.taken_folds(id);
        }
        // These caches may describe the old bodies.
        self.producers.clear();
        self.consumers.clear();
        self.segments.clear();
    }

    /// Moves the code after a match with one arm into the arm, if the arm ends
    /// with a producer. The reader is then next to the producer.
    ///
    /// For example, `Map.values` builds its list inside a match that opens the
    /// map.
    fn float(&mut self) {
        let mut opened = Vec::new();
        for id in (0..self.program.functions().len()).map(FnId::at) {
            if !self.is_recognised(id)
                && let Some(body) = self.program.function(id).body()
                && self.builds_in_an_arm(body)
            {
                opened.push(id);
            }
        }
        crate::normalize::float(self.program, &opened);
    }

    fn builds_in_an_arm(&mut self, body: Body) -> bool {
        let built: Vec<FnId> = walk::within(self.program, body)
            .flat_map(|id| match self.program.expr(id) {
                Expr::Match(_, arms) => self.program.arms(arms),
                _ => &[],
            })
            .flat_map(|arm| self.program.bindings(arm.body.bindings))
            .chain(self.program.bindings(body.bindings))
            .filter_map(|&id| match self.program.expr(id) {
                Expr::Match(_, arms) => match self.program.arms(arms) {
                    [arm] => match self.program.expr(arm.body.tail) {
                        Expr::Call(callee, _) => Some(callee),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            })
            .collect();
        built
            .into_iter()
            .any(|id| self.producer(id).is_some() || self.segments(id).is_some())
    }

    fn single_fields(&mut self, id: FnId, known: &mut Fields) {
        let Some(body) = self.program.function(id).body() else {
            return;
        };
        let arity = self.program.params(id).len();
        let mut found = Vec::new();
        each_body(self.program, body, arity, &mut |p, body, base| {
            found.extend(single_fields(p, id, body, base));
        });
        let mut returns = Returns::default();
        for Single {
            call,
            callee,
            opened,
            field,
        } in found
        {
            let copy = known
                .entry((callee, field))
                .or_insert_with(|| self.returning(callee, field));
            if let Some(copy) = *copy {
                returns.calls.insert(call, copy);
                returns.opened.insert(opened, field);
            }
        }
        if !returns.calls.is_empty() {
            let mut scope = Scope::at(arity);
            let mut locals = (0..arity).map(local).collect();
            let result = returns.rewrite(self.program, body, &mut locals, &mut scope);
            let body = copy::close(self.program, scope, result);
            self.program.replace_body(id, body);
        }
    }

    /// Returns a copy of `id` that returns only the field at `field` of its
    /// result, if that field is a list and the copy is a producer.
    fn returning(&mut self, id: FnId, field: usize) -> Option<FnId> {
        if !self.takes_part(id) {
            return None;
        }
        let p = &mut *self.program;
        let body = p.function(id).body()?;
        let result = p.function(id).result;
        let [ctor] = p.ctors(result) else {
            return None;
        };
        let ty = *p.types_of(ctor.fields).get(field)?;
        crate::sequence::sequence(p, ty)?;
        let mut again = false;
        let returned = walk::tails(p, body.tail, &mut |e| match p.expr(e) {
            Expr::Con(..) => true,
            Expr::Call(f, _) => {
                again = true;
                f == id
            }
            _ => false,
        });
        if !returned || !again {
            return None;
        }
        let params = p.params(id).to_vec();
        let name = format!("{}.field", p.name(p.function(id).name));
        let copy = p.declare(&name, &params, ty);
        let body = returning(p, body, copy, field);
        p.replace_body(copy, body);
        self.pure.push(true);
        self.producer(copy).is_some().then_some(copy)
    }

    fn taken_folds(&mut self, id: FnId) {
        let Some(body) = self.program.function(id).body() else {
            return;
        };
        let takes = walk::within(self.program, body)
            .any(|e| matches!(self.program.expr(e), Expr::Call(f, _) if self.takes(f)));
        if !takes {
            return;
        }
        let arity = self.program.params(id).len();
        let mut bodies = Vec::new();
        each_body(self.program, body, arity, &mut |_, body, base| {
            bodies.push((body, base));
        });
        let mut folds = HashMap::default();
        for (body, base) in bodies {
            for at in 0..body.bindings.len() {
                if let Some(Taken { take, call, fold }) = self.taken(body, base, at) {
                    folds.insert(take, None);
                    folds.insert(call, Some(fold));
                }
            }
        }
        if !folds.is_empty() {
            let body = count_takes(self.program, body, arity, &folds);
            self.program.replace_body(id, body);
        }
    }

    /// Finds a `take` at binding `at` whose list is built only for it, and
    /// whose result is read only by a fold.
    fn taken(&mut self, body: Body, base: usize, at: usize) -> Option<Taken> {
        let p = &*self.program;
        let bindings = p.bindings(body.bindings);
        let take = bindings[at];
        let Expr::Call(takes, args) = p.expr(take) else {
            return None;
        };
        if !self.takes(takes) {
            return None;
        }
        let list = p.atoms(args)[0].0.index();
        let level = base + at;
        let Expr::Call(source, args) = p.expr(walk::bound(p, body, base, list)?) else {
            return None;
        };
        let args = p.atoms(args).to_vec();
        if self.reads_after(body, base, list) != 1 || self.reads_after(body, base, level) != 1 {
            return None;
        }
        let (call, fold) = bindings[at + 1..]
            .iter()
            .chain([&body.tail])
            .find_map(|&e| match p.expr(e) {
                Expr::Call(f, args) if p.atoms(args).first() == Some(&local(level)) => Some((e, f)),
                _ => None,
            })?;
        let producer = self
            .producer(source)
            .or_else(|| self.segments(source).map(|s| s.outer))?;
        self.empty_seed(source, producer, body, base, args[producer.acc])?;
        let state = self.fold_state(fold)?;
        let count = self.program.params(takes)[1];
        Some(Taken {
            take,
            call,
            fold: self.counting(fold, state, count)?,
        })
    }

    /// Writes a copy of `fold` that stops using elements after the number in
    /// its state.
    fn counting(&mut self, fold: FnId, state: usize, count: TypeId) -> Option<CountingFold> {
        let step = self.fold(fold)?.step;
        let p = &mut *self.program;
        let TypeShape::Natural { empty, push, .. } = crate::type_shape(p, count) else {
            return None;
        };
        let mut params = p.params(fold).to_vec();
        let list = crate::sequence::sequence(p, params[0])?;
        let pair = p.declare_type("Counted");
        p.define_type(
            pair,
            &[crate::constructor("Counted", &[count, params[state]])],
        );
        let ctor = p.ctor_at(pair, 0);
        params[state] = pair;
        let name = format!("{}.taken", p.name(p.function(fold).name));
        let id = p.declare(&name, &params, pair);

        let counting = CountingFold { id, state, ctor };
        let some_left = counting.advance(p, fold, step, params.len());
        let rest = params.len() + step.recursive;
        let again = (0..params.len()).map(|at| local(if at == 0 { rest } else { at }));
        let again = p.terms.store_atoms(again);
        let none_left = Body {
            bindings: crate::Range::EMPTY,
            tail: p.terms.push(Expr::Call(id, again)),
        };
        // The pair's fields come after the two fields of the list.
        let left = local(params.len() + 2);
        let item = matching(p, left, &[(empty, none_left), (push, some_left)]);
        let item = matching(p, local(state), &[(ctor, item)]);
        let ended = Body {
            bindings: crate::Range::EMPTY,
            tail: p.terms.push(Expr::Atom(local(state))),
        };
        let body = matching(p, local(0), &[(list.empty, ended), (list.push, item)]);
        p.replace_body(id, body);
        self.pure.push(true);
        Some(counting)
    }

    fn takes(&self, id: FnId) -> bool {
        self.recognised.sequences.get(id.index()) == Some(&Some(SequenceOperation::Take))
    }
}

/// Rewrites each fold in `folds` to read the list that was given to its `take`,
/// and to count the elements. The calls of `take` are in `folds` too, without a
/// fold.
fn count_takes(
    p: &mut Program,
    body: Body,
    arity: usize,
    folds: &HashMap<ExprId, Option<CountingFold>>,
) -> Body {
    // For the local that each take was bound to, the list and the count.
    let mut sources = HashMap::default();
    let mut edit = |p: &mut Program, scope: &mut Scope, at: ExprId, expr: Expr| {
        let (Some(fold), Expr::Call(callee, args)) = (folds.get(&at), expr) else {
            return expr;
        };
        let args = p.atoms(args).to_vec();
        if let Some(fold) = fold {
            return fold.call(p, scope, &args, sources[&args[0].0.index()]);
        }
        sources.insert(scope.level, [args[0], args[1]]);
        // The fold must become the only reader of the list, so the take can't
        // stay. Nothing reads this empty list.
        let list = crate::sequence::sequence(p, p.params(callee)[0]);
        let none = p.terms.store_atoms(std::iter::empty());
        Expr::Con(list.expect("a list to take from").empty, none)
    };
    let locals = (0..arity).map(local).collect();
    copy::body(p, body, locals, arity, Some(&mut edit))
}

/// A body that is only a match on `on`.
fn matching(p: &mut Program, on: Atom, arms: &[(CtorId, Body)]) -> Body {
    let arms: Vec<_> = arms
        .iter()
        .map(|&(ctor, body)| Arm { ctor, body })
        .collect();
    let arms = p.terms.store_arms(&arms);
    let tail = p.terms.push(Expr::Match(on, arms));
    p.terms.store_body(&[], tail)
}

/// A take, the call of the fold that reads it, and the copy of the fold to call
/// instead.
struct Taken {
    take: ExprId,
    call: ExprId,
    fold: CountingFold,
}

/// A fold whose state is a pair `ctor` of the number of elements left to read
/// and the original state.
struct CountingFold {
    id: FnId,
    state: usize,
    ctor: CtorId,
}

impl CountingFold {
    /// Returns the step of `fold`, with its recursive call passing on a count
    /// that is one lower. `arity` is the number of parameters of `fold`.
    fn advance(&self, p: &mut Program, fold: FnId, step: ConsumerStep, arity: usize) -> Body {
        // The levels after the parameters are the two fields of the list, the
        // two fields of the pair, and the count minus one.
        let [before, fewer] = [3, 4].map(|at| local(arity + at));
        let mut locals: Vec<_> = (0..arity + 2).map(local).collect();
        locals[self.state] = before;
        let mut edit = |p: &mut Program, scope: &mut Scope, _, expr| {
            let Expr::Call(f, args) = expr else {
                return expr;
            };
            let mut args = p.atoms(args).to_vec();
            if f != fold || args[0] != local(arity + step.recursive) {
                return expr;
            }
            let fields = [fewer, args[self.state]].into_iter();
            let fields = p.terms.store_atoms(fields);
            args[self.state] = copy::push(p, scope, Expr::Con(self.ctor, fields));
            Expr::Call(self.id, p.terms.store_atoms(args.into_iter()))
        };
        copy::body(p, step.item, locals, arity + 5, Some(&mut edit))
    }

    /// Writes a call that folds the first `count` elements of `list`. `args`
    /// are the arguments of the original fold.
    fn call(
        &self,
        p: &mut Program,
        scope: &mut Scope,
        args: &[Atom],
        [list, count]: [Atom; 2],
    ) -> Expr {
        let fields = p.terms.store_atoms([count, args[self.state]].into_iter());
        let mut args = args.to_vec();
        args[0] = list;
        args[self.state] = copy::push(p, scope, Expr::Con(self.ctor, fields));
        let callee = self.id;
        let folded = OriginalCall { callee, args }.emit(p, scope);
        projection(p, scope.level, folded, self.ctor, 1)
    }
}

/// Calls `visit` on `body` and on the body of each arm inside it, with the
/// level of its first binding. `base` is that level for `body`.
fn each_body(p: &Program, body: Body, base: usize, visit: &mut impl FnMut(&Program, Body, usize)) {
    visit(p, body, base);
    let exprs = p.bindings(body.bindings).iter().chain([&body.tail]);
    for (at, &e) in exprs.enumerate() {
        if let Expr::Match(_, arms) = p.expr(e) {
            for arm in p.arms(arms) {
                each_body(p, arm.body, base + at + p.fields(arm.ctor).len(), visit);
            }
        }
    }
}

/// A call whose result is only read by one match, which uses one field.
struct Single {
    call: ExprId,
    callee: FnId,
    opened: ExprId,
    field: usize,
}

fn single_fields(p: &Program, within: FnId, body: Body, base: usize) -> Vec<Single> {
    let exprs = p.bindings(body.bindings).iter().chain([&body.tail]);
    let found = exprs.enumerate().filter_map(|(at, &opened)| {
        let Expr::Match(on, arms) = p.expr(opened) else {
            return None;
        };
        let &[arm] = p.arms(arms) else {
            return None;
        };
        let call = walk::bound(p, body, base, on.0.index())?;
        let Expr::Call(callee, _) = p.expr(call) else {
            return None;
        };
        let reads = |level| walk::reads(p, walk::within(p, body), level);
        if callee == within || reads(on.0.index()) != 1 {
            return None;
        }
        let first = base + at;
        let mut read = (0..p.fields(arm.ctor).len())
            .filter(|&i| walk::reads(p, walk::within(p, arm.body), first + i) != 0);
        let field = read.next()?;
        read.next().is_none().then_some(Single {
            call,
            callee,
            opened,
            field,
        })
    });
    found.collect()
}

/// Rewrites a body that ends in a recursive call or a construction on every
/// path. The call becomes a call of `copy`, and the construction becomes its
/// field at `field`.
fn returning(p: &mut Program, body: Body, copy: FnId, field: usize) -> Body {
    let tail = match p.expr(body.tail) {
        Expr::Call(_, args) => Expr::Call(copy, args),
        Expr::Con(_, fields) => Expr::Atom(p.atoms(fields)[field]),
        Expr::Match(on, arms) => {
            let mut arms = p.arms(arms).to_vec();
            for arm in &mut arms {
                arm.body = returning(p, arm.body, copy, field);
            }
            Expr::Match(on, p.terms.store_arms(&arms))
        }
        Expr::Atom(_) | Expr::Static(_) => unreachable!("checked by the caller"),
    };
    Body {
        bindings: body.bindings,
        tail: p.terms.push(tail),
    }
}

impl Returns {
    fn rewrite(
        &self,
        p: &mut Program,
        body: Body,
        locals: &mut Vec<Atom>,
        scope: &mut Scope,
    ) -> Atom {
        let outer = locals.len();
        for binding in p.bindings(body.bindings).to_vec() {
            let value = self.expr(p, binding, locals, scope);
            locals.push(value);
        }
        let result = self.expr(p, body.tail, locals, scope);
        locals.truncate(outer);
        result
    }

    fn expr(&self, p: &mut Program, id: ExprId, locals: &mut Vec<Atom>, scope: &mut Scope) -> Atom {
        if let Some(&callee) = self.calls.get(&id) {
            let mut edit = |_: &mut Program, _: &mut Scope, _, expr| match expr {
                Expr::Call(_, args) => Expr::Call(callee, args),
                _ => expr,
            };
            return copy::expr(p, id, locals, scope, Some(&mut edit));
        }
        let Expr::Match(on, arms) = p.expr(id) else {
            return copy::expr(p, id, locals, scope, None);
        };
        let arms = p.arms(arms).to_vec();
        if let Some(&field) = self.opened.get(&id) {
            let outer = locals.len();
            let value = locals[on.0.index()];
            locals.resize(outer + p.fields(arms[0].ctor).len(), UNREAD);
            locals[outer + field] = value;
            let result = self.rewrite(p, arms[0].body, locals, scope);
            locals.truncate(outer);
            return result;
        }
        let place = p.terms.write_at(p.terms.place(id));
        let mut rebuilt = Vec::new();
        for arm in arms {
            let fields = p.fields(arm.ctor).len();
            let mut inner = Scope::at(scope.level + fields);
            let result = copy::within_arm(locals, scope.level, fields, |locals| {
                self.rewrite(p, arm.body, locals, &mut inner)
            });
            rebuilt.push(Arm {
                ctor: arm.ctor,
                body: copy::close(p, inner, result),
            });
        }
        let arms = p.terms.store_arms(&rebuilt);
        let result = copy::push(p, scope, Expr::Match(locals[on.0.index()], arms));
        p.terms.resume(place);
        result
    }
}
