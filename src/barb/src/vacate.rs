//! An element read from a list whose only use after that is having the
//! element written over: the read takes it out.
//!
//! ```text
//! match drop(list, index)               match drop(list, index)
//!   cons(found, _) =>                     cons(found, _) =>
//!     changed = f(found)            =>      kept = replace(list, index, other)
//!     replace(list, index, changed)         changed = f(found)
//!                                           replace(kept, index, changed)
//! ```
//!
//! While the list holds the element, `f` is given a second reference to it
//! and has to copy what it changes, and a walk down a tree of lists copies
//! one at every level. Whatever the list holds at `index` is written over
//! before anything reads it, so it may hold a small constant until then.
//!
//! Where only a part of the element is changed, only that part is taken
//! out: `other` is the element built again without it, so writing the
//! element over writes what changed and no more.
//!
//! It goes just before whatever is first given the element, or a part of it,
//! that may hand it back changed: taking out what is only looked at writes
//! the list twice and saves nothing. Every path from there has to write the
//! element over, or a shared list would be copied for nothing, and nothing
//! else may read the list, or what follows the element in it.

use rustc_hash::FxHashMap as HashMap;

use super::constant::Value;
use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::scoped::{self, Origin};
use super::sequence::sequence;
use super::walk::{nested, operands, reads};
use super::{
    Arm, Atom, Body, ConstId, CtorId, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation,
    TypeId, TypeShape, type_shape,
};

/// Take each element out of the list it is read from, where it is written
/// back changed.
pub(crate) fn vacate(program: &mut Program) {
    let recognised = program.recognised().clone();
    let mut bodies = Vec::new();
    let mut fillers = Fillers::default();
    for id in (0..program.functions().len()).map(FnId::at) {
        if recognised.is_recognised(id) {
            continue;
        }
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let arity = program.params(id).len();
        let mut takes: HashMap<ExprId, Vec<_>> = HashMap::default();
        for (before, take) in Finder::found(program, &recognised, arity, body) {
            let part = take.opened.last().map_or_else(
                || program.params(take.replace)[2],
                |opened| program.fields(opened.ctor)[opened.at],
            );
            if fillers.of(program, part).is_some() {
                takes.entry(before).or_default().push(take);
            }
        }
        if !takes.is_empty() {
            let mut taking = Taking {
                program,
                fillers: &mut fillers,
                takes,
                kept: HashMap::default(),
            };
            let mut locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
            bodies.push(FunctionBody::new(id, taking.body(body, &mut locals, arity)));
        }
    }
    program.replace_bodies(bodies);
}

/// An element to take out, before the expression it is kept by.
#[derive(Clone)]
struct Take {
    list: Atom,
    index: Option<Atom>,
    replace: FnId,
    /// The matches before this that took the element apart, outermost first,
    /// towards the part that is changed.
    opened: Vec<Opened>,
    /// The fields of those matches that something else may change later.
    given: Vec<Atom>,
    /// The calls writing the element over.
    writes: Vec<ExprId>,
}

/// One match on the way to a part of an element.
#[derive(Clone, Copy)]
struct Opened {
    ctor: CtorId,
    /// The level of its first field.
    level: usize,
    /// Which field holds the part.
    at: usize,
}

/// An element read from a list.
#[derive(Clone)]
struct Reading {
    /// The match that read it.
    matched: ExprId,
    list: Atom,
    /// None for the first element, read without dropping any.
    index: Option<Atom>,
    /// The local that holds the element.
    element: Atom,
    /// The list from the element on, which was matched.
    from: Atom,
    /// The list past the element, where the element is in its scope.
    after: Option<Atom>,
    opened: Vec<Opened>,
}

/// A body being read, and the expression reached in it.
struct Reached {
    exprs: Vec<ExprId>,
    at: usize,
    /// The level it had come to there: locals from there on are others.
    level: usize,
}

struct Finder<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    origins: Vec<Origin>,
    /// The bodies around the expression being read, outermost first.
    around: Vec<Reached>,
    /// The reads whose elements are out where the expression being read is.
    taken: Vec<ExprId>,
    found: Vec<(ExprId, Take)>,
}

impl<'a> Finder<'a> {
    /// What to take out in `body`, whose locals start at level `arity`, and
    /// the expression each goes just before.
    fn found(
        program: &'a Program,
        recognised: &'a Recognised,
        arity: usize,
        body: Body,
    ) -> Vec<(ExprId, Take)> {
        let mut finder = Self {
            program,
            recognised,
            origins: vec![Origin::Parameter; arity],
            around: Vec::new(),
            taken: Vec::new(),
            found: Vec::new(),
        };
        finder.body(body);
        finder.found
    }

    /// Finds what to take out in `body`, answering the elements it may
    /// change and leaves for a body around it to write over.
    fn body(&mut self, body: Body) -> Vec<Reading> {
        let program = self.program;
        let (outer, taken) = (self.origins.len(), self.taken.len());
        let mut exprs = exprs(program, body);
        let mut left = Vec::new();
        for at in 0..exprs.len() {
            let expr = exprs[at];
            self.around.push(Reached {
                exprs,
                at,
                level: self.origins.len(),
            });
            let changed = match program.expr(expr) {
                Expr::Call(callee, args) => self.given(callee, program.atoms(args)),
                Expr::Con(ctor, args) => self.pushed_onto(ctor, program.atoms(args)),
                Expr::Match(_, arms) => self.arms(expr, arms),
                Expr::Atom(_) | Expr::Static(_) => Vec::new(),
            };
            let reached = self.around.pop();
            exprs = reached.expect("the body being read").exprs;
            for reading in changed {
                // An arm may leave an element that only it had in scope.
                if reading.element.0.index() >= self.origins.len()
                    || self.taken.contains(&reading.matched)
                {
                    continue;
                }
                if let Some(take) = self.take(&reading, &exprs[at..]) {
                    self.taken.push(reading.matched);
                    self.found.push((expr, take));
                } else {
                    left.push(reading);
                }
            }
            self.origins.push(Origin::Binding(expr));
        }
        self.origins.truncate(outer);
        self.taken.truncate(taken);
        left
    }

    fn arms(&mut self, matched: ExprId, arms: Range) -> Vec<Reading> {
        let level = self.origins.len();
        let mut left = Vec::new();
        for &arm in self.program.arms(arms) {
            scoped::enter(self.program, &mut self.origins, matched, arm);
            left.extend(self.body(arm.body));
            self.origins.truncate(level);
        }
        left
    }

    /// The elements `callee` is given a part of in `args` and may hand back
    /// changed.
    fn given(&self, callee: FnId, args: &[Atom]) -> Vec<Reading> {
        use SequenceOperation::{Drop, Length, Take};
        // A run of a list's elements is that list unchanged.
        if matches!(
            self.recognised.sequences[callee.index()],
            Some(Drop | Length | Take)
        ) {
            return Vec::new();
        }
        let result = self.program.function(callee).result;
        let params = self.program.params(callee).iter();
        args.iter()
            .zip(params)
            .filter(|&(_, &ty)| {
                holds_storage(self.program, ty, &mut Vec::new())
                    && holds(self.program, result, ty, &mut Vec::new())
            })
            .filter_map(|(&arg, _)| self.reading(arg))
            .collect()
    }

    /// The element whose list `ctor` puts one more in front of.
    fn pushed_onto(&self, ctor: CtorId, args: &[Atom]) -> Vec<Reading> {
        sequence(self.program, self.program.ctor(ctor).owner)
            .filter(|list| list.push == ctor)
            .and_then(|list| self.reading(args[list.recursive]))
            .into_iter()
            .collect()
    }

    /// The element `part` is, or was matched out of.
    fn reading(&self, part: Atom) -> Option<Reading> {
        let program = self.program;
        let (matched, ctor, at) = match self.origins[part.0.index()] {
            Origin::Parameter => return None,
            Origin::Binding(matched) => return self.returned(matched, part),
            Origin::Field { matched, ctor, at } => (matched, ctor, at),
        };
        let Expr::Match(on, _) = program.expr(matched) else {
            return None;
        };
        let Some(list) =
            sequence(program, program.ctor(ctor).owner).filter(|list| at != list.recursive)
        else {
            let mut reading = self.reading(on)?;
            reading.opened.push(Opened {
                ctor,
                level: part.0.index() - at,
                at,
            });
            return Some(reading);
        };
        let after = Atom(Local::at(part.0.index() - at + list.recursive));
        Some(self.read(matched, on, part, Some(after)))
    }

    /// The element that the match `matched`, bound as `element`, returns
    /// where the list has one, and otherwise something in its place.
    fn returned(&self, matched: ExprId, element: Atom) -> Option<Reading> {
        let program = self.program;
        let Expr::Match(from, arms) = program.expr(matched) else {
            return None;
        };
        let arm = program.arms(arms).iter().find(|arm| {
            sequence(program, program.ctor(arm.ctor).owner)
                .is_some_and(|list| list.push == arm.ctor)
        })?;
        let list = sequence(program, program.ctor(arm.ctor).owner)?;
        // The fields of the arm take the levels from the match's own on.
        let fields = element.0.index()..element.0.index() + program.fields(arm.ctor).len();
        let Expr::Atom(Atom(result)) = program.expr(arm.body.tail) else {
            return None;
        };
        (arm.body.bindings.is_empty()
            && fields.contains(&result.index())
            && result.index() != fields.start + list.recursive)
            .then(|| self.read(matched, from, element, None))
    }

    /// The element `element`, read by the match `matched` on `from`.
    fn read(&self, matched: ExprId, from: Atom, element: Atom, after: Option<Atom>) -> Reading {
        let (list, index) = self
            .dropped(from)
            .map_or((from, None), |[list, index]| (list, Some(index)));
        Reading {
            matched,
            list,
            index,
            element,
            from,
            after,
            opened: Vec::new(),
        }
    }

    /// The list and count `rest` is what dropping leaves of.
    fn dropped(&self, rest: Atom) -> Option<[Atom; 2]> {
        let Origin::Binding(drop) = self.origins[rest.0.index()] else {
            return None;
        };
        let Expr::Call(callee, args) = self.program.expr(drop) else {
            return None;
        };
        (self.recognised.sequences[callee.index()] == Some(SequenceOperation::Drop))
            .then(|| self.program.atoms(args).try_into().ok())?
    }

    /// `reading`'s element taken out before the first of `exprs`, which may
    /// change it, if every path past that writes it over and none reads its
    /// list otherwise.
    fn take(&mut self, reading: &Reading, exprs: &[ExprId]) -> Option<Take> {
        let writes = self.writes(reading, exprs)?;
        let Expr::Call(replace, _) = self.program.expr(*writes.first()?) else {
            return None;
        };
        // A match within the first of `exprs` has yet to open its part.
        let in_scope = |opened: &&Opened| opened.level < self.origins.len();
        let opened: Vec<_> = reading
            .opened
            .iter()
            .take_while(in_scope)
            .copied()
            .collect();
        Some(Take {
            list: reading.list,
            index: reading.index,
            replace,
            given: self.given_later(&opened, exprs),
            opened,
            writes,
        })
    }

    /// The calls past the first of `exprs` that write `reading`'s element
    /// over, if every path makes one and none reads its list otherwise.
    fn writes(&mut self, reading: &Reading, exprs: &[ExprId]) -> Option<Vec<ExprId>> {
        let program = self.program;
        let mut writes = Vec::new();
        let level = self.origins.len();
        self.origins.push(Origin::Binding(exprs[0]));
        let written = self.written(reading, &exprs[1..], &mut writes);
        self.origins.truncate(level);
        if !written {
            return None;
        }
        let read = |atom: Atom| {
            let around = self.around.iter();
            let around = around.filter(|body| atom.0.index() < body.level);
            let later = around.flat_map(|body| body.exprs[body.at + 1..].iter().copied());
            let from = nested(program, exprs.iter().copied().chain(later));
            reads(program, from, atom.0.index())
        };
        let mut rest = [Some(reading.from), reading.after]
            .into_iter()
            .flatten()
            .filter(|&rest| rest != reading.list);
        let claimed = |write| {
            self.found
                .iter()
                .any(|(_, take)| take.writes.contains(write))
        };
        let only_written = !rest.any(|rest| read(rest) > 0)
            && read(reading.list) == writes.len()
            && !writes.iter().any(claimed);
        only_written.then_some(writes)
    }

    /// The fields that matches `opened` and `exprs` do more with than build
    /// the element again.
    fn given_later(&self, opened: &[Opened], exprs: &[ExprId]) -> Vec<Atom> {
        let program = self.program;
        let used: Vec<_> = nested(program, exprs.iter().copied())
            .filter(|&expr| !matches!(program.expr(expr), Expr::Con(..)))
            .flat_map(|expr| operands(program, expr))
            .collect();
        let fields = opened.iter().flat_map(|opened| {
            let fields = program.fields(opened.ctor).len();
            (0..fields).map(|at| Atom(Local::at(opened.level + at)))
        });
        fields.filter(|field| used.contains(field)).collect()
    }

    /// Whether every path through `exprs`, which stand at this level, writes
    /// `reading`'s element over, adding the calls that do to `writes`.
    fn written(&mut self, reading: &Reading, exprs: &[ExprId], writes: &mut Vec<ExprId>) -> bool {
        let program = self.program;
        let level = self.origins.len();
        let found = exprs.iter().any(|&expr| {
            let written = match program.expr(expr) {
                Expr::Call(callee, args) => {
                    let writes_over = self.recognised.sequences[callee.index()]
                        == Some(SequenceOperation::Replace)
                        && matches!(*program.atoms(args), [list, index, value]
                            if list == reading.list && value != list && self.is_at(reading, index));
                    if writes_over {
                        writes.push(expr);
                    }
                    writes_over
                }
                Expr::Match(_, arms) => {
                    let known = writes.len();
                    let level = self.origins.len();
                    let every = program.arms(arms).iter().all(|&arm| {
                        scoped::enter(program, &mut self.origins, expr, arm);
                        let written =
                            self.written(reading, &self::exprs(program, arm.body), writes);
                        self.origins.truncate(level);
                        written
                    });
                    if !every {
                        writes.truncate(known);
                    }
                    every
                }
                _ => false,
            };
            self.origins.push(Origin::Binding(expr));
            written
        });
        self.origins.truncate(level);
        found
    }

    /// Whether `index` counts to the element of `reading`.
    fn is_at(&self, reading: &Reading, index: Atom) -> bool {
        let Some(at) = reading.index else {
            return scoped::is_empty(self.program, &self.origins, index);
        };
        scoped::same(self.program, &self.origins, at, index)
    }
}

/// The expressions of `body`, in the order they run.
pub(super) fn exprs(program: &Program, body: Body) -> Vec<ExprId> {
    let bindings = program.bindings(body.bindings).iter().copied();
    bindings.chain([body.tail]).collect()
}

/// Whether a value of `ty` can hold a `wanted`.
pub(super) fn holds(program: &Program, ty: TypeId, wanted: TypeId, seen: &mut Vec<TypeId>) -> bool {
    if ty == wanted {
        return true;
    }
    if seen.contains(&ty) {
        return false;
    }
    seen.push(ty);
    program.ctors(ty).iter().any(|ctor| {
        let fields = program.types_of(ctor.fields);
        fields
            .iter()
            .any(|&field| holds(program, field, wanted, seen))
    })
}

/// Copies a body, taking elements out.
struct Taking<'a> {
    program: &'a mut Program,
    fillers: &'a mut Fillers,
    takes: HashMap<ExprId, Vec<Take>>,
    /// The list without its element, for each call to write it over.
    kept: HashMap<ExprId, Atom>,
}

impl Taking<'_> {
    fn body(&mut self, body: Body, locals: &mut Vec<Atom>, level: usize) -> Body {
        let mut scope = Scope::at(level);
        for binding in self.program.bindings(body.bindings).to_vec() {
            let value = self.expr(binding, locals, &mut scope);
            locals.push(value);
        }
        let result = self.expr(body.tail, locals, &mut scope);
        copy::close(self.program, scope, result)
    }

    fn expr(&mut self, id: ExprId, locals: &mut Vec<Atom>, scope: &mut Scope) -> Atom {
        // Two arms may share an expression, so what goes before it stays.
        for take in self.takes.get(&id).cloned().into_iter().flatten() {
            let kept = self.take_out(&take, locals, scope);
            self.kept
                .extend(take.writes.iter().map(|&write| (write, kept)));
        }
        let outer = self.program.terms.write_at(self.program.terms.place(id));
        let local = match self.program.expr(id) {
            Expr::Match(on, arms) => {
                let arms = self.arms(arms, locals, scope.level);
                copy::push(self.program, scope, Expr::Match(locals[on.0.index()], arms))
            }
            Expr::Call(replace, args) if self.kept.contains_key(&id) => {
                let args = self.program.atoms(args);
                let args = [
                    self.kept[&id],
                    locals[args[1].0.index()],
                    locals[args[2].0.index()],
                ];
                self.call(replace, args, scope)
            }
            _ => copy::expr(self.program, id, locals, scope, None),
        };
        self.program.terms.resume(outer);
        local
    }

    fn arms(&mut self, arms: Range, locals: &mut Vec<Atom>, level: usize) -> Range {
        let mut copied = Vec::new();
        for arm in self.program.arms(arms).to_vec() {
            let fields = self.program.fields(arm.ctor).len();
            let body = copy::within_arm(locals, level, fields, |locals| {
                self.body(arm.body, locals, level + fields)
            });
            copied.push(Arm { body, ..arm });
        }
        self.program.terms.store_arms(&copied)
    }

    /// The list of `take` without what it takes out.
    fn take_out(&mut self, take: &Take, locals: &[Atom], scope: &mut Scope) -> Atom {
        let index = take.index.map_or_else(
            || {
                let zero = zero(self.program, self.program.params(take.replace)[1]);
                copy::push(self.program, scope, zero)
            },
            |index| locals[index.0.index()],
        );
        let element = self.program.params(take.replace)[2];
        let left = self.left(take, &take.opened, element, locals, scope);
        self.call(
            take.replace,
            [locals[take.list.0.index()], index, left],
            scope,
        )
    }

    /// What stays of the `ty` that `opened` takes apart: itself without the
    /// part they come to, or without anything where it is the part.
    fn left(
        &mut self,
        take: &Take,
        opened: &[Opened],
        ty: TypeId,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let Some((&Opened { ctor, level, at }, inner)) = opened.split_first() else {
            let filler = self.fillers.of(self.program, ty);
            let filler = Expr::Static(filler.expect("only parts with a filler are taken out"));
            return copy::push(self.program, scope, filler);
        };
        let fields: Vec<_> = self.program.fields(ctor).to_vec();
        let fields: Vec<_> = (0..)
            .zip(fields)
            .map(|(field, ty)| {
                let old = Atom(Local::at(level + field));
                if field == at {
                    return self.left(take, inner, ty, locals, scope);
                }
                let filler = take
                    .given
                    .contains(&old)
                    .then(|| self.fillers.of(self.program, ty));
                filler.flatten().map_or_else(
                    || locals[old.0.index()],
                    |filler| copy::push(self.program, scope, Expr::Static(filler)),
                )
            })
            .collect();
        let fields = self.program.terms.store_atoms(fields.into_iter());
        copy::push(self.program, scope, Expr::Con(ctor, fields))
    }

    fn call(&mut self, callee: FnId, args: [Atom; 3], scope: &mut Scope) -> Atom {
        let args = self.program.terms.store_atoms(args.into_iter());
        copy::push(self.program, scope, Expr::Call(callee, args))
    }
}

/// The `count` that counts nothing.
fn zero(program: &Program, count: TypeId) -> Expr {
    let zero = (0..)
        .take(program.ctors(count).len())
        .map(|tag| program.ctor_at(count, tag))
        .find(|&ctor| program.fields(ctor).is_empty());
    Expr::Con(zero.expect("a count starts at zero"), Range::default())
}

/// The constants left where something was taken out, by its type.
#[derive(Default)]
struct Fillers(HashMap<TypeId, Option<ConstId>>);

impl Fillers {
    /// What to leave where a `ty` was, or none where it holds nothing worth
    /// taking out.
    fn of(&mut self, program: &mut Program, ty: TypeId) -> Option<ConstId> {
        *self.0.entry(ty).or_insert_with(|| {
            if !holds_storage(program, ty, &mut Vec::new()) {
                return None;
            }
            let least = least(program, ty, &mut Vec::new())?;
            program.intern(ty, &least).ok()
        })
    }
}

/// Whether a value of `ty` can hold a list or a tree, which an update
/// would rather change than copy.
pub(super) fn holds_storage(program: &Program, ty: TypeId, seen: &mut Vec<TypeId>) -> bool {
    if seen.contains(&ty) {
        return true;
    }
    match type_shape(program, ty) {
        TypeShape::Natural { .. } | TypeShape::Uninhabited | TypeShape::Unit { .. } => false,
        TypeShape::Sequence { .. } | TypeShape::Spine { .. } => true,
        _ => {
            seen.push(ty);
            let holds = program.ctors(ty).iter().any(|ctor| {
                program
                    .types_of(ctor.fields)
                    .iter()
                    .any(|&field| holds_storage(program, field, seen))
            });
            seen.pop();
            holds
        }
    }
}

/// The value of `ty` built from its first constructor that ends: an empty
/// list, a zero, a record of those.
fn least(program: &Program, ty: TypeId, seen: &mut Vec<TypeId>) -> Option<Value> {
    if seen.contains(&ty) {
        return None;
    }
    seen.push(ty);
    let found = program
        .ctors(ty)
        .iter()
        .enumerate()
        .find_map(|(tag, ctor)| {
            let fields = program
                .types_of(ctor.fields)
                .iter()
                .map(|&field| least(program, field, seen))
                .collect::<Option<Vec<_>>>()?;
            let tag = u32::try_from(tag).ok()?;
            Some(Value(program.ctor_at(ty, tag), fields))
        });
    seen.pop();
    found
}
