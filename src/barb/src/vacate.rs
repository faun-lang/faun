//! Take an element out of a list while it is changed, so that it can be changed
//! in place.
//!
//! ```text
//! match drop(list, index)               match drop(list, index)
//!   cons(found, _) =>                     cons(found, _) =>
//!     changed = f(found)            =>      kept = replace(list, index, [])
//!     replace(list, index, changed)         changed = f(found)
//!                                           replace(kept, index, changed)
//! ```
//!
//! Suppose `list` is a list of lists and `f` appends to the one it is given. On
//! the left, `list` still contains `found` during the call, so `f` has to copy it.
//! On the right, `f` can append in place, as long as nothing else refers to
//! `list`. In a tree of nested lists, this saves a copy at every level.
//!
//! If only one field of the element changes, the rest of the element can stay in
//! the list. A constant, such as `[]`, replaces that field, and any other field
//! that contains a list or tree and is used later.
//!
//! The element is taken out just before a call that could return it changed, or
//! before an item is added to its front. If the change is in one arm of a match
//! and the element is written back after the match, it is taken out before the
//! match. Three conditions apply:
//!
//! - The call must be able to return something of the type it is passed, and that
//!   type must be able to contain a list or tree. A call that only reads the
//!   element gains nothing.
//! - Every path after that must write the element back. On a path that didn't,
//!   the list would be written, and copied if it is shared, for nothing.
//! - Only those writes may read the list. Nothing may read the result of the
//!   `drop`, or the rest of the list after the element.

use rustc_hash::FxHashMap as HashMap;

use super::constant::Value;
use super::copy::{self, Scope};
use super::program::FunctionBody;
use super::recognised::Recognised;
use super::scoped::{self, Origin};
use super::sequence::sequence;
use super::walk::{nested, operands, reads};
use super::{
    Arm, Atom, Body, ConstId, CtorId, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation,
    TypeId, TypeShape, type_shape,
};

pub(crate) fn vacate(program: &mut Program) {
    let recognised = program.recognised();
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

/// An element to take out of its list.
#[derive(Clone)]
struct Take {
    list: Atom,
    index: Option<Atom>,
    replace: FnId,
    /// The matches that lead from the element to the field that is taken out,
    /// outermost first. Empty if the whole element is taken out.
    opened: Vec<Opened>,
    /// The fields of those matches that are used later, other than as constructor
    /// arguments. Those that can contain a list or tree are taken out too.
    given: Vec<Atom>,
    /// The calls that write the element back.
    writes: Vec<ExprId>,
}

/// A match on an element, or on one of its fields.
#[derive(Clone, Copy)]
struct Opened {
    ctor: CtorId,
    /// The level of its first field.
    level: usize,
    /// The index of the field that is taken out, or that contains it.
    at: usize,
}

/// An element read from a list.
#[derive(Clone)]
struct Reading {
    matched: ExprId,
    list: Atom,
    /// `None` for the first element, which is read without a `drop`.
    index: Option<Atom>,
    element: Atom,
    /// The list that was matched, which starts with the element.
    from: Atom,
    /// The rest of that list. `None` if the match returned the element, since the
    /// rest is then out of scope.
    after: Option<Atom>,
    opened: Vec<Opened>,
}

/// A body that is being searched, and the position of the search in it.
struct Reached {
    exprs: Vec<ExprId>,
    at: usize,
    /// The number of locals in scope there. Expressions after it in this body use
    /// the numbers from here on for other locals.
    level: usize,
}

struct Finder<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    origins: Vec<Origin>,
    /// The bodies that contain the current expression, outermost first.
    around: Vec<Reached>,
    /// The matches whose elements are already taken out at this point.
    taken: Vec<ExprId>,
    found: Vec<(ExprId, Take)>,
}

impl<'a> Finder<'a> {
    /// The elements to take out in the body of a function with `arity`
    /// parameters, each with the expression to take it out before.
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

    /// Search `body`. Returns the changed elements that it couldn't take out,
    /// because an enclosing body might write them back.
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
                // The element can be a local of an arm that has ended.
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

    /// The elements in `args`, whole or in part, that `callee` could return
    /// changed.
    fn given(&self, callee: FnId, args: &[Atom]) -> Vec<Reading> {
        use SequenceOperation::{Drop, Length, Take};
        // These return a part of the list or its length, but never change it.
        if matches!(self.recognised.sequence(callee), Some(Drop | Length | Take)) {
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

    /// The element that `ctor` adds an item to the front of. The list it adds to
    /// can be the element or one of its fields.
    fn pushed_onto(&self, ctor: CtorId, args: &[Atom]) -> Vec<Reading> {
        sequence(self.program, self.program.ctor(ctor).owner)
            .filter(|list| list.push == ctor)
            .and_then(|list| self.reading(args[list.recursive]))
            .into_iter()
            .collect()
    }

    /// The list element that is `part` or contains it.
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

    /// The element that the match `matched` returns, bound as `element`. This is
    /// `list.get(index)` with a default for when the list is too short.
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
        // The binding and the arm's first field have the same number, because
        // the binding is not in scope inside the arm.
        let fields = element.0.index()..element.0.index() + program.fields(arm.ctor).len();
        let Expr::Atom(Atom(result)) = program.expr(arm.body.tail) else {
            return None;
        };
        (arm.body.bindings.is_empty()
            && fields.contains(&result.index())
            && result.index() != fields.start + list.recursive)
            .then(|| self.read(matched, from, element, None))
    }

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

    /// The arguments of the `drop` that returned `rest`.
    fn dropped(&self, rest: Atom) -> Option<[Atom; 2]> {
        let Origin::Binding(drop) = self.origins[rest.0.index()] else {
            return None;
        };
        let Expr::Call(callee, args) = self.program.expr(drop) else {
            return None;
        };
        (self.recognised.sequence(callee) == Some(SequenceOperation::Drop))
            .then(|| self.program.atoms(args).try_into().ok())?
    }

    /// Plan to take the element out before the first of `exprs`, which is or
    /// contains the change. `None` if [`Self::writes`] finds that it can't be.
    fn take(&mut self, reading: &Reading, exprs: &[ExprId]) -> Option<Take> {
        let writes = self.writes(reading, exprs)?;
        let Expr::Call(replace, _) = self.program.expr(*writes.first()?) else {
            return None;
        };
        // The first of `exprs` can be a match that contains the change. Fields
        // bound inside that match are not in scope before it.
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

    /// The calls after the first of `exprs` that write the element back. `None`
    /// if a path has no such call, if anything else reads the list, or if one of
    /// the calls already writes back another element.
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

    /// The fields of `opened` that `exprs` use, other than as constructor
    /// arguments.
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

    /// Whether every path through `exprs` writes the element back. Adds the calls
    /// that do to `writes`.
    fn written(&mut self, reading: &Reading, exprs: &[ExprId], writes: &mut Vec<ExprId>) -> bool {
        let program = self.program;
        let level = self.origins.len();
        let found = exprs.iter().any(|&expr| {
            let written = match program.expr(expr) {
                Expr::Call(callee, args) => {
                    let writes_over = self.recognised.sequence(callee)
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

    /// Whether `index` is known to be the index of the element.
    fn is_at(&self, reading: &Reading, index: Atom) -> bool {
        let Some(at) = reading.index else {
            return scoped::is_empty(self.program, &self.origins, index);
        };
        scoped::same(self.program, &self.origins, at, index)
    }
}

/// The bindings of `body` and then its tail.
pub(super) fn exprs(program: &Program, body: Body) -> Vec<ExprId> {
    let bindings = program.bindings(body.bindings).iter().copied();
    bindings.chain([body.tail]).collect()
}

/// Whether a value of type `ty` can contain one of type `wanted`.
fn holds(program: &Program, ty: TypeId, wanted: TypeId, seen: &mut Vec<TypeId>) -> bool {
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

/// Copies a body and takes out the elements in `takes`.
struct Taking<'a> {
    program: &'a mut Program,
    fillers: &'a mut Fillers,
    takes: HashMap<ExprId, Vec<Take>>,
    /// For each call that writes an element back, the list to write it to.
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
        // Two arms can share an expression, so its entry is used again.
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

    /// Write the call that takes the element out, and return the new list.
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

    /// Build what replaces a value of type `ty` in the list. If `opened` is empty,
    /// this is a constant. Otherwise it is the same value with constants in the
    /// field that `opened` leads to and in those of `take.given` that need one.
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

fn zero(program: &Program, count: TypeId) -> Expr {
    let zero = (0..)
        .take(program.ctors(count).len())
        .map(|tag| program.ctor_at(count, tag))
        .find(|&ctor| program.fields(ctor).is_empty());
    Expr::Con(zero.expect("a count starts at zero"), Range::default())
}

/// The constant to leave in place of a value, for each type.
#[derive(Default)]
struct Fillers(HashMap<TypeId, Option<ConstId>>);

impl Fillers {
    /// `None` if values of this type contain no list or tree, so that taking one
    /// out saves no copy, or if the type has no finite value.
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

/// Whether a value of type `ty` can contain a list or a tree, which are worth
/// changing in place.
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

/// A small value of type `ty`, such as an empty list, zero, or a record of them.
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
