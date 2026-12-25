//! Rewrites a function that returns `[f(x), *walk(rest)]` to build its list
//! front to back.
//!
//! As written, each call waits for the rest of the list before it adds its
//! element, so the recursion is as deep as the list is long. A list is stored
//! in a buffer that can grow at its end while nothing else uses it. So the walk
//! gets a parameter with the list built so far, and appends each element to it:
//!
//! ```text
//! walk([], ..) = base                   walk'([], .., built) = built ++ base
//! walk([x, *rest], ..) =                walk'([x, *rest], .., built) =
//!   [f(x), *walk(rest, ..)]               walk'(rest, .., built ++ [f(x)])
//! ```
//!
//! `walk` then only calls `walk'` with an empty list. Every recursive call in
//! `walk'` is a tail call, so it compiles to a loop.
//!
//! The list may also be a field of the result, if the walk destructures the
//! result of the recursive call and builds it again with one more element in
//! that field. `map_with_state` does this to return a state with its list.
//!
//! A path may also return `walk(rest)` unchanged, as a filter does when it
//! skips an element. It becomes a call of `walk'` with the same list. A path
//! without a recursive call puts the built list before its own. If a path calls
//! the walk in any other way, the walk isn't rewritten.
//!
//! A walk is recognized by the shape of its body. The rewrite uses the
//! program's recognized append and concatenation, and writes them if there are
//! none.

use std::rc::Rc;

use super::program::FunctionBody;
use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::recognised::Recognised;
use super::{Arm, Atom, Body, CtorId, Expr, FnId, Local, Program, SequenceOperation, TypeId};
use super::{TypeShape, type_shape};

/// Rewrites every walk that builds a list after its recursive call returns, so
/// that it builds the list front to back.
pub(crate) fn forward(program: &mut Program) {
    let recognised = program.recognised();
    let count = program.functions().len();
    let mut writer = Writer {
        recognised,
        helpers: HashMap::default(),
        program,
    };
    let mut bodies = Vec::new();
    for at in 0..count {
        let id = FnId::at(at);
        if writer.recognised.is_recognised(id) {
            continue;
        }
        let Some(walk) = walk(writer.program, id) else {
            continue;
        };
        bodies.push(FunctionBody::new(id, writer.rewrite(id, &walk)));
    }
    writer.program.replace_bodies(bodies);
}

/// The position of the list in the result of a walk.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// The list is the whole result.
    Whole,
    /// The list is a field of the result, whose type has one constructor.
    Field { ctor: CtorId, field: usize },
}

/// A definition that can be rewritten, with the type of the list it builds and
/// that type's constructors.
struct Walk {
    list: TypeId,
    empty: CtorId,
    push: CtorId,
    recursive: usize,
    place: Place,
}

/// The end of one path through a body.
enum Tail {
    /// A match, whose arms are separate paths.
    Branch,
    /// A recursive call in tail position.
    Pass,
    /// A recursive call, with `element` added to the front of its list.
    Step { element: Atom, place: Place },
    /// A result computed without a recursive call.
    Base,
}

/// Returns the walk that `id` defines, if it can be rewritten.
fn walk(program: &Program, id: FnId) -> Option<Walk> {
    let body = program.function(id).body()?;
    let result = program.function(id).result;
    let base = program.params(id).len();
    let mut place = None;
    let mut steps = 0_usize;
    if !read(program, id, body, base, &mut place, &mut steps) || steps == 0 {
        return None;
    }
    let place = place?;
    if let Place::Field { ctor, .. } = place
        && (program.ctor(ctor).owner != result || program.ctors(result).len() != 1)
    {
        return None;
    }
    let list = match place {
        Place::Whole => result,
        Place::Field { ctor, field } => program.types_of(program.ctor(ctor).fields)[field],
    };
    let TypeShape::Sequence {
        empty,
        push,
        recursive,
        ..
    } = type_shape(program, list)
    else {
        return None;
    };
    (program.fields(push).len() == 2).then_some(Walk {
        list,
        empty,
        push,
        recursive,
        place,
    })
}

/// Returns whether every path through `body` can be rewritten and all of them
/// build the list in the same place.
///
/// Adds the number of paths that add an element to `steps`. `base` is the level
/// of the body's first binding.
fn read(
    program: &Program,
    id: FnId,
    body: Body,
    base: usize,
    place: &mut Option<Place>,
    steps: &mut usize,
) -> bool {
    let Some(tail) = tail(program, id, body, base) else {
        return false;
    };
    match tail {
        Tail::Branch => {
            let Expr::Match(_, arms) = program.expr(body.tail) else {
                unreachable!("a branch is a match");
            };
            let level = base + program.bindings(body.bindings).len();
            program.arms(arms).iter().all(|arm| {
                let fields = program.fields(arm.ctor).len();
                read(program, id, arm.body, level + fields, place, steps)
            })
        }
        Tail::Pass | Tail::Base => true,
        Tail::Step { place: found, .. } => {
            *steps += 1;
            place.get_or_insert(found) == &found
        }
    }
}

/// Classifies the end of `body`, or returns `None` if the walk can't be
/// rewritten.
fn tail(program: &Program, id: FnId, body: Body, base: usize) -> Option<Tail> {
    let bindings = program.bindings(body.bindings);
    let before = bindings.split_last();
    let calls_before = |upto: &[super::ExprId]| {
        upto.iter()
            .any(|&binding| calls_itself(program, id, binding))
    };
    if !calls_itself(program, id, body.tail) && !calls_before(bindings) {
        return Some(Tail::Base);
    }
    if let Some((&last, earlier)) = before
        && matches!(program.expr(last), Expr::Call(callee, _) if callee == id)
        && !calls_before(earlier)
        && let Some((element, place)) = stepped(program, body, base)
    {
        return Some(Tail::Step { element, place });
    }
    if calls_before(bindings) {
        return None;
    }
    match program.expr(body.tail) {
        Expr::Call(callee, _) if callee == id => Some(Tail::Pass),
        Expr::Match(..) => Some(Tail::Branch),
        _ => None,
    }
}

/// For a body whose last binding is the recursive call, returns the element
/// that the tail adds to the front of the call's list, and the position of that
/// list.
fn stepped(program: &Program, body: Body, base: usize) -> Option<(Atom, Place)> {
    let count = program.bindings(body.bindings).len();
    let call = base + count - 1;
    let (element, place) = match program.expr(body.tail) {
        // `[x, *walk(rest)]`
        Expr::Con(ctor, fields) => {
            let element = pushed(program, ctor, program.atoms(fields), call)?;
            (element, Place::Whole)
        }
        // `(a, list) = walk(rest); (a, [x, *list])`
        Expr::Match(on, arms) if on.0.index() == call => {
            let &[arm] = program.arms(arms) else {
                return None;
            };
            let (element, field) = rebuilt(program, arm, base + count)?;
            let place = Place::Field {
                ctor: arm.ctor,
                field,
            };
            (element, place)
        }
        _ => return None,
    };
    // The element must be computed before the call, so it can't depend on the
    // call's result.
    (element.0.index() < call).then_some((element, place))
}

/// Finds the element that an arm adds to one field of the call's result, and
/// the index of that field.
///
/// The arm must destructure the result and build the same constructor again.
/// `first` is the level of its first field.
fn rebuilt(program: &Program, arm: Arm, first: usize) -> Option<(Atom, usize)> {
    let taken = program.fields(arm.ctor).len();
    let &[pushing] = program.bindings(arm.body.bindings) else {
        return None;
    };
    let Expr::Con(push, pushed_fields) = program.expr(pushing) else {
        return None;
    };
    let Expr::Con(again, fields) = program.expr(arm.body.tail) else {
        return None;
    };
    let fields = program.atoms(fields);
    if again != arm.ctor || fields.len() != taken {
        return None;
    }
    // Every other field must be passed through unchanged.
    let pushed_at = first + taken;
    let mut field = None;
    for (at, atom) in fields.iter().enumerate() {
        if atom.0.index() == pushed_at && field.is_none() {
            field = Some(at);
        } else if atom.0.index() != first + at {
            return None;
        }
    }
    let field = field?;
    let element = pushed(program, push, program.atoms(pushed_fields), first + field)?;
    Some((element, field))
}

/// If `ctor` adds an element to the front of the list in local `rest`, returns
/// the element. It must not be `rest` itself.
fn pushed(program: &Program, ctor: CtorId, fields: &[Atom], rest: usize) -> Option<Atom> {
    let TypeShape::Sequence {
        push, recursive, ..
    } = type_shape(program, program.ctor(ctor).owner)
    else {
        return None;
    };
    let &[a, b] = fields else {
        return None;
    };
    let (element, tail) = if recursive == 0 { (b, a) } else { (a, b) };
    (ctor == push && tail.0.index() == rest && element.0.index() != rest).then_some(element)
}

fn calls_itself(program: &Program, id: FnId, expr: super::ExprId) -> bool {
    super::walk::nested(program, [expr])
        .any(|inner| matches!(program.expr(inner), Expr::Call(callee, _) if callee == id))
}

/// The operations that a rewritten walk calls, for one type of list.
#[derive(Clone, Copy)]
struct Helpers {
    append: FnId,
    prepend: FnId,
}

struct Writer<'a> {
    program: &'a mut Program,
    recognised: Rc<Recognised>,
    helpers: HashMap<TypeId, Helpers>,
}

/// The walk being rewritten. `forward` is the new definition, and `built` is
/// its parameter with the list built so far.
struct Rewriting<'w> {
    walk: &'w Walk,
    id: FnId,
    forward: FnId,
    helpers: Helpers,
    built: Atom,
}

impl Writer<'_> {
    /// Writes `walk'`, and returns a new body for `walk` that calls it with an
    /// empty list.
    fn rewrite(&mut self, id: FnId, walk: &Walk) -> Body {
        let helpers = self.helpers(walk);
        let params = self.program.params(id).to_vec();
        let result = self.program.function(id).result;
        let name = format!(
            "{}.forward",
            self.program.name(self.program.function(id).name)
        );
        let mut taking = params.clone();
        taking.push(walk.list);
        let forward = self.program.declare(&name, &taking, result);
        let arity = params.len();
        let rewriting = Rewriting {
            walk,
            id,
            forward,
            helpers,
            built: Atom(Local::at(arity)),
        };
        let body = self.program.function(id).body().expect("a walk has a body");
        let mut locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let mut scope = Scope::at(arity + 1);
        let result = self.write(&rewriting, body, &mut locals, &mut scope, arity);
        let written = copy::close(self.program, scope, result);
        self.program.replace_body(forward, written);

        let mut scope = Scope::at(arity);
        let none = self.program.terms.store_atoms(std::iter::empty());
        let nothing = copy::push(self.program, &mut scope, Expr::Con(walk.empty, none));
        let args = (0..arity)
            .map(|at| Atom(Local::at(at)))
            .chain([nothing])
            .collect();
        let result = self.call(&mut scope, forward, args);
        copy::close(self.program, scope, result)
    }

    /// Writes one path of `body` into `scope` and returns its result. `base` is
    /// the level of the body's first binding in the source, and `locals` maps
    /// the source's locals to the new ones.
    fn write(
        &mut self,
        rewriting: &Rewriting<'_>,
        body: Body,
        locals: &mut Vec<Atom>,
        scope: &mut Scope,
        base: usize,
    ) -> Atom {
        let tail = tail(self.program, rewriting.id, body, base)
            .expect("the loop tail must match its analyzed shape");
        let bindings = self.program.bindings(body.bindings).to_vec();
        let kept = match tail {
            Tail::Step { .. } => &bindings[..bindings.len() - 1],
            Tail::Branch | Tail::Pass | Tail::Base => &bindings[..],
        };
        for &binding in kept {
            let value = copy::expr(self.program, binding, locals, scope, None);
            locals.push(value);
        }
        let outer = self
            .program
            .terms
            .write_at(self.program.terms.place(body.tail));
        let written = match tail {
            Tail::Branch => {
                let level = base + bindings.len();
                self.branch(rewriting, body.tail, locals, level, scope)
            }
            // `walk(..)` is `walk'(.., built)`.
            Tail::Pass => self.again(rewriting, body.tail, locals, rewriting.built, scope),
            // `[x, *walk(..)]` is `walk'(.., built ++ [x])`.
            Tail::Step { element, .. } => {
                let &call = bindings.last().expect("a step calls itself last");
                let element = locals[element.0.index()];
                let append = rewriting.helpers.append;
                let built = self.call(scope, append, vec![rewriting.built, element]);
                self.again(rewriting, call, locals, built, scope)
            }
            Tail::Base => {
                let result = copy::expr(self.program, body.tail, locals, scope, None);
                self.finish(rewriting, result, scope)
            }
        };
        self.program.terms.resume(outer);
        written
    }

    /// Writes a match whose arms are separate paths. In the source, the fields
    /// of an arm start at `level`.
    fn branch(
        &mut self,
        rewriting: &Rewriting<'_>,
        expr: super::ExprId,
        locals: &mut Vec<Atom>,
        level: usize,
        scope: &mut Scope,
    ) -> Atom {
        let Expr::Match(on, arms) = self.program.expr(expr) else {
            unreachable!("a branch is a match");
        };
        let mut rebuilt = Vec::new();
        for arm in self.program.arms(arms).to_vec() {
            let fields = self.program.fields(arm.ctor).len();
            let mut arm_scope = Scope::at(scope.level + fields);
            let result = copy::within_arm(locals, scope.level, fields, |locals| {
                self.write(rewriting, arm.body, locals, &mut arm_scope, level + fields)
            });
            rebuilt.push(Arm {
                ctor: arm.ctor,
                body: copy::close(self.program, arm_scope, result),
            });
        }
        let arms = self.program.terms.store_arms(&rebuilt);
        copy::push(self.program, scope, Expr::Match(locals[on.0.index()], arms))
    }

    /// Writes the recursive call `call` as a call of `walk'` that passes on
    /// `built`.
    fn again(
        &mut self,
        rewriting: &Rewriting<'_>,
        call: super::ExprId,
        locals: &[Atom],
        built: Atom,
        scope: &mut Scope,
    ) -> Atom {
        let Expr::Call(_, args) = self.program.expr(call) else {
            unreachable!("a recursive step must be a self-call");
        };
        let args = self
            .program
            .atoms(args)
            .iter()
            .map(|atom| locals[atom.0.index()])
            .chain([built])
            .collect();
        self.call(scope, rewriting.forward, args)
    }

    /// Writes the result of a path without a recursive call, with `built` put
    /// before its list.
    fn finish(&mut self, rewriting: &Rewriting<'_>, result: Atom, scope: &mut Scope) -> Atom {
        let prepend = rewriting.helpers.prepend;
        let built = rewriting.built;
        match rewriting.walk.place {
            Place::Whole => self.call(scope, prepend, vec![built, result]),
            Place::Field { ctor, field } => {
                let fields = self.program.fields(ctor).len();
                let taken: Vec<Atom> = (0..fields)
                    .map(|at| Atom(Local::at(scope.level + at)))
                    .collect();
                let mut inner = Scope::at(scope.level + fields);
                let joined = self.call(&mut inner, prepend, vec![built, taken[field]]);
                let mut rebuilt = taken;
                rebuilt[field] = joined;
                let rebuilt = self.program.terms.store_atoms(rebuilt.into_iter());
                let again = copy::push(self.program, &mut inner, Expr::Con(ctor, rebuilt));
                let body = copy::close(self.program, inner, again);
                let arms = self.program.terms.store_arms(&[Arm { ctor, body }]);
                copy::push(self.program, scope, Expr::Match(result, arms))
            }
        }
    }

    fn call(&mut self, scope: &mut Scope, callee: FnId, args: Vec<Atom>) -> Atom {
        let args = self.program.terms.store_atoms(args.into_iter());
        copy::push(self.program, scope, Expr::Call(callee, args))
    }

    /// Returns the append and concatenation for the walk's type of list. Writes
    /// them if the program has none.
    fn helpers(&mut self, walk: &Walk) -> Helpers {
        if let Some(&helpers) = self.helpers.get(&walk.list) {
            return helpers;
        }
        let list = walk.list;
        let element = self.program.types_of(self.program.ctor(walk.push).fields)
            [usize::from(walk.recursive == 0)];
        let prepend = self
            .recognised
            .sequence_over(self.program, SequenceOperation::Prepend, &[list, list])
            .unwrap_or_else(|| {
                let reverse = super::sequence::write_reverse_onto(self.program, list);
                super::sequence::write_prepend(self.program, list, reverse)
            });
        let append = self
            .recognised
            .sequence_over(self.program, SequenceOperation::Append, &[list, element])
            .unwrap_or_else(|| super::sequence::write_append(self.program, list, element, prepend));
        let helpers = Helpers { append, prepend };
        self.helpers.insert(list, helpers);
        helpers
    }
}
