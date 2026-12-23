//! Building a list front to back.
//!
//! A walk answering `[f(x), *walk(rest)]` builds on the way out: each call
//! waits for the rest before putting its element in front, so it goes as
//! deep as its list is long. Written with an accumulator it would be a loop,
//! but one building backwards that must turn round at the end. A sequence is
//! a buffer, and a buffer grows at its end where nothing else holds it, so
//! the walk is written again carrying what it has built so far, each element
//! put after it:
//!
//! ```text
//! walk([], ..) = base                   walk'([], .., built) = built ++ base
//! walk([x, *rest], ..) =                walk'([x, *rest], .., built) =
//!   [f(x), *walk(rest, ..)]               walk'(rest, .., built ++ [f(x)])
//! ```
//!
//! and `walk` calls `walk'` with nothing built. Every call `walk'` makes of
//! itself is then in tail position, which is a loop.
//!
//! A chain has no end to put an element after. There `built` is a chain with
//! the last element first, and a clause calling nothing turns it round onto
//! what it answers. Each link is written again in place, so the walk still
//! allocates each once.
//!
//! The list may be a field of what the walk answers, the rest of a pair it
//! took apart and put back together around one more element: `map_with_state`
//! answers its state beside its list. A call answering the walk's answer
//! outright is a call of `walk'` handing on what was built, as a filter
//! skipping an element does; a clause calling nothing answers what was
//! built followed by what it answers. Any other call of itself leaves the
//! walk as it was.
//!
//! Nothing is recognized by name: the clauses' shapes are what is read, and
//! the definitions putting one element or one list after another are
//! written here, as recognized sequence operations, where none is found.

use super::program::FunctionBody;
use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::sequence::{SequenceConstructors, links};
use super::{Arm, Atom, Body, CtorId, Expr, FnId, Local, Program, Range, SequenceOperation};
use super::{TypeId, TypeShape, type_shape};

/// Rewrite every walk building a list on the way out to build it front to
/// back.
pub(crate) fn forward(program: &mut Program) {
    let recognised = program.recognised().clone();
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

/// Where the list a walk builds is in what it answers.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// It is the result.
    Whole,
    /// It is this field of the result's one constructor.
    Field { ctor: CtorId, field: usize },
}

/// A walk this rewrites: the list it builds, its constructors, and where it
/// is in the result.
struct Walk {
    list: TypeId,
    shape: SequenceConstructors,
    place: Place,
}

/// What one way through a body answers.
enum Tail {
    /// A match, each arm read on its own.
    Branch,
    /// Its own answer for other arguments: a call of itself in tail position.
    Pass,
    /// Its own answer for other arguments with one more link in front, of
    /// these `fields`, where the list is.
    Step { fields: Range, place: Place },
    /// Something calling nothing of itself.
    Base,
}

/// Whether `id` is a walk this rewrites, and if so what it builds.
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
    let shape = links(program, list)?;
    Some(Walk { list, shape, place })
}

/// Whether [`forward`] writes `id` as a loop.
pub(super) fn becomes_a_loop(program: &Program, id: FnId) -> bool {
    walk(program, id).is_some()
}

/// Whether every way through `body`, whose first binding takes `base`, is
/// one this rewrites, all building the list at one place; how many step.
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

/// What way through it `body` is, where it is one this rewrites.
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
        && let Some((fields, place)) = stepped(program, body, base)
    {
        return Some(Tail::Step { fields, place });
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

/// The fields of the link a body whose last binding calls itself puts in
/// front of what that call answers, as its tail, and where the list is: the
/// call's answer the rest of a push, or a field of it destructured and put
/// back together as one.
fn stepped(program: &Program, body: Body, base: usize) -> Option<(Range, Place)> {
    let count = program.bindings(body.bindings).len();
    let call = base + count - 1;
    let (pushed, place) = match program.expr(body.tail) {
        // `[x, *walk(rest)]`
        Expr::Con(ctor, fields) => (pushed(program, ctor, fields, call)?, Place::Whole),
        // `(a, list) = walk(rest); (a, [x, *list])`
        Expr::Match(on, arms) if on.0.index() == call => {
            let &[arm] = program.arms(arms) else {
                return None;
            };
            let (pushed, field) = rebuilt(program, arm, base + count)?;
            let place = Place::Field {
                ctor: arm.ctor,
                field,
            };
            (pushed, place)
        }
        _ => return None,
    };
    // The link is of what is made before the call, never of what it answers.
    let made_before = |field: &&Atom| field.0.index() < call;
    let fields = program.atoms(pushed);
    (fields.iter().filter(made_before).count() + 1 == fields.len()).then_some((pushed, place))
}

/// Where an arm destructuring what a call answered, its fields from level
/// `first`, puts it back together with one field pushed onto: the fields of
/// the push, and which field.
fn rebuilt(program: &Program, arm: Arm, first: usize) -> Option<(Range, usize)> {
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
    // Every field is the one taken out there, but one: the push, once.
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
    Some((pushed(program, push, pushed_fields, first + field)?, field))
}

/// The `fields` of a push whose rest is local `rest`, where `ctor` is the
/// push of a type of links.
fn pushed(program: &Program, ctor: CtorId, fields: Range, rest: usize) -> Option<Range> {
    let shape = links(program, program.ctor(ctor).owner)?;
    let is_rest = |field: &Atom| field.0.index() == rest;
    (ctor == shape.push && is_rest(&program.atoms(fields)[shape.recursive])).then_some(fields)
}

/// Whether `expr` calls `id`, anywhere in it.
fn calls_itself(program: &Program, id: FnId, expr: super::ExprId) -> bool {
    super::walk::nested(program, [expr])
        .any(|inner| matches!(program.expr(inner), Expr::Call(callee, _) if callee == id))
}

/// What a rewritten walk calls, for one type of links.
#[derive(Clone, Copy)]
struct Helpers {
    /// Puts one element after what was built. A chain has nothing to call.
    append: Option<FnId>,
    /// Puts what was built before a list, turned round where it is a chain.
    finish: FnId,
}

struct Writer<'a> {
    program: &'a mut Program,
    recognised: Recognised,
    helpers: HashMap<TypeId, Helpers>,
}

/// One walk being written again: itself, what it now calls, and where the
/// list built so far is.
struct Rewriting<'w> {
    walk: &'w Walk,
    id: FnId,
    forward: FnId,
    helpers: Helpers,
    built: Atom,
}

impl Writer<'_> {
    /// Write `walk'` and answer `walk`'s body calling it with nothing built.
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
        let nothing = copy::push(self.program, &mut scope, Expr::Con(walk.shape.empty, none));
        let args = (0..arity)
            .map(|at| Atom(Local::at(at)))
            .chain([nothing])
            .collect();
        let result = self.call(&mut scope, forward, args);
        copy::close(self.program, scope, result)
    }

    /// Write one way through `body`, whose first binding took `base`, into
    /// `scope`, each local read through `locals`: what it answers.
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
            .write_at(self.program.terms.line(body.tail));
        let written = match tail {
            Tail::Branch => {
                let level = base + bindings.len();
                self.branch(rewriting, body.tail, locals, level, scope)
            }
            // `walk(..)` is `walk'(.., built)`.
            Tail::Pass => self.again(rewriting, body.tail, locals, rewriting.built, scope),
            // `[x, *walk(..)]` is `walk'(.., built ++ [x])`.
            Tail::Step { fields, .. } => {
                let &call = bindings.last().expect("a step calls itself last");
                let built = self.link(rewriting, fields, locals, scope);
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

    /// What was built with one more link, whose element has these `fields`.
    fn link(
        &mut self,
        rewriting: &Rewriting<'_>,
        fields: Range,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let SequenceConstructors {
            push, recursive, ..
        } = rewriting.walk.shape;
        let mut linked: Vec<Atom> = (self.program.atoms(fields).iter().enumerate())
            .map(|(at, field)| {
                if at == recursive {
                    rewriting.built
                } else {
                    locals[field.0.index()]
                }
            })
            .collect();
        if let Some(append) = rewriting.helpers.append {
            // A sequence's push has one element beside the rest.
            let element = linked.remove(usize::from(recursive == 0));
            return self.call(scope, append, vec![rewriting.built, element]);
        }
        let linked = self.program.terms.store_atoms(linked.into_iter());
        copy::push(self.program, scope, Expr::Con(push, linked))
    }

    /// A match, each arm written as a way through of its own. Its arms'
    /// fields take the next levels after `level` in the source.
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

    /// The call of itself `call` makes, as a call of `walk'` handing on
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

    /// What a clause calling nothing of itself answers, with what was built
    /// before its list.
    fn finish(&mut self, rewriting: &Rewriting<'_>, result: Atom, scope: &mut Scope) -> Atom {
        let finish = rewriting.helpers.finish;
        let built = rewriting.built;
        match rewriting.walk.place {
            Place::Whole => self.call(scope, finish, vec![built, result]),
            Place::Field { ctor, field } => {
                let fields = self.program.fields(ctor).len();
                let taken: Vec<Atom> = (0..fields)
                    .map(|at| Atom(Local::at(scope.level + at)))
                    .collect();
                let mut inner = Scope::at(scope.level + fields);
                let joined = self.call(&mut inner, finish, vec![built, taken[field]]);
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

    /// The definitions putting one element, and one list, after a list of
    /// the walk's type: found among those recognized, or written.
    fn helpers(&mut self, walk: &Walk) -> Helpers {
        if let Some(&helpers) = self.helpers.get(&walk.list) {
            return helpers;
        }
        let helpers = self.written_helpers(walk.list);
        self.helpers.insert(walk.list, helpers);
        helpers
    }

    fn written_helpers(&mut self, list: TypeId) -> Helpers {
        let TypeShape::Sequence { element, .. } = type_shape(self.program, list) else {
            return Helpers {
                append: None,
                finish: super::sequence::write_reverse_onto(self.program, list),
            };
        };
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
        Helpers {
            append: Some(append),
            finish: prepend,
        }
    }
}
