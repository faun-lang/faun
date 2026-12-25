//! Reads a list from its end instead of reversing it first.
//!
//! `fold_right` and `xs.reverse().fold(..)` reverse a list onto an empty one
//! and then read the copy from the front. The definition that reads it, called
//! a walk here, can read the original from its end instead:
//!
//! ```text
//! w(.., reverse(xs, []), ..)       w'(.., xs, len(xs), ..)
//! w(.., [], ..)       = empty      w'(.., xs, zero, ..)    = empty
//! w(.., [x, *r], ..)  = step       w'(.., xs, succ(p), ..) = match drop(xs, p)
//!   where step calls w(.., r, ..)    [] => empty
//!                                    [x, *_] => step, calling w'(.., xs, p, ..)
//! ```
//!
//! The walk may read its list only in this match, and may use the rest `r` only
//! as the list for its recursive calls. The elements then come in the same
//! order as from the copy, and no copy is built. Enter through [`from_end`].

use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::scoped::{self, Origin, is_empty};
use super::walk::{self, TopMatch, split_arms, top_match};
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, SequenceOperation, TypeId, TypeShape,
    parameter, type_shape,
};

/// Rewrites each call that passes a list reversed onto an empty one, if nothing
/// else reads the reversed list.
pub(crate) fn from_end(program: &mut Program) {
    let recognised = program.recognised().clone();
    let count = program.functions().len();
    let mut walks: HashMap<(FnId, usize), Option<FromEnd>> = HashMap::default();
    let mut bodies = Vec::new();
    for id in (0..count).map(FnId::at) {
        if recognised.is_recognised(id) {
            continue;
        }
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let mut rewrites = Rewrites::default();
        for site in reversed_walks(program, &recognised, id, body) {
            let written = *walks
                .entry((site.walk, site.list))
                .or_insert_with(|| write_from_end(program, &recognised, site.walk, site.list));
            if let Some(FromEnd { walk, length }) = written {
                rewrites.calls.insert(site.call, (site.list, walk));
                rewrites.reversals.insert(site.reversal, length);
            }
        }
        if !rewrites.calls.is_empty() {
            let rewritten = rewrites.apply(program, id, body);
            bodies.push(FunctionBody::new(id, rewritten));
        }
    }
    program.replace_bodies(bodies);
}

/// A walk that reads its list from the end, and the definition that returns the
/// list's length, which is where the walk starts.
#[derive(Clone, Copy)]
struct FromEnd {
    walk: FnId,
    length: FnId,
}

/// The changes to one body. `calls` maps a call to the position of its list
/// argument and to the new walk. `reversals` maps a reversal to the length
/// definition that replaces it.
#[derive(Default)]
struct Rewrites {
    calls: HashMap<ExprId, (usize, FnId)>,
    reversals: HashMap<ExprId, FnId>,
}

impl Rewrites {
    /// Replaces each reversal with the length of the list it reversed. Only the
    /// call reads that local, and it now passes both the list and the length.
    fn apply(&self, program: &mut Program, id: FnId, body: Body) -> Body {
        let mut reversed: HashMap<usize, Atom> = HashMap::default();
        let mut edit = |program: &mut Program, scope: &mut Scope, at: ExprId, expr: Expr| {
            let Expr::Call(_, args) = expr else {
                return expr;
            };
            let mut args = program.atoms(args).to_vec();
            if let Some(&length) = self.reversals.get(&at) {
                reversed.insert(scope.level, args[0]);
                return Expr::Call(length, program.terms.store_atoms(std::iter::once(args[0])));
            }
            let Some(&(list, from_end)) = self.calls.get(&at) else {
                return expr;
            };
            let length = args[list];
            args[list] = reversed[&length.0.index()];
            args.push(length);
            Expr::Call(from_end, program.terms.store_atoms(args.into_iter()))
        };
        let arity = program.params(id).len();
        let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        copy::body(program, body, locals, arity, Some(&mut edit))
    }
}

/// A call of `walk` whose argument `list` is the result of `reversal`, which
/// reverses a list onto an empty one.
#[derive(Clone, Copy)]
struct Site {
    call: ExprId,
    walk: FnId,
    list: usize,
    reversal: ExprId,
}

/// Finds the calls to rewrite. Reads of a reversal are counted by the
/// expression that bound it, because two arms can use the same local for
/// different values.
fn reversed_walks(program: &Program, recognised: &Recognised, id: FnId, body: Body) -> Vec<Site> {
    let mut found = Vec::new();
    let mut reads: HashMap<ExprId, usize> = HashMap::default();
    scoped::visit(
        program,
        body,
        &mut scoped::parameters(program, id),
        &mut |expr, origins: &[Origin]| {
            for atom in walk::operands(program, expr) {
                if let Origin::Binding(wrote) = origins[atom.0.index()] {
                    *reads.entry(wrote).or_default() += 1;
                }
            }
            let Expr::Call(walk, args) = program.expr(expr) else {
                return;
            };
            if recognised.is_recognised(walk) || walk == id {
                return;
            }
            let sites = program.atoms(args).iter().enumerate();
            found.extend(sites.filter_map(|(list, &arg)| {
                let reversal = reversal_onto_nothing(program, recognised, origins, arg)?;
                Some(Site {
                    call: expr,
                    walk,
                    list,
                    reversal,
                })
            }));
        },
    );
    found.retain(|site| reads[&site.reversal] == 1);
    found.dedup_by_key(|site| site.call);
    found
}

/// Returns the expression that binds `atom`, if it reverses a list onto an
/// empty one.
fn reversal_onto_nothing(
    program: &Program,
    recognised: &Recognised,
    origins: &[Origin],
    atom: Atom,
) -> Option<ExprId> {
    let Origin::Binding(wrote) = origins[atom.0.index()] else {
        return None;
    };
    let Expr::Call(reverse, args) = program.expr(wrote) else {
        return None;
    };
    let &[_, onto] = program.atoms(args) else {
        return None;
    };
    (recognised.sequences.get(reverse.index()) == Some(&Some(SequenceOperation::ReverseOnto))
        && is_empty(program, origins, onto))
    .then_some(wrote)
}

/// Writes a copy of `walk` that reads its parameter `list` from the end.
/// Returns nothing if the walk uses its list in any other way.
fn write_from_end(
    program: &mut Program,
    recognised: &Recognised,
    walk: FnId,
    list: usize,
) -> Option<FromEnd> {
    let shape = Walk::of(program, walk, list)?;
    let ty = program.params(walk)[list];
    let length = recognised.sequence_over(program, SequenceOperation::Length, &[ty]);
    let count = match length {
        Some(length) => program.function(length).result,
        None => (0..program.types().len())
            .map(TypeId::at)
            .find(|&ty| matches!(type_shape(program, ty), TypeShape::Natural { .. }))?,
    };
    let length = length.unwrap_or_else(|| super::sequence::write_length(program, ty, count));
    let drop = recognised
        .sequence_over(program, SequenceOperation::Drop, &[ty, count])
        .unwrap_or_else(|| super::sequence::write_drop(program, ty, count));
    let from_end = program.declare_variant(walk, "from_end", |params| {
        params.push(parameter("at".to_owned(), count));
    });
    let reading = Reading {
        list,
        count,
        drop,
        from_end,
        walk,
    };
    let body = shape.counted_down(program, &reading)?;
    program.replace_body(from_end, body);
    Some(FromEnd {
        walk: from_end,
        length,
    })
}

/// The definitions and positions used to write the walk from the end. It reads
/// its list with `drop` at a position of type `count`.
struct Reading {
    list: usize,
    count: TypeId,
    drop: FnId,
    from_end: FnId,
    walk: FnId,
}

fn param(at: usize) -> Atom {
    Atom(Local::at(at))
}

/// Stores two arms in the order of their constructors' tags.
fn by_tag(program: &mut Program, arms: [(super::CtorId, Body); 2]) -> super::Range {
    let mut arms = arms.map(|(ctor, body)| Arm { ctor, body });
    arms.sort_by_key(|arm| program.tag(arm.ctor));
    program.terms.store_arms(&arms)
}

/// The arms of a walk that starts by matching on its list. The empty arm never
/// calls the walk. The step uses the rest only as the list of its recursive
/// calls.
struct Walk {
    empty: Arm,
    step: Arm,
}

impl Walk {
    fn of(program: &Program, walk: FnId, list: usize) -> Option<Self> {
        let body = program.function(walk).body()?;
        let arity = program.params(walk).len();
        let ty: TypeId = program.params(walk)[list];
        let TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } = type_shape(program, ty)
        else {
            return None;
        };
        let TopMatch { subject, arms } = top_match(program, body)?;
        let [empty, step] = split_arms(program, arms, empty, push)?;
        let within = |body: Body| walk::within(program, body);
        let reads = |body: Body, level: usize| walk::reads(program, within(body), level);
        let rest = arity + recursive;
        let mut calls = 0;
        let passes_rest = within(step.body).all(|expr| match program.expr(expr) {
            Expr::Call(callee, args) if callee == walk => {
                calls += 1;
                let args = program.atoms(args);
                args[list] == Atom(Local::at(rest))
                    && args.iter().filter(|arg| arg.0.index() == rest).count() == 1
            }
            _ => true,
        });
        (subject == list
            && passes_rest
            && calls > 0
            && reads(step.body, rest) == calls
            && reads(step.body, list) == 0
            && reads(empty.body, list) == 0
            && !walk::calls(program, empty.body, walk))
        .then_some(Self { empty, step })
    }

    /// Builds the body of the walk from the end. At zero it runs the empty arm.
    /// At `succ(p)` it runs the arm that matches `drop(list, p)`.
    fn counted_down(&self, program: &mut Program, reading: &Reading) -> Option<Body> {
        let TypeShape::Natural {
            empty: zero,
            push: succ,
            ..
        } = type_shape(program, reading.count)
        else {
            return None;
        };
        let arity = program.params(reading.walk).len();
        // `arity` is the position, `arity + 1` its predecessor and `arity + 2`
        // the suffix of the list from there.
        let mut scope = Scope::at(arity + 2);
        let dropped = program
            .terms
            .store_atoms([param(reading.list), param(arity + 1)].into_iter());
        let suffix = copy::push(program, &mut scope, Expr::Call(reading.drop, dropped));
        let taken = self.taken(program, reading, arity);
        let taken = copy::push(program, &mut scope, Expr::Match(suffix, taken));
        let past = copy::close(program, scope, taken);
        let empty = self.empty_at(program, arity, arity + 1);
        let counted = by_tag(program, [(zero, empty), (succ, past)]);
        let tail = program.terms.push(Expr::Match(param(arity), counted));
        Some(program.terms.store_body(&[], tail))
    }

    /// Copies both arms for the match on the suffix, whose fields start at
    /// `arity + 3`. A recursive call becomes a call of the walk from the end at
    /// the predecessor.
    fn taken(&self, program: &mut Program, reading: &Reading, arity: usize) -> super::Range {
        let &Reading {
            list,
            from_end,
            walk,
            ..
        } = reading;
        let fields = program.fields(self.step.ctor).len();
        let locals = (0..arity).chain((0..fields).map(|field| arity + 3 + field));
        let locals = locals.map(param).collect();
        let mut again = |program: &mut Program, _: &mut Scope, _: ExprId, expr: Expr| match expr {
            Expr::Call(callee, args) if callee == walk => {
                let mut args = program.atoms(args).to_vec();
                args[list] = param(list);
                args.push(param(arity + 1));
                Expr::Call(from_end, program.terms.store_atoms(args.into_iter()))
            }
            _ => expr,
        };
        let step = copy::body(
            program,
            self.step.body,
            locals,
            arity + 3 + fields,
            Some(&mut again),
        );
        let empty = self.empty_at(program, arity, arity + 3);
        by_tag(program, [(self.empty.ctor, empty), (self.step.ctor, step)])
    }

    /// Copies the empty arm to a place where the next free local is `level`.
    fn empty_at(&self, program: &mut Program, arity: usize, level: usize) -> Body {
        let params = (0..arity).map(param).collect();
        copy::body(program, self.empty.body, params, level, None)
    }
}
