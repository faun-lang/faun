//! Builds a list front to back if the program builds it back to front and then
//! reverses it.
//!
//! A walk with an accumulator can only add elements to the front of a linked
//! list, so it reverses the list at the end:
//!
//! ```text
//! f(.., acc) = f(.., [x, *acc])     f(.., acc) = f(.., acc ++ [x])
//! f(.., acc) = reverse(acc)         f(.., acc) = acc
//! ```
//!
//! A list here is stored in a buffer that grows at its end, so the walk can
//! append and doesn't need to reverse. The result is only the same if the
//! accumulator starts empty, so every caller must pass an empty list.

mod bounded;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::facts::Recognised;
use super::scoped::{self, Callers, Origin, is_empty};
use super::sequence::SequenceConstructors;
use super::terms::TermArena;
use super::{Atom, Body, Expr, ExprId, FnId, Program, SequenceOperation};

/// Rewrites every walk whose accumulator starts empty and is only returned
/// reversed, so that it appends to the accumulator.
pub(crate) fn unreversed(program: &mut Program) {
    let recognised = program.recognised().clone();
    let callers = Callers::of(program);
    let walks: Vec<Walk> = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id) && callers.calls_itself(id))
        // A walk can have several accumulators. Each is only passed on as
        // itself, so their pushes and reversals are different expressions even
        // in one arm.
        .flat_map(|id| (0..program.params(id).len()).map(move |at| (id, at)))
        .filter_map(|(id, at)| Walk::of(program, &recognised, &callers, id, at))
        .collect();
    let mut rewritten = HashSet::default();
    for walk in walks {
        // The walk describes the old body of its definition, so it can't be
        // used once that is rewritten.
        if rewritten.contains(&walk.id) {
            continue;
        }
        let outside: Vec<_> = callers.outside(walk.id).collect();
        if bounded::fuse(program, &outside, &walk, &mut rewritten) {
            continue;
        }
        let Some(append) = append(program, &recognised, &walk) else {
            continue;
        };
        let body = program.function(walk.id).body().expect("a walk has a body");
        let written = program.terms.rewrite(body, &mut |terms, id| {
            let change = walk.changes.get(&id)?;
            Some(change.written(terms, append, terms.expr(id)))
        });
        program.replace_body(walk.id, written);
    }
}

/// Returns the append for the walk's type of list, and writes it if the program
/// has none.
fn append(program: &mut Program, recognised: &Recognised, walk: &Walk) -> Option<FnId> {
    let list = program.params(walk.id)[walk.accumulator];
    let SequenceConstructors {
        push, recursive, ..
    } = super::sequence::sequence(program, list)?;
    let element = program.fields(push)[1 - recursive];
    let found = recognised.sequence_over(program, SequenceOperation::Append, &[list, element]);
    found.or_else(|| {
        let joins = recognised.sequence_over(program, SequenceOperation::Prepend, &[list, list]);
        let prepend = joins.or_else(|| {
            let reverse =
                recognised.sequence_over(program, SequenceOperation::ReverseOnto, &[list, list])?;
            Some(super::sequence::write_prepend(program, list, reverse))
        })?;
        Some(super::sequence::write_append(
            program, list, element, prepend,
        ))
    })
}

/// The replacement for one expression of the walk.
enum Change {
    /// A push onto the accumulator becomes an append. `element` is the index of
    /// the push's field that has the element.
    Append { element: usize },
    /// The reversed accumulator becomes the accumulator.
    Built,
}

impl Change {
    /// Returns the replacement for `expr`, which may be a copy of the changed
    /// expression. `append` is the definition to call.
    fn written(&self, terms: &mut TermArena, append: FnId, expr: Expr) -> Expr {
        match (self, expr) {
            (Self::Append { element }, Expr::Con(_, fields)) => {
                let fields = terms.atoms(fields);
                let args = [fields[1 - element], fields[*element]];
                Expr::Call(append, terms.store_atoms(args.into_iter()))
            }
            (Self::Built, Expr::Call(_, args)) => Expr::Atom(terms.atoms(args)[0]),
            _ => unreachable!("changes were selected from this body"),
        }
    }
}

/// A walk to rewrite, with its accumulator and the changes to its body.
struct Walk {
    id: FnId,
    accumulator: usize,
    changes: HashMap<ExprId, Change>,
}

impl Walk {
    fn of(
        program: &Program,
        recognised: &Recognised,
        callers: &Callers,
        id: FnId,
        accumulator: usize,
    ) -> Option<Self> {
        Self::read(program, recognised, id, accumulator)
            .filter(|_| callers.always_empty(program, recognised, id, accumulator))
    }

    /// Returns the walk if its body allows the rewrite. The callers must still
    /// be checked.
    fn read(
        program: &Program,
        recognised: &Recognised,
        id: FnId,
        accumulator: usize,
    ) -> Option<Self> {
        let body = program.function(id).body()?;
        let params = program.params(id);
        let shape = super::sequence::sequence(program, params[accumulator])?;
        let mut yielded = HashSet::default();
        yields(program, body, &mut yielded);
        let mut reader = Reader {
            program,
            recognised,
            id,
            accumulator,
            shape,
            yielded,
            changes: HashMap::default(),
            holds: true,
        };
        scoped::visit(
            program,
            body,
            &mut scoped::parameters(program, id),
            &mut |expr, origins| reader.read(expr, origins),
        );
        let has = |wanted: fn(&Change) -> bool| reader.changes.values().any(wanted);
        (reader.holds
            && has(|change| matches!(change, Change::Append { .. }))
            && has(|change| matches!(change, Change::Built)))
        .then_some(Self {
            id,
            accumulator,
            changes: reader.changes,
        })
    }
}

/// Collects the last expression of `body` and of every arm inside it. These
/// become the result of the function or the value of a binding.
fn yields(program: &Program, body: Body, found: &mut HashSet<ExprId>) {
    found.insert(body.tail);
    for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
        if let Expr::Match(_, arms) = program.expr(expr) {
            for arm in program.arms(arms) {
                yields(program, arm.body, found);
            }
        }
    }
}

enum Reading {
    Unread,
    /// A read that gives the same result for the list built front to back.
    Kept,
    Changed(Change),
    Otherwise,
}

struct Reader<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    id: FnId,
    accumulator: usize,
    shape: SequenceConstructors,
    /// The results of the body and its arms. A push isn't allowed here. A local
    /// bound to a match could then hold the accumulator with a new element, and
    /// its origin wouldn't show that.
    yielded: HashSet<ExprId>,
    changes: HashMap<ExprId, Change>,
    holds: bool,
}

impl Reader<'_> {
    fn read(&mut self, expr: ExprId, origins: &[Origin]) {
        match self.reading(expr, origins) {
            Reading::Unread | Reading::Kept => {}
            Reading::Changed(change) => {
                self.changes.insert(expr, change);
            }
            Reading::Otherwise => self.holds = false,
        }
    }

    /// Returns whether `atom` is the accumulator, with or without a new
    /// element.
    fn is_built(&self, atom: Atom, origins: &[Origin]) -> bool {
        atom.0.index() == self.accumulator
            || matches!(origins[atom.0.index()], Origin::Binding(wrote)
                if self.pushed_element(wrote).is_some())
    }

    /// If `expr` pushes an element onto the accumulator, returns the index of
    /// the field that has the element.
    fn pushed_element(&self, expr: ExprId) -> Option<usize> {
        let Expr::Con(ctor, fields) = self.program.expr(expr) else {
            return None;
        };
        let recursive = self.shape.recursive;
        let fields = self.program.atoms(fields);
        (ctor == self.shape.push
            && fields[recursive].0.index() == self.accumulator
            && fields[1 - recursive].0.index() != self.accumulator)
            .then_some(1 - recursive)
    }

    /// Classifies how a recursive call with `args` reads the accumulator. The
    /// call may pass it on or pass an empty list. Any other list would first
    /// have to be reversed.
    fn passing(&self, args: &[Atom], origins: &[Origin]) -> Reading {
        let is_built = |atom: &Atom| self.is_built(*atom, origins);
        let passed = args[self.accumulator];
        let nowhere_else =
            args.iter().filter(|atom| is_built(atom)).count() == usize::from(is_built(&passed));
        if nowhere_else && (is_built(&passed) || is_empty(self.program, origins, passed)) {
            Reading::Kept
        } else {
            Reading::Otherwise
        }
    }

    fn reading(&self, expr: ExprId, origins: &[Origin]) -> Reading {
        let is_built = |atom: &Atom| self.is_built(*atom, origins);
        if let Some(element) = self.pushed_element(expr) {
            let pushed = self.program.atoms(match self.program.expr(expr) {
                Expr::Con(_, fields) => fields,
                _ => unreachable!("a push is a constructor"),
            })[element];
            return if is_built(&pushed) || self.yielded.contains(&expr) {
                Reading::Otherwise
            } else {
                Reading::Changed(Change::Append { element })
            };
        }
        let calls_itself =
            matches!(self.program.expr(expr), Expr::Call(callee, _) if callee == self.id);
        if !calls_itself && !super::walk::operands(self.program, expr).any(|atom| is_built(&atom)) {
            return Reading::Unread;
        }
        match self.program.expr(expr) {
            Expr::Call(_, args) if calls_itself => self.passing(self.program.atoms(args), origins),
            Expr::Call(callee, args) => {
                let reverses = self.recognised.sequences.get(callee.index())
                    == Some(&Some(SequenceOperation::ReverseOnto));
                match self.program.atoms(args) {
                    &[_, onto] if reverses && is_empty(self.program, origins, onto) => {
                        Reading::Changed(Change::Built)
                    }
                    _ => Reading::Otherwise,
                }
            }
            Expr::Match(_, arms) if !scoped::reads_field(self.program, arms, origins.len()) => {
                Reading::Kept
            }
            Expr::Match(..) | Expr::Atom(_) | Expr::Static(_) | Expr::Con(..) => Reading::Otherwise,
        }
    }
}
