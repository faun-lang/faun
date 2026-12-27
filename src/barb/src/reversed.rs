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

use super::recognised::Recognised;
use super::scoped::{self, Origin, is_empty};
use super::sequence::{APPEND, SequenceConstructors, find_or_write, sequence};
use super::terms::TermArena;
use super::{Atom, Expr, ExprId, FnId, Program, SequenceOperation};

/// Rewrites every walk whose accumulator starts empty and is only returned
/// reversed, so that it appends to the accumulator.
pub(crate) fn unreversed(program: &mut Program) {
    let recognised = program.recognised();
    let graph = program.graph();
    let walks: Vec<Walk> = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id) && graph.calls_itself(id))
        // A walk can have several accumulators. Each is only passed on as
        // itself, so their pushes and reversals are different expressions even
        // in one arm.
        .flat_map(|id| (0..program.params(id).len()).map(move |at| (id, at)))
        .filter_map(|(id, at)| Walk::read(program, &recognised, id, at))
        .filter(|walk| graph.always_empty(program, &recognised, walk.id, walk.accumulator))
        .collect();
    let mut rewritten = HashSet::default();
    for walk in walks {
        // The walk describes the old body of its definition, so it can't be
        // used once that is rewritten.
        if rewritten.contains(&walk.id) {
            continue;
        }
        let outside: Vec<_> = graph.outside(walk.id).collect();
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
    } = sequence(program, list)?;
    let element = program.fields(push)[1 - recursive];
    Some(find_or_write(
        program,
        recognised,
        &APPEND,
        &[list, element],
    ))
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
                Expr::Call(append, terms.store_atoms(args))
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
        let shape = sequence(program, params[accumulator])?;
        let mut changes = HashMap::default();
        let reader = Reader {
            program,
            recognised,
            id,
            accumulator,
            shape,
        };
        let holds = scoped::all(
            program,
            body,
            &mut scoped::parameters(program, id),
            &mut |expr, origins, result| reader.read(expr, origins, result, &mut changes),
        );
        let has = |wanted: fn(&Change) -> bool| changes.values().any(wanted);
        (holds
            && has(|change| matches!(change, Change::Append { .. }))
            && has(|change| matches!(change, Change::Built)))
        .then_some(Self {
            id,
            accumulator,
            changes,
        })
    }
}

struct Reader<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    id: FnId,
    accumulator: usize,
    shape: SequenceConstructors,
}

impl Reader<'_> {
    /// Returns whether `atom` is the accumulator, with or without a new
    /// element.
    fn is_built(&self, atom: Atom, origins: &[Origin]) -> bool {
        atom.0.index() == self.accumulator
            || matches!(origins[atom.0.index()], Origin::Binding(wrote)
                if self.pushed_element(wrote).is_some())
    }

    /// If `expr` pushes an element onto the accumulator, returns that element.
    fn pushed_element(&self, expr: ExprId) -> Option<Atom> {
        let (ctor, fields) = self.program.expr(expr).construction()?;
        let recursive = self.shape.recursive;
        let fields = self.program.atoms(fields);
        (ctor == self.shape.push
            && fields[recursive].0.index() == self.accumulator
            && fields[1 - recursive].0.index() != self.accumulator)
            .then(|| fields[1 - recursive])
    }

    /// A recursive call may pass the accumulator on or pass an empty list.
    /// Any other list would first have to be reversed.
    fn read(
        &self,
        expr: ExprId,
        origins: &[Origin],
        result: bool,
        changes: &mut HashMap<ExprId, Change>,
    ) -> bool {
        let built = |atom| self.is_built(atom, origins);
        if let Some(pushed) = self.pushed_element(expr) {
            // A push returned from an arm could escape through a match binding.
            if result || built(pushed) {
                return false;
            }
            changes.insert(
                expr,
                Change::Append {
                    element: 1 - self.shape.recursive,
                },
            );
            return true;
        }
        if let Expr::Call(callee, args) = self.program.expr(expr)
            && callee == self.id
        {
            let args = self.program.atoms(args);
            let passed = args[self.accumulator];
            return (built(passed) || is_empty(self.program, origins, passed))
                && args
                    .iter()
                    .enumerate()
                    .all(|(at, &atom)| at == self.accumulator || !built(atom));
        }
        if !super::walk::operands(self.program, expr).any(built) {
            return true;
        }
        match self.program.expr(expr) {
            Expr::Call(callee, args)
                if self.recognised.sequence(callee) == Some(SequenceOperation::ReverseOnto)
                    && matches!(self.program.atoms(args), &[_, onto] if is_empty(self.program, origins, onto)) =>
            {
                changes.insert(expr, Change::Built);
                true
            }
            Expr::Match(_, arms) => !scoped::reads_field(self.program, arms, origins.len()),
            _ => false,
        }
    }
}
