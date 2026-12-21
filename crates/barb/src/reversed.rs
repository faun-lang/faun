//! A list built backwards and reversed where it is finished, built forwards.
//!
//! A walk carrying an accumulator puts each element in front of it, the
//! only end a linked list grows at, and reverses it where it stops:
//!
//! ```text
//! f(.., acc) = f(.., [x, *acc])        f(.., acc) = f(.., acc ++ [x])
//! f(.., acc) = reverse(acc)            f(.., acc) = acc
//! ```
//!
//! A sequence is a buffer, which grows at its end, so the walk appends and
//! reverses nothing. Started from an empty accumulator it returns the same
//! list, and every caller must start it so. Enter through [`unreversed`].

mod bounded;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::facts::Recognised;
use super::scoped::{self, Callers, Origin, is_empty};
use super::sequence::SequenceConstructors;
use super::terms::TermArena;
use super::{Atom, Body, Expr, ExprId, FnId, Program, SequenceOperation};

/// Rewrite every walk that pushes onto an accumulator it only ever returns
/// reversed to append to it, where every caller starts it empty.
pub(crate) fn unreversed(program: &mut Program) {
    let recognised = program.recognised().clone();
    let callers = Callers::of(program);
    let walks: Vec<Walk> = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id) && callers.calls_itself(id))
        // Each accumulator can only feed its own parameter. Their
        // pushes and reversals are disjoint even within one branch.
        .flat_map(|id| (0..program.params(id).len()).map(move |at| (id, at)))
        .filter_map(|(id, at)| Walk::of(program, &recognised, &callers, id, at))
        .collect();
    for walk in walks {
        if let Some(caller) = callers.outside(walk.id)
            && bounded::fuse(program, caller, &walk)
        {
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

/// A walk built forwards for one caller, which copies its body: what
/// [`Forwards::written`] has in place of each expression copied.
pub(super) struct Forwards(Vec<(Walk, FnId)>);

impl Forwards {
    /// What `walk` changes to append to each accumulator `starts_empty`
    /// names, a parameter the caller passes an empty list. Every caller of
    /// [`unreversed`]'s walks starts them so; here only this one need.
    ///
    /// The caller edits its copy by the identity of each expression, so a
    /// change is kept only where its expression stands once in the body.
    pub(super) fn of(
        program: &mut Program,
        recognised: &Recognised,
        walk: FnId,
        starts_empty: &dyn Fn(usize) -> bool,
    ) -> Self {
        let Some(body) = program.function(walk).body() else {
            return Self(Vec::new());
        };
        if recognised.is_recognised(walk) {
            return Self(Vec::new());
        }
        let walks: Vec<Walk> = (0..program.params(walk).len())
            .filter(|&at| starts_empty(at))
            .filter_map(|at| Walk::read(program, recognised, walk, at))
            .filter(|found| {
                let stands = |id: &ExprId| found.changes.contains_key(id);
                super::walk::within(program, body).filter(stands).count() == found.changes.len()
            })
            .collect();
        let appended = walks.into_iter().filter_map(|found| {
            let append = append(program, recognised, &found)?;
            Some((found, append))
        });
        Self(appended.collect())
    }

    /// `expr`, the copy of the walk's expression `id`, as the walk built
    /// forwards has it.
    pub(super) fn written(&self, program: &mut Program, id: ExprId, expr: Expr) -> Expr {
        let changed = self.0.iter().find_map(|(walk, append)| {
            let change = walk.changes.get(&id)?;
            Some(change.written(&mut program.terms, *append, expr))
        });
        changed.unwrap_or(expr)
    }
}

/// The definition putting one element after a list of the walk's type:
/// found among those recognized, or written.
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

/// What the rewritten walk has in place of one expression of the original.
enum Change {
    /// A push onto the accumulator is an append to it: `element` is which
    /// field of the push the element is.
    Append { element: usize },
    /// The accumulator reversed is the accumulator.
    Built,
}

impl Change {
    /// What stands in place of `expr`, the changed expression or a copy of
    /// it, appending by `append`.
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

/// A walk this rewrites: which parameter is the accumulator, and what
/// changes in its body.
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

    /// The walk, were its accumulator started empty: what its body alone
    /// decides.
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

/// The last expression of `body` and of every arm inside it: what each
/// returns to its function's caller or to a binding.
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

/// How an expression reads the accumulator.
enum Reading {
    Unread,
    /// In a way that reads the same of the list built forwards.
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
    /// A push among these leaves the walk still backwards, where no
    /// origin shows it was pushed.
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

    /// Whether `atom` is the accumulator, or it with an element pushed.
    fn is_built(&self, atom: Atom, origins: &[Origin]) -> bool {
        atom.0.index() == self.accumulator
            || matches!(origins[atom.0.index()], Origin::Binding(wrote)
                if self.pushed_element(wrote).is_some())
    }

    /// Which field of `expr` is the element, where it pushes one onto the
    /// accumulator.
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

    /// How a call of the walk itself with `args` reads the accumulator: any
    /// list passed on but it would have to be reversed first.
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
                // A definition written since recognition has no entry.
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
