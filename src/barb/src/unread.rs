//! Parameters nothing reads, no longer worked out.
//!
//! A definition calling itself may hand on a parameter that nothing else
//! reads: a walk over a range fused with a fold keeps the index it counts,
//! though the step it folds with ignores it, and works out the next one at
//! every step for the call that hands it on.
//!
//! ```text
//! f(i, n, acc) = match n { Zero -> acc; Succ(m) -> i' = i + 1; f(i', m, step(acc)) }
//! ```
//!
//! A parameter is read where its value reaches the answer, a match, a call
//! with an effect, or a parameter of another definition that is read;
//! handing it to a parameter nothing reads, or working out from it a value
//! that only goes there, is not reading it. Every parameter of a definition
//! without a body, of a recognized one, and of the entry is read. The rest
//! start unread, and a definition's are read once its body reads them, until
//! nothing more is: a parameter only handed round to itself stays unread.
//!
//! A call handing a value to a parameter nothing reads hands it the caller's
//! own parameter of that type in its place, which is the same one where a
//! definition calls itself:
//!
//! ```text
//! f(i, n, acc) = match n { Zero -> acc; Succ(m) -> f(i, m, step(acc)) }
//! ```
//!
//! This also removes a known value that the definition only passed on. Cleanup
//! removes other work that was only used there. Lowering omits a parameter that
//! is never read.
//! Signatures stay as they were, so no caller changes otherwise. Whatever a
//! parameter nothing reads is handed is pure work nothing needs, which a pass
//! may leave out even where it would not have come back.

use super::inert::Inert;
use super::pure::Pure;
use super::{Atom, Body, Expr, ExprId, FnId, Program};
use super::{
    Scope,
    copy::{self, UNREAD},
};

/// Hand each parameter nothing reads its caller's own in place of the value
/// evaluated for it.
pub(crate) fn unread(program: &mut Program) {
    let (read, pure) = read(program);
    let known = program.recognised();
    program.rewrite_bodies(program.function_ids(), |program, id, body| {
        let edited = replace(program, &read, id, body);
        // Dropping the index update can expose a fixed increment. Prove it
        // on the edited step while we still have its purity information.
        if !known.is_recognised(id)
            && let Some(sum) =
                super::partial::sum(program, &known, &pure, id, edited.unwrap_or(body))
        {
            return Some(sum);
        }
        edited
    });
}

fn replace(program: &mut Program, read: &[Vec<bool>], id: FnId, body: Body) -> Option<Body> {
    if !super::walk::within(program, body).any(|expr| replaces(program, read, id, expr)) {
        return None;
    }
    let params = program.params(id).len();
    let locals = (0..params).map(Atom::at).collect();
    let mut edit = |program: &mut Program, _: &mut Scope, _: ExprId, expr: Expr| match expr {
        Expr::Call(callee, args) => {
            let rewritten = rewrite_arguments(program, read, id, callee, program.atoms(args));
            Expr::Call(callee, program.terms.store_atoms(rewritten))
        }
        other => other,
    };
    let body = copy::body(program, body, locals, params, Some(&mut edit));
    Some(without_unread_values(program, id, body))
}

/// Returns `body` without the values at its start that nothing reads. Later
/// passes recognize a walk by the match at the start of its body.
fn without_unread_values(program: &mut Program, id: FnId, body: Body) -> Body {
    let arity = program.params(id).len();
    let bindings = program.bindings(body.bindings).to_vec();
    let reads = super::walk::live_reads(program, body, arity);
    let unread = |at: usize| {
        reads[at] == 0 && matches!(program.expr(bindings[at]), Expr::Static(_) | Expr::Con(..))
    };
    let kept: Vec<_> = (0..bindings.len()).map(|at| !unread(at)).collect();
    let mut scope = Scope::at(arity);
    let mut locals: Vec<_> = (0..arity).map(Atom::at).collect();
    for (binding, kept) in bindings.into_iter().zip(kept) {
        locals.push(if kept {
            copy::expr(program, binding, &locals, &mut scope, None)
        } else {
            UNREAD
        });
    }
    let result = copy::expr(program, body.tail, &locals, &mut scope, None);
    scope.close(program, result)
}

/// What a call from `within` hands `callee` in place of `args`.
fn rewrite_arguments(
    program: &Program,
    read: &[Vec<bool>],
    within: FnId,
    callee: FnId,
    args: &[Atom],
) -> Vec<Atom> {
    args.iter()
        .enumerate()
        .map(|(at, &atom)| replacement(program, read, within, callee, at).unwrap_or(atom))
        .collect()
}

/// Whether `expr`, in `within`'s body, is a call handing a parameter nothing
/// reads something other than what it would be passed in its place.
fn replaces(program: &Program, read: &[Vec<bool>], within: FnId, expr: ExprId) -> bool {
    let Expr::Call(callee, args) = program.expr(expr) else {
        return false;
    };
    program.atoms(args).iter().enumerate().any(|(at, &atom)| {
        replacement(program, read, within, callee, at).is_some_and(|by| by != atom)
    })
}

/// What a call from `within` hands `callee`'s parameter `at` where nothing
/// reads it: the caller's parameter in the same place where it calls itself,
/// and otherwise its first of that type, if it has one.
fn replacement(
    program: &Program,
    read: &[Vec<bool>],
    within: FnId,
    callee: FnId,
    at: usize,
) -> Option<Atom> {
    if read[callee.index()][at] {
        return None;
    }
    if callee == within {
        return Some(Atom::at(at));
    }
    let ty = program.params(callee)[at];
    program
        .params(within)
        .iter()
        .position(|&own| own == ty)
        .map(Atom::at)
}

/// Which parameters of each definition are read, by definition.
fn read(program: &Program) -> (Vec<Vec<bool>>, Pure) {
    let known = program.recognised();
    let entry = program.entry();
    let mut reader = Reader {
        program,
        inert: Inert::of(program),
        read: program
            .functions()
            .iter()
            .enumerate()
            .map(|(at, function)| {
                let id = FnId::at(at);
                let given = function.body().is_none() || known.is_recognised(id) || id == entry;
                vec![given; program.params(id).len()]
            })
            .collect(),
    };
    loop {
        let mut changed = false;
        for at in 0..program.functions().len() {
            if reader.read[at].iter().all(|&read| read) {
                continue;
            }
            let Some(body) = program.function(FnId::at(at)).body() else {
                continue;
            };
            let mut locals = vec![false; reader.read[at].len()];
            reader.body(body, ResultUse::Required, &mut locals);
            for (read, found) in reader.read[at].iter_mut().zip(locals) {
                if found && !*read {
                    *read = true;
                    changed = true;
                }
            }
        }
        if !changed {
            return (reader.read, reader.inert.into_pure());
        }
    }
}

struct Reader<'a> {
    program: &'a Program,
    inert: Inert<'a>,
    /// Indexed by definition, then parameter: whether it is read so far.
    read: Vec<Vec<bool>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ResultUse {
    Required,
    Discarded,
}

impl Reader<'_> {
    /// Mark the locals in scope, `locals`, that `body` reads, where its
    /// result use is known.
    fn body(&mut self, body: Body, use_result: ResultUse, locals: &mut Vec<bool>) {
        let base = locals.len();
        let bindings = self.program.bindings(body.bindings);
        locals.resize(base + bindings.len(), false);
        self.expr(body.tail, use_result, locals);
        for &id in bindings.iter().rev() {
            let use_result = if locals.pop().expect("one local per binding") {
                ResultUse::Required
            } else {
                ResultUse::Discarded
            };
            self.expr(id, use_result, locals);
        }
    }

    fn expr(&mut self, id: ExprId, use_result: ResultUse, locals: &mut Vec<bool>) {
        let program = self.program;
        match program.expr(id) {
            Expr::Atom(atom) => {
                if use_result == ResultUse::Required {
                    locals[atom.0.index()] = true;
                }
            }
            Expr::Static(_) => {}
            Expr::Con(_, fields) => {
                if use_result == ResultUse::Required {
                    for atom in program.atoms(fields) {
                        locals[atom.0.index()] = true;
                    }
                }
            }
            Expr::Call(callee, args) => {
                if use_result == ResultUse::Required || !self.inert.is_pure(callee) {
                    for (atom, &read) in program.atoms(args).iter().zip(&self.read[callee.index()])
                    {
                        if read {
                            locals[atom.0.index()] = true;
                        }
                    }
                }
            }
            Expr::Match(on, arms) => {
                if use_result == ResultUse::Required || !self.inert.is(id) {
                    locals[on.0.index()] = true;
                    for arm in program.arms(arms) {
                        let fields = program.fields(arm.ctor).len();
                        let scope = locals.len();
                        locals.resize(scope + fields, false);
                        self.body(arm.body, use_result, locals);
                        locals.truncate(scope);
                    }
                }
            }
        }
    }
}
