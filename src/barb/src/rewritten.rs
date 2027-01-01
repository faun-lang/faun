//! Write over the latest version of a list, so that the one before it isn't needed.
//!
//! ```text
//! cleared = replace(list, index, [])      cleared = replace(list, index, [])
//! match found                             match found
//!   a => use(cleared)                =>     a => use(cleared)
//!   b => replace(list, index, value)        b => replace(cleared, index, value)
//! ```
//!
//! On the left, `list` is used again after the first write, so that write has to
//! copy the whole list. On the right, both can write in place. `normalize` turns the
//! right side into the left, which is better only if nothing else needs `cleared`.
//! This runs once `cleanup` has moved each write into the arm that uses it, so a
//! write that is still in scope is needed by another arm.

use super::{Atom, Body, Expr, ExprId, FnId, Program, Scope, SequenceOperation, copy, scoped};

pub(crate) fn rewritten(program: &mut Program) {
    let recognised = program.recognised();
    program.rewrite_bodies(recognised.remaining(program), |program, id, body| {
        let replaces = |called| recognised.sequence(called) == Some(SequenceOperation::Replace);
        let mut found = false;
        scoped::visit(
            program,
            body,
            &mut scoped::parameters(program, id),
            &mut |expr, origins| {
                let Some(write) = Write::of(program, &replaces, expr, |atom| atom) else {
                    return;
                };
                found |= origins
                    .iter()
                    .filter_map(|origin| origin.binding())
                    .filter_map(|wrote| Write::of(program, &replaces, wrote, |atom| atom))
                    .any(|before| before.same_place(&write));
            },
        );
        found.then(|| {
            let arity = program.params(id).len();
            let mut writing = Writing {
                program,
                replaces: &replaces,
                before: Vec::new(),
            };
            let mut locals = (0..arity).map(Atom::at).collect();
            writing.body(body, &mut locals, arity)
        })
    });
}

/// A call that writes an element of a list.
#[derive(Clone, Copy)]
struct Write {
    replace: FnId,
    list: Atom,
    index: Atom,
    value: Atom,
}

impl Write {
    fn of(
        program: &Program,
        replaces: &dyn Fn(FnId) -> bool,
        id: ExprId,
        local: impl Fn(Atom) -> Atom,
    ) -> Option<Self> {
        let Expr::Call(replace, args) = program.expr(id) else {
            return None;
        };
        let &[list, index, value] = program.atoms(args) else {
            return None;
        };
        replaces(replace).then(|| Self {
            replace,
            list: local(list),
            index: local(index),
            value: local(value),
        })
    }

    fn same_place(&self, other: &Self) -> bool {
        (self.replace, self.list, self.index) == (other.replace, other.list, other.index)
    }
}

struct Writing<'a> {
    program: &'a mut Program,
    replaces: &'a dyn Fn(FnId) -> bool,
    /// The writes in scope, and the list that each returned.
    before: Vec<(Write, Atom)>,
}

impl Writing<'_> {
    fn body(&mut self, body: Body, locals: &mut Vec<Atom>, level: usize) -> Body {
        let outer = self.before.len();
        let mut scope = Scope::at(level);
        for binding in self.program.bindings(body.bindings).to_vec() {
            let value = self.expr(binding, locals, &mut scope);
            locals.push(value);
        }
        let result = self.expr(body.tail, locals, &mut scope);
        self.before.truncate(outer);
        scope.close(self.program, result)
    }

    fn expr(&mut self, id: ExprId, locals: &mut Vec<Atom>, scope: &mut Scope) -> Atom {
        let outer = self.program.terms.write_at(self.program.terms.place(id));
        let written = Write::of(self.program, self.replaces, id, |atom| {
            locals[atom.0.index()]
        });
        let local = match (self.program.expr(id), written) {
            (Expr::Match(on, arms), _) => {
                let level = scope.level();
                let mut copied = self.program.arms(arms).to_vec();
                for arm in &mut copied {
                    let fields = self.program.fields(arm.ctor).len();
                    arm.body = copy::within_arm(locals, level, fields, |locals| {
                        self.body(arm.body, locals, level + fields)
                    });
                }
                let arms = self.program.terms.store_arms(&copied);
                scope.push(self.program, Expr::Match(locals[on.0.index()], arms))
            }
            (_, Some(write)) => {
                let mut latest = self.before.iter().rev();
                let list = latest
                    .find(|(before, _)| before.same_place(&write))
                    .map_or(write.list, |&(_, list)| list);
                let args = [list, write.index, write.value];
                let local = scope.call(self.program, write.replace, args);
                self.before.push((write, local));
                local
            }
            _ => copy::expr(self.program, id, locals, scope, None),
        };
        self.program.terms.resume(outer);
        local
    }
}
