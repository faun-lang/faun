//! Recognizes a function that is written like a [`Definition`].

use super::super::walk::{builds_value, split_arms, top_match};
use super::super::{Atom, Body, Expr, ExprId, FnId, Program};
use super::definition::{Definition, Term};
use super::{Scope, Types};

/// The definition of a list operation that `id` is written like.
///
/// The names of the function and its variables don't matter, and neither does the
/// order in which it computes values that don't depend on each other. It must not
/// call anything else, because that could have an effect.
pub(super) fn find(
    program: &Program,
    id: FnId,
    definitions: &'static [&'static Definition],
) -> Option<&'static Definition> {
    let types = Types::over(program, program.params(id))?;
    if program.function(id).result != types.list_type {
        return None;
    }
    (definitions.iter().copied()).find(|definition| computes(program, id, types, definition))
}

fn computes(program: &Program, id: FnId, types: Types, definition: &Definition) -> bool {
    let params = program.params(id);
    let Some(body) = program.function(id).body() else {
        return false;
    };
    let reader = Reader {
        program,
        id,
        types,
        helper: definition.helper,
    };
    let scope = Scope::of(params.len());
    types
        .params(definition)
        .eq(params.iter().map(|&ty| Some(ty)))
        && [Some(&definition.body), definition.alternative.as_ref()]
            .into_iter()
            .flatten()
            .any(|term| reader.body(term, body, scope))
}

struct Reader<'a> {
    program: &'a Program,
    id: FnId,
    types: Types,
    helper: Option<&'static Definition>,
}

impl Reader<'_> {
    fn body(&self, term: &Term, body: Body, scope: Scope) -> bool {
        let program = self.program;
        match term {
            Term::OnList { empty, push } => {
                let list = self.types.list;
                top_match(program, body)
                    .filter(|top| top.subject == 0)
                    .and_then(|top| split_arms(program, top.arms, list.empty, list.push))
                    .is_some_and(|[nil, cons]| {
                        self.body(empty, nil.body, scope.in_empty())
                            && self.body(push, cons.body, scope.in_push())
                    })
            }
            Term::OnCount { zero, succ } => {
                let Some(count) = self.types.count else {
                    return false;
                };
                top_match(program, body)
                    .filter(|top| top.subject == 1)
                    .and_then(|top| split_arms(program, top.arms, count.zero, count.succ))
                    .is_some_and(|[done, step]| {
                        self.body(zero, done.body, scope)
                            && self.body(succ, step.body, scope.in_succ())
                    })
            }
            _ => {
                let bindings = program.bindings(body.bindings);
                let mut values = Values {
                    reader: self,
                    scope,
                    bindings,
                    read: vec![false; bindings.len()],
                };
                values.expression(term, body.tail) && values.others_have_no_effect()
            }
        }
    }
}

/// The values that a body without a match computes.
struct Values<'a> {
    reader: &'a Reader<'a>,
    scope: Scope,
    bindings: &'a [ExprId],
    /// Which bindings the definition uses.
    read: Vec<bool>,
}

impl Values<'_> {
    fn others_have_no_effect(&self) -> bool {
        (self.bindings.iter().zip(&self.read))
            .all(|(&id, &read)| read || builds_value(self.reader.program, id))
    }

    fn atom(&mut self, term: &Term, Atom(local): Atom) -> bool {
        if let Some(at) = local.index().checked_sub(self.scope.locals) {
            self.read[at] = true;
            return self.expression(term, self.bindings[at]);
        }
        match term {
            Term::Empty => self.scope.list_is_empty && local.index() == 0,
            _ => self.scope.local(self.reader.types.list, term) == Some(Atom(local)),
        }
    }

    fn atoms(&mut self, terms: &[Term], atoms: &[Atom]) -> bool {
        terms.len() == atoms.len()
            && (terms.iter().zip(atoms)).all(|(term, &atom)| self.atom(term, atom))
    }

    fn expression(&mut self, term: &Term, id: ExprId) -> bool {
        let Reader {
            program,
            id: function,
            types,
            helper,
        } = *self.reader;
        match (term, program.expr(id)) {
            (_, Expr::Atom(atom)) => self.atom(term, atom),
            (Term::Empty, _) => program.constructor_of(id) == Some(types.list.empty),
            (Term::Push(element, rest), Expr::Con(ctor, fields)) => {
                let recursive = types.list.recursive;
                let fields = program.atoms(fields);
                ctor == types.list.push
                    && self.atom(element, fields[1 - recursive])
                    && self.atom(rest, fields[recursive])
            }
            (Term::Again(terms), Expr::Call(callee, args)) => {
                callee == function && self.atoms(terms, program.atoms(args))
            }
            (Term::Helper(terms), Expr::Call(callee, args)) => {
                self.atoms(terms, program.atoms(args))
                    && helper.is_some_and(|helper| computes(program, callee, types, helper))
            }
            _ => false,
        }
    }
}
