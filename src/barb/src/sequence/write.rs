//! Writes the function of a [`Definition`].

use super::super::recognised::{Meaning, Recognised};
use super::super::{Atom, Builder, FnId, Local, Program, SequenceOperation, TypeId};
use super::definition::{Definition, Term};
use super::{APPEND, Count, Scope, Types};

/// The program's function for a list operation with parameters of these types. If
/// `recognised` has none, one is written, along with any helper that it needs.
pub(in super::super) fn find_or_write(
    program: &mut Program,
    recognised: &Recognised,
    definition: &Definition,
    params: &[TypeId],
) -> FnId {
    let types = Types::over(program, params).expect("a list operation takes a list first");
    types.find_or_write(program, recognised, definition)
}

/// The program's function for the length of a list, or a new one.
pub(in super::super) fn find_or_write_length(
    program: &mut Program,
    recognised: &Recognised,
    list: TypeId,
    count: TypeId,
) -> FnId {
    let known = recognised
        .over(
            program,
            Meaning::Sequence(SequenceOperation::Length),
            &[list],
        )
        .find(|&id| program.function(id).result == count);
    known.unwrap_or_else(|| write_length(program, list, count))
}

fn write_length(program: &mut Program, list: TypeId, count: TypeId) -> FnId {
    let types = Types::over(program, &[list, count]).expect("only a list has a length");
    let Count { zero, succ, .. } = types.count.expect("a length is a natural number");
    let length = program.declare("length", &[list], count);
    program.define(length, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == types.list.empty {
                return b.con(zero, &[]);
            }
            let rest = b.call(length, &[fields[types.list.recursive]]);
            b.con(succ, &[rest])
        })
    });
    length
}

/// Write an `append` for each type of list that has a `prepend` but no `append`.
pub(in super::super) fn write_appends(program: &mut Program) {
    let recognised = program.recognised();
    for (join, meaning) in recognised.iter() {
        if meaning != Meaning::Sequence(SequenceOperation::Prepend) {
            continue;
        }
        let list = program.params(join)[0];
        let first = recognised.sequence_over(program, SequenceOperation::Prepend, &[list, list]);
        if first == Some(join) {
            let element = Types::over(program, &[list])
                .expect("a prepend is over lists")
                .element;
            find_or_write(program, &recognised, &APPEND, &[list, element]);
        }
    }
}

impl Types {
    fn find_or_write(
        self,
        program: &mut Program,
        recognised: &Recognised,
        definition: &Definition,
    ) -> FnId {
        let params: Vec<_> = (self.params(definition))
            .map(|ty| ty.expect("the operation is given a count"))
            .collect();
        let known = (definition.operation)
            .and_then(|operation| recognised.sequence_over(program, operation, &params));
        if let Some(known) = known {
            return known;
        }
        let helper =
            (definition.helper).map(|helper| self.find_or_write(program, recognised, helper));
        let id = program.declare(definition.name, &params, self.list_type);
        let writer = Writer {
            types: self,
            id,
            helper,
        };
        program.define(id, |b, params| {
            writer.term(b, &definition.body, Scope::of(params.len()))
        });
        id
    }
}

struct Writer {
    types: Types,
    id: FnId,
    helper: Option<FnId>,
}

impl Writer {
    fn term(&self, b: &mut Builder, term: &Term, scope: Scope) -> Atom {
        let list = self.types.list;
        match term {
            Term::Parameter(_) | Term::Element | Term::Rest | Term::Fewer => (scope
                .local(list, term))
            .expect("a definition reads a cell or a count where it has matched one"),
            Term::Empty => b.con(list.empty, &[]),
            Term::Push(element, rest) => {
                let mut fields = [element, rest].map(|term| self.term(b, term, scope));
                if list.recursive == 0 {
                    fields.reverse();
                }
                b.con(list.push, &fields)
            }
            Term::Again(args) => self.call(b, self.id, args, scope),
            Term::Helper(args) => {
                let helper = self
                    .helper
                    .expect("a definition that calls a helper has one");
                self.call(b, helper, args, scope)
            }
            Term::OnList { empty, push } => {
                b.match_(Atom(Local::at(0)), self.types.list_type, |b, ctor, _| {
                    if ctor == list.empty {
                        self.term(b, empty, scope.in_empty())
                    } else {
                        self.term(b, push, scope.in_push())
                    }
                })
            }
            Term::OnCount { zero, succ } => {
                let count = self.types.count.expect("the operation is given a count");
                b.match_(Atom(Local::at(1)), count.ty, |b, ctor, _| {
                    if ctor == count.zero {
                        self.term(b, zero, scope)
                    } else {
                        self.term(b, succ, scope.in_succ())
                    }
                })
            }
        }
    }

    fn call(&self, b: &mut Builder, callee: FnId, args: &[Term], scope: Scope) -> Atom {
        let args: Vec<_> = args.iter().map(|term| self.term(b, term, scope)).collect();
        b.call(callee, &args)
    }
}
