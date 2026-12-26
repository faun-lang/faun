//! Values of any type as numbers, for a test to tell states apart.

use rustc_hash::FxHashMap as HashMap;

use super::{constructors, has_no_values, only, provided, stored};
use crate::copy::{self, Scope};
use crate::{Arm, Atom, Body, CtorId, Expr, FnId, Program, TypeId};
use crate::{TypeShape, type_shape};

/// The value, in the function that writes its key.
fn value() -> Atom {
    Atom::at(0)
}

/// The numbers that follow the value's own.
fn rest() -> Atom {
    Atom::at(1)
}

struct Keys {
    /// The function for each type, and the types whose function has no body yet.
    known: HashMap<TypeId, FnId>,
    unwritten: Vec<TypeId>,
    /// The type of a chain of numbers, and its constructor that has one.
    chain: TypeId,
    link: CtorId,
    number: TypeId,
}

/// Writes `key_of(value, rest)`, which puts before `rest` the place of the value's
/// constructor, where it has others, and then its fields.
pub(super) fn define(program: &mut Program) {
    let known: HashMap<TypeId, FnId> = provided(program, "key_of")
        .into_iter()
        .map(|id| (program.params(id)[0], id))
        .collect();
    let mut unwritten: Vec<TypeId> = known.keys().copied().collect();
    unwritten.sort_unstable();
    let Some(chain) = unwritten
        .first()
        .map(|ty| program.function(known[ty]).result)
    else {
        return;
    };
    let link = constructors(program, chain)
        .find(|&ctor| program.fields(ctor).len() == 2)
        .expect("a chain has a link");
    let mut keys = Keys {
        known,
        unwritten,
        chain,
        link,
        number: program.fields(link)[0],
    };
    while let Some(ty) = keys.unwritten.pop() {
        let body = keys.body(program, ty);
        program.replace_body(keys.known[&ty], body);
    }
}

impl Keys {
    fn body(&mut self, program: &mut Program, ty: TypeId) -> Body {
        if matches!(type_shape(program, ty), TypeShape::Natural { .. }) {
            assert!(ty == self.number, "one type of numbers");
            let args = stored(program, &[value(), rest()]);
            return only(program, Expr::Con(self.link, args));
        }
        // The error of what cannot fail has no value, so nothing calls this.
        if has_no_values(program, ty) {
            return only(program, Expr::Atom(rest()));
        }
        let ctors: Vec<CtorId> = constructors(program, ty).collect();
        let is_choice = ctors.len() > 1;
        let mut arms = Vec::new();
        for (tag, ctor) in (0..).zip(ctors) {
            let body = self.fields(program, ctor, is_choice.then_some(tag));
            arms.push(Arm { ctor, body });
        }
        let arms = program.terms.store_arms(&arms);
        only(program, Expr::Match(value(), arms))
    }

    /// The tag, where there is one, and each field before what follows.
    fn fields(&mut self, program: &mut Program, ctor: CtorId, tag: Option<u64>) -> Body {
        let fields = program.fields(ctor).to_vec();
        let mut scope = Scope::at(2 + fields.len());
        let mut key = rest();
        for (at, &field) in fields.iter().enumerate().rev() {
            let callee = self.of(program, field);
            let args = stored(program, &[Atom::at(2 + at), key]);
            key = copy::push(program, &mut scope, Expr::Call(callee, args));
        }
        if let Some(tag) = tag {
            let tag = program.intern_number(self.number, tag).expect("a number");
            let tag = copy::push(program, &mut scope, Expr::Static(tag));
            let args = stored(program, &[tag, key]);
            key = copy::push(program, &mut scope, Expr::Con(self.link, args));
        }
        copy::close(program, scope, key)
    }

    /// The function that writes the key of a type.
    fn of(&mut self, program: &mut Program, ty: TypeId) -> FnId {
        if let Some(&id) = self.known.get(&ty) {
            return id;
        }
        let name = format!("key of {}", program.name(program.type_(ty).name));
        let id = program.declare(&name, &[ty, self.chain], self.chain);
        self.known.insert(ty, id);
        self.unwritten.push(ty);
        id
    }
}
