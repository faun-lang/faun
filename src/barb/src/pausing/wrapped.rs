//! One type for the results of tasks that differ.

use super::{constructors, only, provided, stored};
use crate::constructor;
use crate::{Arm, Atom, Body, CtorId, Expr, FnId, Program, TypeId};

/// Makes the type that `wrap` returns the sum of every type that is wrapped, and writes
/// `wrap` and `unwrap` of each.
pub(super) fn define(program: &mut Program) {
    let wraps = provided(program, "wrap");
    let unwraps = provided(program, "unwrap");
    let Some(wrapped) = wraps
        .first()
        .map(|&id| program.function(id).result)
        .or_else(|| unwraps.first().map(|&id| program.params(id)[0]))
    else {
        return;
    };
    let mut kept: Vec<TypeId> = Vec::new();
    let passed = wraps.iter().map(|&id| program.params(id)[0]);
    let returned = unwraps.iter().map(|&id| program.function(id).result);
    for ty in passed.chain(returned) {
        if !kept.contains(&ty) {
            kept.push(ty);
        }
    }
    sum_of(program, wrapped, &kept);
    let of = |program: &Program, ty: TypeId| {
        let at = kept.iter().position(|&each| each == ty).expect("kept");
        program.ctor_at(wrapped, u32::try_from(at).expect("few"))
    };
    for id in wraps {
        let ctor = of(program, program.params(id)[0]);
        let args = stored(program, &[Atom::at(0)]);
        let body = only(program, Expr::Con(ctor, args));
        program.replace_body(id, body);
    }
    for id in unwraps {
        let wanted = of(program, program.function(id).result);
        let body = unwrapping(program, id, wrapped, wanted);
        program.replace_body(id, body);
    }
}

/// The value of the constructor that `unwrap` is for, which is the only one it is passed.
fn unwrapping(program: &mut Program, unwrap: FnId, wrapped: TypeId, wanted: CtorId) -> Body {
    let ctors: Vec<_> = constructors(program, wrapped).collect();
    let mut arms = Vec::new();
    for ctor in ctors {
        // A task that never returns has nothing to unwrap.
        let has_value = !super::has_no_values(program, program.fields(ctor)[0]);
        let result = if ctor == wanted && has_value {
            Expr::Atom(Atom::at(1))
        } else {
            Expr::Call(unwrap, stored(program, &[Atom::at(0)]))
        };
        let body = only(program, result);
        arms.push(Arm { ctor, body });
    }
    let arms = program.terms.store_arms(&arms);
    only(program, Expr::Match(Atom::at(0), arms))
}

/// Gives the type a constructor around each of `kept`.
fn sum_of(program: &mut Program, wrapped: TypeId, kept: &[TypeId]) {
    let names: Vec<String> = kept
        .iter()
        .map(|&ty| format!("Wrapped({})", program.name(program.type_(ty).name)))
        .collect();
    let fields: Vec<[TypeId; 1]> = kept.iter().map(|&ty| [ty]).collect();
    let ctors: Vec<_> = names
        .iter()
        .zip(&fields)
        .map(|(name, fields)| constructor(name.as_str(), fields.as_slice()))
        .collect();
    program.redefine_type(wrapped, &ctors);
}
