//! An element read from a list and written back before it is changed: the
//! write leaves the list without it.
//!
//! ```text
//! match drop(list, index)                 match drop(list, index)
//!   cons(found, _) =>                       cons(found, _) =>
//!     kept = replace(list, index, found)  =>  kept = replace(list, index, other)
//!     replace(kept, index, f(found))          replace(kept, index, f(found))
//! ```
//!
//! Writing back the element just read changes nothing, so the write may put
//! any other value there. Where the element can hold a list or a tree,
//! leaving a small constant in its place means the list no longer holds
//! it, so `f` is given the only reference and can change it where it lies.
//! Elsewhere the write is dropped. Enter through [`vacated`].

use rustc_hash::FxHashMap as HashMap;

use super::constant::Value;
use super::facts::Recognised;
use super::scoped::{self, Origin};
use super::sequence::{SequenceConstructors, sequence};
use super::{Body, Expr, ExprId, FnId, Program, SequenceOperation, TypeId, TypeShape, type_shape};

/// Rewrite every write of a list's element back where it was just read.
pub(crate) fn vacated(program: &mut Program) {
    let recognised = program.recognised().clone();
    let ids: Vec<FnId> = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id))
        .collect();
    let mut vacates: HashMap<FnId, Option<FnId>> = HashMap::default();
    for id in ids {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let changes: HashMap<ExprId, Option<FnId>> = writes_back(program, &recognised, id, body)
            .into_iter()
            .map(|(expr, replace)| {
                let vacate = *vacates
                    .entry(replace)
                    .or_insert_with(|| write_vacate(program, replace));
                (expr, vacate)
            })
            .collect();
        if changes.is_empty() {
            continue;
        }
        let written = program.terms.rewrite(body, &mut |terms, id| {
            let vacate = changes.get(&id)?;
            let Expr::Call(_, args) = terms.expr(id) else {
                unreachable!("a write back is a call");
            };
            let args = terms.atoms(args);
            let (list, index) = (args[0], args[1]);
            Some(vacate.map_or(Expr::Atom(list), |vacate| {
                Expr::Call(vacate, terms.store_atoms([list, index].into_iter()))
            }))
        });
        program.replace_body(id, written);
    }
}

/// Each write back in `body`, with the replacement it calls.
fn writes_back(
    program: &Program,
    recognised: &Recognised,
    id: FnId,
    body: Body,
) -> Vec<(ExprId, FnId)> {
    let mut found = Vec::new();
    scoped::visit(
        program,
        body,
        &mut scoped::parameters(program, id),
        &mut |expr, origins| {
            if let Some(replace) = written_back(program, recognised, expr, origins) {
                found.push((expr, replace));
            }
        },
    );
    found
}

/// The replacement `expr` calls, where it writes a list's element back at
/// the index it was read from.
fn written_back(
    program: &Program,
    recognised: &Recognised,
    expr: ExprId,
    origins: &[Origin],
) -> Option<FnId> {
    let Expr::Call(replace, args) = program.expr(expr) else {
        return None;
    };
    let is = |callee: FnId, wanted| recognised.sequences[callee.index()] == Some(wanted);
    if !is(replace, SequenceOperation::Replace) {
        return None;
    }
    let &[list, index, value] = program.atoms(args) else {
        return None;
    };
    let Origin::Field { matched, ctor, at } = origins[value.0.index()] else {
        return None;
    };
    let SequenceConstructors {
        push, recursive, ..
    } = sequence(program, program.params(replace)[0])?;
    let Expr::Match(dropped, _) = program.expr(matched) else {
        return None;
    };
    let Origin::Binding(drop) = origins[dropped.0.index()] else {
        return None;
    };
    let Expr::Call(callee, dropped_args) = program.expr(drop) else {
        return None;
    };
    (ctor == push
        && at == 1 - recursive
        && is(callee, SequenceOperation::Drop)
        && program.atoms(dropped_args) == [list, index])
    .then_some(replace)
}

/// The definition leaving a constant where a list's element was, or none
/// where the element holds nothing worth taking out.
fn write_vacate(program: &mut Program, replace: FnId) -> Option<FnId> {
    let params = program.params(replace).to_vec();
    let [list, count, element] = params[..] else {
        return None;
    };
    if !holds_storage(program, element, &mut Vec::new()) {
        return None;
    }
    let least = least(program, element, &mut Vec::new())?;
    let constant = program.intern(element, &least).ok()?;
    let vacate = program.declare("vacate", &[list, count], list);
    program.define(vacate, |b, args| {
        let other = b.known(constant);
        b.call(replace, &[args[0], args[1], other])
    });
    Some(vacate)
}

/// Whether a value of `ty` can hold a list or a tree, which an update
/// would rather change than copy.
fn holds_storage(program: &Program, ty: TypeId, seen: &mut Vec<TypeId>) -> bool {
    if seen.contains(&ty) {
        return true;
    }
    match type_shape(program, ty) {
        TypeShape::Natural { .. } | TypeShape::Uninhabited | TypeShape::Unit { .. } => false,
        TypeShape::Sequence { .. } | TypeShape::Spine { .. } => true,
        _ => {
            seen.push(ty);
            let holds = program.ctors(ty).iter().any(|ctor| {
                program
                    .types_of(ctor.fields)
                    .iter()
                    .any(|&field| holds_storage(program, field, seen))
            });
            seen.pop();
            holds
        }
    }
}

/// The value of `ty` built from its first constructor that ends: an empty
/// list, a zero, a record of those.
fn least(program: &Program, ty: TypeId, seen: &mut Vec<TypeId>) -> Option<Value> {
    if seen.contains(&ty) {
        return None;
    }
    seen.push(ty);
    let found = program
        .ctors(ty)
        .iter()
        .enumerate()
        .find_map(|(tag, ctor)| {
            let fields = program
                .types_of(ctor.fields)
                .iter()
                .map(|&field| least(program, field, seen))
                .collect::<Option<Vec<_>>>()?;
            let tag = u32::try_from(tag).ok()?;
            Some(Value(program.ctor_at(ty, tag), fields))
        });
    seen.pop();
    found
}
