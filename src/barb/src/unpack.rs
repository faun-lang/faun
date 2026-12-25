//! Passes the fields of a tuple or record as separate parameters of a recursive
//! function.
//!
//! A field has a single range for all values of its type. So a loop counter in
//! a tuple has no useful bound, while a counter that is its own parameter is
//! bounded by the test in the loop. If a function calls itself and destructures
//! such a parameter, it is replaced by a copy that takes the fields:
//!
//! ```text
//! f(n, p) = match p { (i, s) -> ... f(m, (i', s')) }
//! f(n, i, s) = p = (i, s); match p { (i, s) -> ... match (i', s') { (j, t) -> f(m, j, t) } }
//! ```
//!
//! Simplification then removes the tuples that the copy only builds to
//! destructure.

use super::copy::{self, Scope};
use super::{Arm, Atom, CtorId, Expr, FnId, Local, Program, TypeId, TypeShape, type_shape};

pub(crate) fn products(program: &mut Program) {
    let entry = program.entry();
    let recognised = program.recognition().into_owned();
    let found: Vec<(FnId, Vec<Option<CtorId>>)> = program
        .function_ids()
        .filter(|&id| id != entry && !recognised.is_recognised(id))
        .filter_map(|id| Some((id, destructured_products(program, id)?)))
        .collect();
    if found.is_empty() {
        return;
    }
    let unpacked: Vec<Unpacked> = found
        .into_iter()
        .map(|(original, products)| Unpacked {
            original,
            fields: declared(program, original, &products),
            products,
        })
        .collect();
    for unpacking in &unpacked {
        let body = copied(program, unpacking, &unpacked);
        program.replace_body(unpacking.fields, body);
    }
    redirect_callers(program, &unpacked);
    // Only simplify the copies. The callers have an extra match that costs a
    // field read, but simplifying large callers again made some compiles a
    // tenth slower.
    let copies: Vec<FnId> = unpacked.iter().map(|u| u.fields).collect();
    super::normalize::resimplify(program, &copies);
    super::sweep::sweep(program);
}

/// Changes every call of an unpacked definition in the rest of the program to
/// call its copy.
fn redirect_callers(program: &mut Program, unpacked: &[Unpacked]) {
    let callers: Vec<FnId> = program
        .function_ids()
        .filter(|&id| !unpacked.iter().any(|u| u.original == id || u.fields == id))
        .filter(|&id| {
            program.function(id).body().is_some_and(|body| {
                unpacked
                    .iter()
                    .any(|u| super::walk::calls(program, body, u.original))
            })
        })
        .collect();
    for &caller in &callers {
        let body = program
            .function(caller)
            .body()
            .expect("a caller has a body");
        let arity = program.params(caller).len();
        let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let mut edit = redirect(unpacked);
        let body = copy::body(program, body, locals, arity, Some(&mut edit));
        program.replace_body(caller, body);
    }
}

/// A definition and the copy that replaces it, which takes the fields of its
/// products.
struct Unpacked {
    original: FnId,
    fields: FnId,
    products: Vec<Option<CtorId>>,
}

/// Returns, for each parameter of a recursive definition, the constructor of
/// the product to unpack. A product is only unpacked if the definition
/// destructures it.
fn destructured_products(program: &Program, id: FnId) -> Option<Vec<Option<CtorId>>> {
    let body = program.function(id).body()?;
    if !super::walk::calls(program, body, id) {
        return None;
    }
    let products: Vec<Option<CtorId>> = program
        .params(id)
        .iter()
        .enumerate()
        .map(|(param, &ty)| {
            let TypeShape::Product { constructor } = type_shape(program, ty) else {
                return None;
            };
            // Only a natural is stored differently if its range is known.
            // Unpacking words made SHA-256, which has a state of eight, slower.
            let natural =
                |field: &TypeId| matches!(type_shape(program, *field), TypeShape::Natural { .. });
            if !program.fields(constructor).iter().any(natural) {
                return None;
            }
            super::walk::within(program, body)
                .any(|expr| {
                    matches!(program.expr(expr), Expr::Match(on, _) if on.0.index() == param)
                })
                .then_some(constructor)
        })
        .collect();
    products.iter().any(Option::is_some).then_some(products)
}

/// Declares the copy of `id`, with the fields of `products` as parameters. It
/// can keep the name, because `id` won't be called any more.
fn declared(program: &mut Program, id: FnId, products: &[Option<CtorId>]) -> FnId {
    let params: Vec<_> = program
        .params(id)
        .iter()
        .zip(products)
        .flat_map(|(&ty, product)| {
            product.map_or_else(|| vec![ty], |ctor| program.fields(ctor).to_vec())
        })
        .collect();
    let names = unpacked_names(program, id, products);
    let parameters: Vec<_> = names
        .iter()
        .zip(&params)
        .map(|(name, &ty)| crate::parameter(name.as_str(), ty))
        .collect();
    let name = program.name(program.function(id).name).to_owned();
    let result = program.function(id).result;
    let copy = program.declare_named(&name, &parameters, result);
    program.copy_written(id, copy);
    copy
}

/// Writes the body of the copy, which first builds each product again from its
/// fields.
fn copied(program: &mut Program, unpacking: &Unpacked, every: &[Unpacked]) -> super::Body {
    let body = program
        .function(unpacking.original)
        .body()
        .expect("an unpacked definition has a body");
    let arity = program.params(unpacking.fields).len();
    let mut scope = Scope::at(arity);
    let mut next = 0;
    let mut locals = Vec::new();
    for product in &unpacking.products {
        let width = product.map_or(1, |ctor| program.fields(ctor).len());
        let taken: Vec<Atom> = (next..next + width).map(|at| Atom(Local::at(at))).collect();
        next += width;
        locals.push(match product {
            Some(ctor) => {
                let taken = program.terms.store_atoms(taken.into_iter());
                copy::push(program, &mut scope, Expr::Con(*ctor, taken))
            }
            None => taken[0],
        });
    }
    let mut edit = redirect(every);
    let tail = copy::into(program, body, locals, &mut scope, Some(&mut edit));
    copy::close(program, scope, tail)
}

/// Returns an edit that changes each call of an unpacked definition to call its
/// copy.
fn redirect(
    every: &[Unpacked],
) -> impl FnMut(&mut Program, &mut Scope, super::ExprId, Expr) -> Expr {
    move |program, scope, _, expr| match expr {
        Expr::Call(callee, args) => match every.iter().find(|u| u.original == callee) {
            Some(unpacking) => {
                let args = program.atoms(args).to_vec();
                forwarded(
                    program,
                    scope.level,
                    unpacking.fields,
                    &args,
                    &unpacking.products,
                )
            }
            None => Expr::Call(callee, args),
        },
        expr => expr,
    }
}

/// Returns the parameter names. The fields of a product `name` are called
/// `name.1`, `name.2` and so on.
fn unpacked_names(program: &Program, id: FnId, products: &[Option<CtorId>]) -> Vec<String> {
    program
        .parameter_names(id)
        .zip(products)
        .flat_map(|(name, product)| {
            product.map_or_else(
                || vec![name.to_owned()],
                |ctor| {
                    (1..=program.fields(ctor).len())
                        .map(|at| format!("{name}.{at}"))
                        .collect()
                },
            )
        })
        .collect()
}

/// Returns a call of `callee` with each product in `args` replaced by its
/// fields. The matches that destructure them start at `level`.
fn forwarded(
    program: &mut Program,
    level: usize,
    callee: FnId,
    args: &[Atom],
    products: &[Option<CtorId>],
) -> Expr {
    let Some(at) = products.iter().position(Option::is_some) else {
        let args = program.terms.store_atoms(args.iter().copied());
        return Expr::Call(callee, args);
    };
    let ctor = products[at].expect("a product");
    let width = program.fields(ctor).len();
    let taken = (level..level + width).map(|at| Atom(Local::at(at)));
    let mut inner: Vec<Atom> = args[..at].to_vec();
    inner.extend(taken);
    inner.extend_from_slice(&args[at + 1..]);
    let mut rest: Vec<Option<CtorId>> = products[..at].to_vec();
    rest.extend(std::iter::repeat_n(None, width));
    rest.extend_from_slice(&products[at + 1..]);
    let call = forwarded(program, level + width, callee, &inner, &rest);
    let call = program.terms.push(call);
    let body = program.terms.store_body(&[], call);
    let arms = program.terms.store_arms(&[Arm { ctor, body }]);
    Expr::Match(args[at], arms)
}
