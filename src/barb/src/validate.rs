//! Checks a program before it is optimized.
//!
//! A program can come from [`parse`](super::parse) or from a builder, and
//! either can be malformed. This module checks that:
//!
//! - the program has an entry, and every declared type is defined
//! - every call and construction has the right number of arguments, and every
//!   local it reads is bound
//! - every match has one arm for each constructor of its type, in declaration
//!   order
//!
//! It doesn't check that definitions terminate. A pure call that never returns
//! hangs the program if its result is needed, and may be removed if not.

use super::model::{Atom, Body, Expr, ExprId, FnId, Range};
use super::program::Program;

/// The reason a program was rejected.
///
/// Barb has no source locations for errors, so this gives the id of a
/// definition. A frontend can map it back to the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidationError {
    pub message: String,
    /// The rejected definition, if the error is in one.
    pub function: Option<FnId>,
}

impl ValidationError {
    const fn of_program(message: String) -> Self {
        Self {
            message,
            function: None,
        }
    }

    const fn of_function(message: String, function: FnId) -> Self {
        Self {
            message,
            function: Some(function),
        }
    }
}

impl std::fmt::Display for ValidationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for ValidationError {}

impl From<ValidationError> for String {
    fn from(error: ValidationError) -> Self {
        error.message
    }
}

/// Checks the invariants that later tiers rely on.
///
/// # Errors
///
/// Returns the first problem found.
///
/// # Panics
///
/// If a definition's parameters, a constructor's fields or a type's
/// constructors don't fit in a `u32`.
pub(crate) fn validate(program: &Program) -> Result<(), ValidationError> {
    if program.entry.is_none() {
        return Err(ValidationError::of_program(
            "a program needs an entry: the function a target enters".to_owned(),
        ));
    }
    for ty in program.types() {
        if matches!(ty.definition, super::model::TypeDefinition::Declared) {
            return Err(ValidationError::of_program(format!(
                "type `{}` was declared but never defined",
                program.name(ty.name)
            )));
        }
    }
    for at in 0..program.functions().len() {
        let id = FnId::at(at);
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let name = program.name(program.function(id).name);
        let level = u32::try_from(program.params(id).len()).expect("a sane arity");
        shaped(program, name, body, level)
            .map_err(|message| ValidationError::of_function(message, id))?;
    }
    Ok(())
}

fn shaped(program: &Program, name: &str, body: Body, level: u32) -> Result<(), String> {
    let mut level = level;
    for binding in program.bindings(body.bindings) {
        term(program, name, *binding, level)?;
        level += 1;
    }
    term(program, name, body.tail, level)
}

fn term(program: &Program, name: &str, id: ExprId, level: u32) -> Result<(), String> {
    match program.expr(id) {
        Expr::Atom(atom) => bound(name, atom, level),
        Expr::Static(..) => Ok(()),
        Expr::Con(ctor, args) => {
            let fields = program.fields(ctor).len();
            let callee_name = program.name(program.ctor(ctor).name);
            saturated(program, name, callee_name, args, fields, level)
        }
        Expr::Call(called, args) => {
            let params = program.params(called).len();
            let callee_name = program.name(program.function(called).name);
            saturated(program, name, callee_name, args, params, level)
        }
        Expr::Match(scrutinee, arms) => {
            bound(name, scrutinee, level)?;
            covers(program, name, arms)?;
            for arm in program.arms(arms) {
                let fields = u32::try_from(program.fields(arm.ctor).len()).expect("a sane arity");
                shaped(program, name, arm.body, level + fields)?;
            }
            Ok(())
        }
    }
}

/// Checks that `atom` reads a parameter, an earlier binding or a field of an
/// enclosing arm.
fn bound(name: &str, atom: Atom, level: u32) -> Result<(), String> {
    if atom.0.0 < level {
        return Ok(());
    }
    Err(format!("{name} reads a name nothing bound"))
}

fn saturated(
    program: &Program,
    name: &str,
    callee_name: &str,
    args: Range,
    arity: usize,
    level: u32,
) -> Result<(), String> {
    if args.len() != arity {
        return Err(format!(
            "{name} gives `{callee_name}` {} where it takes {arity}",
            args.len()
        ));
    }
    program
        .atoms(args)
        .iter()
        .try_for_each(|atom| bound(name, *atom, level))
}

/// Checks that a match has one arm for each constructor of its type, in
/// declaration order. Later tiers can then find an arm by its tag.
fn covers(program: &Program, name: &str, arms: Range) -> Result<(), String> {
    let arms = program.arms(arms);
    let Some(first) = arms.first() else {
        return Err(format!("{name} matches on nothing at all"));
    };
    let owner = program.ctor(first.ctor).owner;
    let ctors = program.ctors(owner).len();
    let wrong = arms.len() != ctors
        || arms.iter().enumerate().any(|(at, arm)| {
            let tag = u32::try_from(at).expect("a sane constructor count");
            arm.ctor != program.ctor_at(owner, tag)
        });
    if wrong {
        let owner = program.name(program.type_(owner).name);
        return Err(format!(
            "{name} matches `{owner}` with {} arms of its {ctors}",
            arms.len()
        ));
    }
    Ok(())
}
