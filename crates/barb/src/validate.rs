//! What the tiers below are entitled to assume of a program.
//!
//! [`parse`](super::parse) rejects what it cannot read; this rejects what it
//! read and cannot mean. The two are different jobs and only one of them is
//! about text: a program built rather than written reaches here too, and
//! nothing about a builder makes a call give a name what it takes.
//!
//! Two things:
//!
//! - every call and construction is saturated, and every name it reads is
//!   one something bound
//! - every match has an arm per constructor of what it takes apart, in the
//!   order the declaration gave them
//!
//! Whether a definition stops is not asked: a pure computation that never
//! comes back hangs the program where its answer is needed, and may be left
//! out where it is not.

use super::model::{Atom, Body, Expr, ExprId, FnId, Range};
use super::program::Program;

/// Why a program was rejected, and where in it.
///
/// Barb knows no source, so a place is one of its own ids: a frontend that
/// kept which source each came from maps them back to what was written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidationError {
    pub message: String,
    /// The definition rejected, when it is one definition's fault.
    pub function: Option<FnId>,
}

impl ValidationError {
    const fn of_program(message: String) -> Self {
        Self {
            message,
            function: None,
        }
    }

    /// A definition's fault, with nothing more to say than `message`.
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

/// An error told to someone is its message.
impl From<ValidationError> for String {
    fn from(error: ValidationError) -> Self {
        error.message
    }
}

/// Reject a program the tiers below could not read rightly.
///
/// # Errors
///
/// Names the first thing wrong with it.
///
/// # Panics
///
/// If the program outgrew the four billion names or arguments it may have.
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

/// Reject a call replacing an element of a list laid out as a block and
/// offsets: such a list has no element of its own to write over.
///
/// # Errors
///
/// Names the first definition calling such a replace.
pub(crate) fn replaces_none_dense(
    program: &Program,
    dense: &super::replaced::DenseLists,
) -> Result<(), ValidationError> {
    if dense.is_empty() {
        return Ok(());
    }
    let call = super::replaced::replaces(program)
        .into_iter()
        .find(|call| dense.contains(call.list));
    let Some(call) = call else {
        return Ok(());
    };
    let name = |id: FnId| program.name(program.function(id).name);
    Err(ValidationError::of_function(
        format!(
            "`{}` replaces an element of `{}` through `{}`, but that list is laid out as a block and offsets",
            name(call.caller),
            program.name(program.type_(call.list).name),
            name(call.through),
        ),
        call.caller,
    ))
}

/// Every term of one body: what it reads, and how much of it.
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

/// A name a term reads is one something bound: a parameter, a binding
/// before it, or a field of what an arm took apart.
fn bound(name: &str, atom: Atom, level: u32) -> Result<(), String> {
    if atom.0.0 < level {
        return Ok(());
    }
    Err(format!("{name} reads a name nothing bound"))
}

/// A call gives a name what it takes, and a constructor is given what it
/// carries. Neither is a term a tier below could read half of.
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

/// A match has an arm per constructor of what it takes apart, in the order
/// the declaration gave them. Exhaustive by shape rather than by checking,
/// which is what lets a tier below read the arm it wants by tag.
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
