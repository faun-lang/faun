//! What a program declares, judged before inference: a definition left
//! without clauses outside the host, a type holding itself at a larger
//! type, and a type no value can be built of.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::failure;
use crate::declarations as n;
use crate::diagnostic::{Advised, PassError};
use crate::hir as h;
use crate::{ModuleId, Symbol, Symbols};

/// Refuse the first declaration that cannot stand, in that order.
pub(super) fn check(
    program: &n::Program,
    host: Option<ModuleId>,
    symbols: &Symbols,
) -> Result<(), PassError> {
    externals(program, host, symbols)?;
    check_regular_recursion(&program.data, symbols)?;
    check_inhabited(&program.data, symbols)
}

/// Refuse a definition left without clauses outside the host. A target
/// answers such a definition by its spelling alone, so one written anywhere
/// else would reach the target's routine at whatever type it claimed, and
/// with no capability in hand.
fn externals(
    program: &n::Program,
    host: Option<ModuleId>,
    symbols: &Symbols,
) -> Result<(), PassError> {
    let bodyless = program
        .functions
        .iter()
        .find(|function| function.clauses.is_empty() && Some(function.module) != host);
    let Some(function) = bodyless else {
        return Ok(());
    };
    let span = function
        .signature
        .as_ref()
        .map_or_else(crate::ast::Span::default, |signature| signature.span);
    let name = symbols.spelling(function.name);
    Err(failure(
        function.module,
        span,
        format!("`{name}` has a signature and no clauses"),
    )
    .note("only the host may declare a routine that the target implements")
    .help(format!("write the clauses of `{name}`")))
}

/// Refuse a declared type that holds itself, through whatever types it
/// holds, at a type larger than its parameters, as
/// `Nest(a) : [Flat(a), Deeper(Nest((a, a)))]` does. Every size of it
/// would be a type of its own, and a program holding one would ask for
/// them without end.
fn check_regular_recursion(
    data: &HashMap<Symbol, n::Data>,
    symbols: &Symbols,
) -> Result<(), PassError> {
    let mut edges = ParameterEdges::default();
    for declared in data.values() {
        let fields = declared
            .constructors
            .iter()
            .flat_map(|constructor| &constructor.fields)
            .chain(declared.wrapper.iter().map(|wrapper| &wrapper.field));
        for field in fields {
            collect_parameter_edges(field, declared, data, &mut edges);
        }
    }
    let mut declarations: Vec<_> = data.values().collect();
    declarations.sort_by_key(|declared| (declared.module, declared.span));
    for declared in declarations {
        for parameter in 0..declared.parameters.len() {
            let from = Parameter {
                owner: declared.name,
                index: parameter,
            };
            let grows = edges.get(&from).into_iter().flatten().any(|edge| {
                edge.argument == ArgumentShape::Wrapped && reaches(&edges, edge.target, from)
            });
            if grows {
                let name = symbols.spelling(declared.name);
                return Err(failure(
                    declared.module,
                    declared.span,
                    format!("`{name}` contains itself with larger type arguments"),
                )
                .note("every size of it would be a type of its own, without end")
                .help("use the type parameters from its declaration for the recursive reference"));
            }
        }
    }
    Ok(())
}

/// Refuse a declared type no value can be built of: each way of building
/// one holds another of it, or of another such type, as
/// `Node : {file: File, next: Node}` does. Built up from the types some way
/// of building needs nothing of that kind for. A declared type is taken to
/// be buildable at any arguments where it is at its own.
fn check_inhabited(data: &HashMap<Symbol, n::Data>, symbols: &Symbols) -> Result<(), PassError> {
    let mut built: HashSet<Symbol> = HashSet::default();
    loop {
        let before = built.len();
        for declared in data.values() {
            let mut field_groups = declared
                .constructors
                .iter()
                .map(|constructor| constructor.fields.iter().collect::<Vec<_>>())
                .chain(declared.wrapper.iter().map(|wrapper| vec![&wrapper.field]))
                .peekable();
            let has_no_fields = field_groups.peek().is_none();
            if has_no_fields
                || field_groups.any(|fields| {
                    fields
                        .iter()
                        .all(|field| can_construct(field, data, &built))
                })
            {
                built.insert(declared.name);
            }
        }
        if built.len() == before {
            break;
        }
    }
    let mut unbuilt: Vec<_> = data
        .values()
        .filter(|declared| !built.contains(&declared.name))
        .collect();
    unbuilt.sort_by_key(|declared| (declared.module, declared.span));
    let Some(declared) = unbuilt.first() else {
        return Ok(());
    };
    let name = symbols.spelling(declared.name);
    Err(failure(
        declared.module,
        declared.span,
        format!("`{name}` has no values: building one needs another"),
    )
    .help("add a constructor with no recursive fields, like the empty list"))
}

/// Whether a value of `ty` can be built, where the declared types in
/// `built` can. A type variable, a function and the empty row are taken
/// to be.
fn can_construct(ty: &h::Type, data: &HashMap<Symbol, n::Data>, built: &HashSet<Symbol>) -> bool {
    match ty {
        h::Type::Named(name, _) => !data.contains_key(name) || built.contains(name),
        h::Type::Variable(_) | h::Type::Hole | h::Type::Function(..) => true,
        h::Type::Variants(tags, _) => {
            tags.is_empty()
                || tags.iter().any(|tag| {
                    tag.fields
                        .iter()
                        .all(|field| can_construct(field, data, built))
                })
        }
        h::Type::Record(fields, _) => fields
            .iter()
            .all(|(_, field)| can_construct(field, data, built)),
        h::Type::Tuple(members) => members
            .iter()
            .all(|member| can_construct(member, data, built)),
    }
}

/// Each declared type's parameter, by position, and the parameters of the
/// declared types it is handed to, with whether it is wrapped in another
/// type there rather than handed on whole.
type ParameterEdges = HashMap<Parameter, Vec<ParameterEdge>>;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Parameter {
    owner: Symbol,
    index: usize,
}

struct ParameterEdge {
    target: Parameter,
    argument: ArgumentShape,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArgumentShape {
    Direct,
    Wrapped,
}

/// Record what `declared` hands each of its parameters to within `ty`.
fn collect_parameter_edges(
    ty: &h::Type,
    declared: &n::Data,
    data: &HashMap<Symbol, n::Data>,
    edges: &mut ParameterEdges,
) {
    if let h::Type::Named(name, arguments) = ty
        && data.contains_key(name)
    {
        for (at, argument) in arguments.iter().enumerate() {
            for (index, parameter) in declared.parameters.iter().enumerate() {
                if mentions(argument, *parameter) {
                    let shape = if *argument == h::Type::Variable(*parameter) {
                        ArgumentShape::Direct
                    } else {
                        ArgumentShape::Wrapped
                    };
                    edges
                        .entry(Parameter {
                            owner: declared.name,
                            index,
                        })
                        .or_default()
                        .push(ParameterEdge {
                            target: Parameter {
                                owner: *name,
                                index: at,
                            },
                            argument: shape,
                        });
                }
            }
        }
    }
    for part in ty.children() {
        collect_parameter_edges(part, declared, data, edges);
    }
}

/// Whether `ty` names the type variable `variable` anywhere in it.
fn mentions(ty: &h::Type, variable: Symbol) -> bool {
    *ty == h::Type::Variable(variable)
        || ty
            .children()
            .into_iter()
            .any(|part| mentions(part, variable))
}

/// Whether a parameter handed on from `from` arrives, by any number of
/// steps, at `to`.
fn reaches(edges: &ParameterEdges, from: Parameter, to: Parameter) -> bool {
    let mut seen = HashSet::default();
    let mut pending = vec![from];
    while let Some(at) = pending.pop() {
        if at == to {
            return true;
        }
        if seen.insert(at) {
            pending.extend(edges.get(&at).into_iter().flatten().map(|edge| edge.target));
        }
    }
    false
}
