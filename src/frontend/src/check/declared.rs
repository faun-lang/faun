//! Check external declarations, recursive types, and inhabited types before
//! inference.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::declarations as n;
use crate::diagnostic::PassError;
use crate::hir as h;
use crate::spelling::closest;
use crate::{ModuleId, Symbol, Symbols};
use faun_diagnostics::signatures;

/// Some readers expect `inspect` to be called `to_str`, so the error for a
/// `to_str` without clauses suggests `inspect`.
const TO_STR: &str = "to_str";

pub(super) fn check(
    program: &n::Program,
    target: &[ModuleId],
    symbols: &Symbols,
) -> Result<(), PassError> {
    externals(program, target, symbols)?;
    check_regular_recursion(&program.data, symbols)?;
    check_inhabited(&program.data, symbols)
}

/// Rejects a definition without a body, unless it is in the target's package.
///
/// A target finds its routines by name. A user's declaration could therefore
/// give a routine the wrong type and bypass the capability checks.
fn externals(
    program: &n::Program,
    target: &[ModuleId],
    symbols: &Symbols,
) -> Result<(), PassError> {
    let marked = program.functions.iter().find(|function| {
        let marks = function.signature.as_ref().map(|signature| signature.marks);
        let mut marks = marks.unwrap_or_default();
        // A request of the target has a body, for where no task runs.
        if target.contains(&function.module) {
            marks.request = None;
        }
        !function.clauses.is_empty() && marks != h::Marks::default()
    });
    if let Some(function) = marked {
        let span = function.signature.as_ref().expect("a mark").span;
        return Err(signatures::mark_on_definition().at(function.module, span));
    }
    let bodyless = program
        .functions
        .iter()
        .find(|function| function.clauses.is_empty() && !target.contains(&function.module));
    let Some(function) = bodyless else {
        return Ok(());
    };
    let span = function
        .signature
        .as_ref()
        .map_or_else(crate::ast::Span::default, |signature| signature.span);
    let name = symbols.spelling(function.name);
    let error = match name.rsplit_once('.') {
        Some((_, TO_STR)) => signatures::to_str_needs_clause(name),
        qualified => {
            let member = qualified.map_or(name, |(_, member)| member);
            let signature = function.signature.as_ref();
            let parameters = signature.map_or(0, |signature| signature.parameters.len());
            if parameters == 0 && member.ends_with('!') {
                signatures::effect_without_parameters(name, member)
            } else {
                let owner = qualified.map(|(owner, _)| owner);
                let unsigned = program
                    .functions
                    .iter()
                    .filter(|other| other.module == function.module && other.signature.is_none());
                let unsigned = unsigned.filter_map(|other| {
                    let name = symbols.spelling(other.name);
                    match name.rsplit_once('.') {
                        Some((other, member)) => (owner == Some(other)).then_some(member),
                        None => owner.is_none().then_some(name),
                    }
                });
                let similar = closest(member, unsigned);
                similar.map_or_else(
                    || signatures::needs_clause(name, member, parameters),
                    |similar| signatures::clauses_named_otherwise(name, similar),
                )
            }
        }
    };
    Err(error.at(function.module, span))
}

/// Reject recursive types such as `Nest(a) : [Flat(a), Deeper(Nest((a, a)))]`
/// whose arguments grow at each expansion.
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
                let parameters: Vec<_> = declared
                    .parameters
                    .iter()
                    .map(|parameter| symbols.text(*parameter))
                    .collect();
                return Err(
                    signatures::growing_type(name, &parameters).at(declared.module, declared.span)
                );
            }
        }
    }
    Ok(())
}

/// Rejects a type that has no values, such as `Loop : [Next(Loop)]`.
///
/// This starts from the types with a constructor that needs no recursive value,
/// and adds types until no more can be built. The arguments of a generic type
/// are ignored.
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
    Err(signatures::uninhabited_type(name).at(declared.module, declared.span))
}

/// Returns whether a value of `ty` can be built from the types in `built`. Type
/// variables, functions and the empty row count as types with values here.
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

/// For each type parameter, the parameters of other types that it is passed to,
/// and whether it is wrapped in another type there.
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
                if argument.variables().any(|name| name == *parameter) {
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
