//! Check external declarations, recursive types, and inhabited types before
//! inference.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::declarations as n;
use crate::diagnostic::PassError;
use crate::hir as h;
use crate::spelling::closest;
use crate::{ModuleId, Symbol, Symbols};
use faun_diagnostics::signatures;

/// A name a reader may expect for `inspect`, so a declaration of it is pointed
/// there.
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

/// Only the target's package can declare external routines. A target resolves an external
/// by name, so accepting a user declaration would let it invent the routine's
/// type and bypass capability checks.
fn externals(
    program: &n::Program,
    target: &[ModuleId],
    symbols: &Symbols,
) -> Result<(), PassError> {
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
                match similar {
                    Some(similar) => signatures::clauses_named_otherwise(name, similar),
                    None => signatures::needs_clause(name, member, parameters),
                }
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

/// Find inhabited types starting at constructors with no recursive
/// requirements. Check the declaration independently of its type arguments.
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

/// Treat type variables, functions, and the empty row as inhabited for this
/// check.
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

/// Track where each type parameter is passed and whether an enclosing type
/// wraps it.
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

fn mentions(ty: &h::Type, variable: Symbol) -> bool {
    *ty == h::Type::Variable(variable)
        || ty
            .children()
            .into_iter()
            .any(|part| mentions(part, variable))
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
