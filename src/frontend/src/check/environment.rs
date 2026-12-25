//! Collects declared types, signatures and methods before clauses are checked.

use crate::ast::Arrow;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::Ty;
use super::View;
use super::render::TypeNames;
use super::unify::{Scheme, free_variables};
use super::{
    Bound, Checker, Environment, FieldImpl, InferenceWork, MethodImpl, MethodSource, Reach,
    UnsignedMethod, Untyped, first_order, has_hole, passable,
};
use crate::ast::Span;
use crate::context::Context;
use crate::declarations as n;
use crate::diagnostic::{Message, PassError, defect};
use crate::hir as h;
use crate::{ModuleId, Symbol, Symbols};
use faun_diagnostics::{PassErrors, function_values, signatures};

impl<'a> Checker<'a> {
    /// Declares the types and signatures of `program`. A declaration with an
    /// error is left out, and any definition may depend on it.
    pub(super) fn declare_program(
        environment: Environment,
        program: &'a n::Program,
        earlier: &'a HashMap<Symbol, n::Data>,
        cx: &'a Context,
    ) -> (Self, PassErrors) {
        let mut checker = Self {
            program,
            earlier,
            cx,
            symbols: &cx.symbols,
            prelude: &cx.prelude,
            sites: &cx.sites,
            package: &cx.package,
            env: environment,
            untyped: Untyped::default(),
            names: TypeNames::new(&cx.symbols),
            work: InferenceWork::default(),
            survey: None,
        };
        let mut errors = PassErrors::default();
        for data in program.data.values() {
            errors.collect(checker.add_data(data.module, data));
        }
        for function in &program.functions {
            errors.collect(checker.declare(function));
        }
        (checker, errors)
    }

    fn declare(&mut self, function: &n::Function) -> Result<(), PassError> {
        if let Some(signature) = &function.signature {
            self.add_signature(function.module, signature, function.owner)?;
        }
        let introduced = function.signature.as_ref().map(|signature| signature.span);
        if let Some(span) =
            introduced.or_else(|| function.clauses.first().map(|clause| clause.span))
        {
            let module = function.module;
            self.env
                .defined
                .insert(function.name, super::ModuleSite { module, span });
        }
        Ok(())
    }

    fn add_data(&mut self, module: ModuleId, data: &n::Data) -> Result<(), PassError> {
        let written = data
            .constructors
            .iter()
            .map(|constructor| (constructor.name, constructor.fields.as_slice()))
            .chain(
                data.wrapper
                    .iter()
                    .map(|wrapper| (wrapper.constructor, std::slice::from_ref(&wrapper.field))),
            );
        for (constructor, fields) in written {
            if !fields.iter().all(first_order) {
                let constructor = self.symbols.spelling(constructor);
                return Err(function_values::in_constructor(constructor).at(module, data.span));
            }
        }
        // A declared type must list all of its fields and tags, so its rows
        // can't be open. The record directly in a wrapper is checked below.
        let open_row = data
            .constructors
            .iter()
            .flat_map(|constructor| &constructor.fields)
            .find(|field| has_open_row(field))
            .or_else(|| {
                data.wrapper
                    .as_ref()
                    .map(|wrapper| &wrapper.field)
                    .filter(|field| rest_inside(field))
            });
        if open_row.is_some() {
            return Err(self.open_declaration(data));
        }
        let mut variables = HashMap::default();
        for parameter in &data.parameters {
            let fresh = self.env.infer.fresh();
            variables.insert(*parameter, fresh);
        }
        let arguments: Vec<_> = data
            .parameters
            .iter()
            .map(|parameter| variables[parameter])
            .collect();
        let result = Ty::named(data.name, arguments);
        for constructor in &data.constructors {
            let fields: Vec<_> = constructor
                .fields
                .iter()
                .map(|field| self.surface_type(field, &mut variables))
                .collect();
            let ty = if fields.is_empty() {
                result
            } else {
                Ty::function(fields, Arrow::Pure, result)
            };
            self.env.constructors.insert(
                constructor.name,
                Scheme {
                    variables: free_variables(ty),
                    ty,
                },
            );
        }
        if let Some(wrapper) = &data.wrapper {
            let field = self.surface_type(&wrapper.field, &mut variables);
            if matches!(field.view(), View::Record(_, Some(_))) {
                return Err(self.open_declaration(data));
            }
            if let View::Record(fields, _) = field.view() {
                self.env
                    .record_wrappers
                    .insert(data.name, wrapper.constructor);
                for (name, field_ty) in fields {
                    let ty = Ty::function(vec![result], Arrow::Pure, *field_ty);
                    self.env.fields.entry(*name).or_default().push(FieldImpl {
                        owner: data.name,
                        scheme: Scheme {
                            variables: free_variables(ty),
                            ty,
                        },
                    });
                }
            }
            let ty = Ty::function(vec![field], Arrow::Pure, result);
            self.env.constructors.insert(
                wrapper.constructor,
                Scheme {
                    variables: free_variables(ty),
                    ty,
                },
            );
        }
        Ok(())
    }

    fn open_declaration(&self, data: &n::Data) -> PassError {
        let name = self.symbols.spelling(data.name);
        signatures::open_declaration(name).at(data.module, data.span)
    }

    fn add_signature(
        &mut self,
        module: ModuleId,
        signature: &h::SignatureDecl,
        owner: Option<Symbol>,
    ) -> Result<(), PassError> {
        if let Some(error) = misplaced_function(module, signature, self.symbols) {
            return Err(error);
        }
        if signature
            .parameters
            .iter()
            .chain([&signature.result])
            .any(has_hole)
        {
            if !signature.constraints.is_empty() {
                return Err(signatures::hole_with_where().at(module, signature.span));
            }
            self.env.partial.insert(signature.name, signature.clone());
            return Ok(());
        }
        let mut variables = HashMap::default();
        let ty = self.signed_type(signature, &mut variables);
        let ty = self.open_result_rows(ty, true);
        let bounds = self.written_bounds(module, signature, &mut variables)?;
        let mut quantified = free_variables(ty);
        for bound in &bounds {
            for variable in free_variables(bound.ty) {
                if !quantified.contains(&variable) {
                    quantified.push(variable);
                }
            }
        }
        let scheme = Scheme {
            variables: quantified,
            ty,
        };
        self.set_value(signature.name, scheme.clone());
        self.env.bounds.insert(signature.name, bounds);
        self.env.variable_names.insert(
            signature.name,
            variables
                .iter()
                .filter_map(|(name, ty)| match ty.view() {
                    View::Var(variable) => Some((*name, variable)),
                    _ => None,
                })
                .collect(),
        );
        if let Some(owner) = owner {
            self.env
                .methods
                .entry(signature.spelling)
                .or_default()
                .push(MethodImpl {
                    owner,
                    target: signature.name,
                    scheme,
                    source: MethodSource::Definition,
                });
        }
        Ok(())
    }

    pub(super) fn signed_type(
        &mut self,
        signature: &h::SignatureDecl,
        variables: &mut HashMap<Symbol, Ty>,
    ) -> Ty {
        let parameters = signature
            .parameters
            .iter()
            .map(|ty| self.surface_type(ty, variables))
            .collect();
        let result = self.surface_type(&signature.result, variables);
        Ty::function(parameters, signature.arrow, result)
    }

    pub(super) fn unsigned_methods(
        &self,
        program: &n::Program,
        unsigned: &HashSet<Symbol>,
    ) -> HashMap<Symbol, Vec<UnsignedMethod>> {
        let mut methods: HashMap<Symbol, Vec<UnsignedMethod>> = HashMap::default();
        for function in &program.functions {
            let Some(owner) = function.owner else {
                continue;
            };
            if !unsigned.contains(&function.name) {
                continue;
            }
            let canonical = self.symbols.text(function.name);
            let Some(spelling) = canonical
                .rsplit_once('.')
                .and_then(|(_, spelled)| self.symbols.find(spelled))
            else {
                continue;
            };
            methods.entry(spelling).or_default().push(UnsignedMethod {
                name: function.name,
                owner,
            });
        }
        methods
    }

    /// Registers a method that has no signature. It has a provisional type
    /// while it is inferred, and is registered again with its final type.
    pub(super) fn register_unsigned(
        &mut self,
        methods: &HashMap<Symbol, Vec<UnsignedMethod>>,
        name: Symbol,
        scheme: Scheme,
    ) {
        let Some((&spelling, method)) = methods.iter().find_map(|(spelling, methods)| {
            methods
                .iter()
                .find(|method| method.name == name)
                .map(|method| (spelling, method))
        }) else {
            return;
        };
        let implementations = self.env.methods.entry(spelling).or_default();
        implementations.retain(|implementation| implementation.target != name);
        implementations.push(MethodImpl {
            owner: method.owner,
            target: name,
            scheme,
            source: MethodSource::Definition,
        });
    }

    /// Returns the bounds in the signature's `where`. A variable that only a
    /// bound mentions is quantified too, and an implementation determines it
    /// during specialization.
    fn written_bounds(
        &mut self,
        module: ModuleId,
        signature: &h::SignatureDecl,
        variables: &mut HashMap<Symbol, Ty>,
    ) -> Result<Vec<Bound>, PassError> {
        let mut bounds: Vec<Option<Bound>> = vec![None; signature.constraints.len()];
        loop {
            let mut progress = false;
            for (constraint, bound) in signature.constraints.iter().zip(&mut bounds) {
                let (variable, member, ty, through) = match constraint {
                    h::Constraint::Member {
                        variable,
                        member,
                        ty,
                        through,
                    } => (*variable, *member, ty, *through),
                    h::Constraint::Alias { .. } => {
                        unreachable!("resolution expands every constraint alias")
                    }
                };
                if bound.is_some() {
                    continue;
                }
                let Some(owner) = variables.get(&variable).copied() else {
                    continue;
                };
                let ty = self.surface_type(ty, variables);
                // If the first parameter has the type of the owner, the member
                // can be called on a value. Otherwise it is named through the
                // type.
                let reach = if matches!(ty.view(), View::Function(parameters, _)
                    if parameters.first().is_some_and(|first| *first == owner))
                {
                    Reach::Called
                } else {
                    Reach::Type
                };
                *bound = Some(Bound {
                    owner,
                    member,
                    ty,
                    reach,
                    through,
                    numeral: None,
                    origin: None,
                });
                progress = true;
            }
            if !progress {
                break;
            }
        }
        if let Some(h::Constraint::Member { variable, .. }) = signature
            .constraints
            .iter()
            .zip(&bounds)
            .find_map(|(constraint, bound)| bound.is_none().then_some(constraint))
        {
            let variable = self.symbols.text(*variable);
            return Err(signatures::unnamed_variable(variable).at(module, signature.span));
        }
        Ok(bounds.into_iter().flatten().collect())
    }

    /// Opens the rows that the definition gives out, so that callers can
    /// combine them with their own tags.
    ///
    /// These are the rows in its result and in what it passes to a callback.
    /// The body still returns a closed row, and specialization converts it to
    /// the caller's. An empty row stays closed. So does a row in a parameter,
    /// because it lists what the function handles.
    fn open_result_rows(&mut self, ty: Ty, given: bool) -> Ty {
        let all = |this: &mut Self, types: &[Ty], given| -> Vec<Ty> {
            types
                .iter()
                .map(|ty| this.open_result_rows(*ty, given))
                .collect()
        };
        match ty.view() {
            View::Var(_) | View::Rigid(_) => ty,
            View::Named(name, arguments) => Ty::named(name, all(self, arguments, given)),
            View::Function(parameters, result) => Ty::function(
                all(self, parameters, !given),
                ty.arrow(),
                self.open_result_rows(result, given),
            ),
            View::Variants(tags, tail) => {
                let tags: Vec<_> = tags
                    .iter()
                    .map(|(name, fields)| (*name, all(self, fields, given)))
                    .collect();
                let tail = match tail {
                    None if given && !tags.is_empty() => Some(self.env.infer.fresh()),
                    other => other,
                };
                Ty::variants(tags, tail)
            }
            View::Record(fields, tail) => Ty::record(
                fields
                    .iter()
                    .map(|(name, ty)| (*name, self.open_result_rows(*ty, given)))
                    .collect(),
                tail,
            ),
            View::Tuple(members) => Ty::tuple(all(self, members, given)),
        }
    }

    fn surface_type(&mut self, ty: &h::Type, variables: &mut HashMap<Symbol, Ty>) -> Ty {
        match ty {
            h::Type::Named(name, arguments) => Ty::named(
                *name,
                arguments
                    .iter()
                    .map(|ty| self.surface_type(ty, variables))
                    .collect(),
            ),
            h::Type::Variable(name) => *variables
                .entry(*name)
                .or_insert_with(|| self.env.infer.fresh()),
            // The type of a hole is inferred from the clauses and then
            // generalized.
            h::Type::Hole => self.env.infer.fresh(),
            h::Type::Function(parameters, arrow, result) => Ty::function(
                parameters
                    .iter()
                    .map(|ty| self.surface_type(ty, variables))
                    .collect(),
                *arrow,
                self.surface_type(result, variables),
            ),
            // Each `*` stands for a type of its own.
            h::Type::Variants(constructors, open) => Ty::variants(
                constructors
                    .iter()
                    .map(|constructor| {
                        (
                            constructor.name,
                            constructor
                                .fields
                                .iter()
                                .map(|ty| self.surface_type(ty, variables))
                                .collect(),
                        )
                    })
                    .collect(),
                open.then(|| self.env.infer.fresh()),
            ),
            h::Type::Record(fields, open) => Ty::record(
                fields
                    .iter()
                    .map(|(name, ty)| (*name, self.surface_type(ty, variables)))
                    .collect(),
                open.then(|| self.env.infer.fresh()),
            ),
            h::Type::Tuple(members) => Ty::tuple(
                members
                    .iter()
                    .map(|ty| self.surface_type(ty, variables))
                    .collect(),
            ),
        }
    }

    pub(super) fn validate_literal_protocols(&self, program: &n::Program) -> Result<(), PassError> {
        let Some(module) = program.functions.first().map(|function| function.module) else {
            return Ok(());
        };
        let nat = Ty::named(self.prelude.nat, Vec::new());
        let int = Ty::named(self.prelude.int, Vec::new());
        // An integer numeral is the value in the `Ok` that `from_nat` returns.
        // A negative numeral also needs `neg`.
        let narrows = |ty: Ty| match ty.view() {
            View::Function([parameter_ty], return_ty) => {
                *parameter_ty == nat
                    && matches!(return_ty.view(), View::Named(result, [ok, _])
                        if result == self.prelude.result && *ok == int)
            }
            _ => false,
        };
        let negates = |ty: Ty| ty == Ty::function(vec![int], Arrow::Pure, int);
        let defined = |function: Symbol| self.env.values.get(&function).map(|scheme| scheme.ty);
        let missing = if !defined(self.prelude.int_from_nat).is_some_and(narrows) {
            "Int.from_nat : Nat -> Result(Int, e)"
        } else if !defined(self.prelude.int_neg).is_some_and(negates) {
            "Int.neg : Int -> Int"
        } else {
            return Ok(());
        };
        let site = super::ModuleSite {
            module,
            span: Span::default(),
        };
        Err(defect(format!("the prelude does not define `{missing}`")).at(site))
    }
}

/// Finds a type with a function where a signature can't have one. Only a
/// parameter can be a function, either of the definition or of a member that
/// its `where` requires.
fn misplaced_function(
    module: ModuleId,
    signature: &h::SignatureDecl,
    symbols: &Symbols,
) -> Option<PassError> {
    let name = symbols.text(signature.spelling);
    let own = Misplaced::find(&signature.parameters, &signature.result);
    if let Some(misplaced) = own {
        let written = match &signature.source {
            h::SignatureSource::Written {
                parameters, result, ..
            } => match misplaced.place {
                Place::Parameter(at) => parameters.get(at),
                Place::Result => Some(result),
            },
            h::SignatureSource::Expect | h::SignatureSource::Implied => None,
        };
        let span = written.copied().unwrap_or(signature.span);
        return Some(misplaced.message(name).at(module, span));
    }
    let (at, message) = signature
        .constraints
        .iter()
        .enumerate()
        .find_map(|(at, constraint)| {
            let h::Constraint::Member {
                variable,
                member,
                ty: h::Type::Function(parameters, _, result),
                ..
            } = constraint
            else {
                return None;
            };
            let misplaced = Misplaced::find(parameters, result)?;
            let name = format!("{}.{}", symbols.text(*variable), symbols.text(*member));
            Some((at, misplaced.message(&name)))
        })?;
    let written = match &signature.source {
        h::SignatureSource::Written { constraints, .. } => constraints.get(at),
        h::SignatureSource::Expect | h::SignatureSource::Implied => None,
    };
    let span = written.copied().unwrap_or(signature.span);
    Some(message.at(module, span))
}

struct Misplaced {
    place: Place,
    is_function: bool,
}

#[derive(Clone, Copy)]
enum Place {
    Parameter(usize),
    Result,
}

impl Misplaced {
    fn find(parameters: &[h::Type], result: &h::Type) -> Option<Self> {
        let parameter = parameters.iter().position(|ty| !passable(ty));
        let (place, ty) = match parameter {
            Some(at) => (Place::Parameter(at), &parameters[at]),
            None if first_order(result) => return None,
            None => (Place::Result, result),
        };
        Some(Self {
            place,
            is_function: matches!(ty, h::Type::Function(..)),
        })
    }

    /// `name` is the definition or the member that has the type.
    fn message(&self, name: &str) -> Message {
        match (self.place, self.is_function) {
            (Place::Parameter(_), true) => function_values::returned_by_callback(),
            (Place::Parameter(_), false) => function_values::in_parameter(name),
            (Place::Result, true) => function_values::returned(name),
            (Place::Result, false) => function_values::in_result(name),
        }
    }
}

fn has_open_row(ty: &h::Type) -> bool {
    matches!(ty, h::Type::Variants(_, true) | h::Type::Record(_, true)) || rest_inside(ty)
}

fn rest_inside(ty: &h::Type) -> bool {
    ty.children().into_iter().any(has_open_row)
}
