//! [`lower_package_to_barb`] emits Barb from a pattern-compiled program.
//!
//! Pattern compilation has already resolved source patterns and clause
//! selection, so lowering can work directly from decisions.

#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use rustc_hash::FxHashMap as HashMap;
use std::collections::BTreeSet;

use barb::{Atom, Builder, CtorId, FnId, TypeId};

use crate::Symbol;
use crate::blessed::PreludeIds;
use crate::context::Context;
use crate::diagnostic::{Defect, LocateDefect, PassError, StepError, defect};
use crate::first_order::{Expr, ExprKind};
use crate::hir::LocalId;
use crate::pattern_compile::{self as p, Decision, Unpack, Value};
use crate::specialize::{self, Connective, FunctionKey, Type, TypeKind};

#[cfg(test)]
fn program(checked: &crate::Checked, entry: Symbol) -> Result<barb::Program, PassError> {
    let cx = &checked.cx;
    let mut functions = checked.program.functions.iter();
    let entry = functions.find(|function| function.name == entry).unwrap();
    let specialized = specialize::monomorphize_from_entry(&checked.program, cx, entry)?;
    crate::second_class::check(&specialized, &checked.program, cx)?;
    let program = crate::callbacks::lower(specialized)?;
    let program = p::compile(program, cx)?;
    Lowerer::new(program, cx)?.lower()
}

/// The Barb entry preserves the source `main!` and its host parameter.
///
/// # Errors
/// Reports Barb construction failures.
pub(crate) fn lower_package_to_barb(
    program: p::Program,
    cx: &Context,
    source_locations: bool,
) -> Result<barb::Program, PassError> {
    let mut lowerer = Lowerer::new(program, cx)?;
    lowerer.source_locations = source_locations;
    lowerer.lower()
}

pub(crate) struct Definition {
    pub(crate) program: barb::Program,
    pub(crate) function: FnId,
    pub(crate) constructors: HashMap<CtorId, Symbol>,
}

pub(crate) fn lower_definition(program: p::Program, cx: &Context) -> Result<Definition, PassError> {
    let mut lowerer = Lowerer::new(program, cx)?;
    let function = lowerer.emit()?;
    let constructors = lowerer
        .constructor_ids
        .iter()
        .map(|((name, _), id)| (*id, *name))
        .collect();
    Ok(Definition {
        program: lowerer.output,
        function,
        constructors,
    })
}

struct Widening {
    constructor: Option<Symbol>,
    fields: Vec<FieldWidening>,
}

struct FieldWidening {
    source: Type,
    target: Type,
}

fn pair_fields(source: Vec<Type>, target: impl IntoIterator<Item = Type>) -> Vec<FieldWidening> {
    source
        .into_iter()
        .zip(target)
        .map(|(source, target)| FieldWidening { source, target })
        .collect()
}

struct Lowerer<'a> {
    cx: &'a Context,
    prelude: &'a PreludeIds,
    program: p::Program,
    types: BTreeSet<Type>,
    unexpanded: Vec<Type>,
    type_ids: HashMap<Type, TypeId>,
    constructor_ids: HashMap<(Symbol, Type), CtorId>,
    record_constructor_ids: HashMap<Type, CtorId>,
    record_wrappers: HashMap<Type, Type>,
    function_ids: HashMap<FunctionKey, FnId>,
    widenings: BTreeSet<(Type, Type)>,
    widen_ids: HashMap<(Type, Type), FnId>,
    /// Each unreachable list split has a helper with result type `[]`.
    unreachables: BTreeSet<Type>,
    unreachable_ids: HashMap<Type, FnId>,
    /// Comparisons are absent unless the program matches a numeral.
    numerals: Option<Numerals>,
    output: barb::Program,
    source_locations: bool,
}

impl<'a> Lowerer<'a> {
    fn new(program: p::Program, cx: &'a Context) -> Result<Self, PassError> {
        let mut lowerer = Self {
            cx,
            prelude: &cx.prelude,
            program,
            types: BTreeSet::new(),
            unexpanded: Vec::new(),
            type_ids: HashMap::default(),
            constructor_ids: HashMap::default(),
            record_constructor_ids: HashMap::default(),
            record_wrappers: HashMap::default(),
            function_ids: HashMap::default(),
            widenings: BTreeSet::new(),
            widen_ids: HashMap::default(),
            unreachables: BTreeSet::new(),
            unreachable_ids: HashMap::default(),
            numerals: None,
            output: barb::Program::default(),
            source_locations: false,
        };
        lowerer.discover()?;
        Ok(lowerer)
    }

    fn lower(mut self) -> Result<barb::Program, PassError> {
        self.emit()?;
        Ok(self.output)
    }

    fn emit(&mut self) -> Result<FnId, PassError> {
        let entry = self
            .program
            .entry
            .clone()
            .expect("only an application, which has an entry, is lowered to Barb");
        let mut functions = self.program.functions.iter();
        let site = functions
            .find(|function| function.key == entry)
            .expect("an entry is one of its program's functions")
            .site;
        self.define(&entry).or_defect_at(site)
    }

    fn define(&mut self, entry: &FunctionKey) -> Result<FnId, Defect> {
        self.declare_types();
        self.define_types()?;
        self.declare_functions();
        self.define_functions();
        self.define_widenings()?;
        self.define_unreachables();
        // Barb validation failures indicate a compiler bug.
        let entry = self.function_ids[entry];
        self.output.set_entry(entry);
        Ok(entry)
    }

    fn discover(&mut self) -> Result<(), PassError> {
        let functions = std::mem::take(&mut self.program.functions);
        let found = functions
            .iter()
            .try_for_each(|function| self.discover_in(function).or_defect_at(function.site));
        self.program.functions = functions;
        found
    }

    fn discover_in(&mut self, function: &p::Function) -> Result<(), StepError> {
        let result = function.key.signature.result;
        for parameter in &function.key.signature.parameters {
            self.collect_type(*parameter)?;
        }
        self.collect_type(result)?;
        if let p::Definition::Body(decision) = &function.definition {
            self.collect_decision(decision, result)?;
        }
        // A declared type can introduce more declared types through its fields.
        while let Some(ty) = self.unexpanded.pop() {
            let TypeKind::Named(name, _) = ty.kind() else {
                continue;
            };
            let constructors = ty.constructors(&self.program.data, &self.cx.symbols)?;
            for (_, fields) in &constructors {
                for field in fields {
                    self.collect_type(*field)?;
                }
            }
            if self.program.data[name].wrapper.is_some()
                && let [(_, fields)] = constructors.as_slice()
                && let [field] = fields.as_slice()
                && matches!(field.kind(), TypeKind::Record(_))
            {
                self.record_wrappers.insert(ty, *field);
            }
        }
        Ok(())
    }

    fn collect_decision(
        &mut self,
        decision: &Decision,
        result_type: Type,
    ) -> Result<(), StepError> {
        match decision {
            Decision::Body { body, .. } => self.collect_body(body, result_type)?,
            Decision::Match { owner, arms, .. } => {
                self.collect_type(*owner)?;
                for arm in arms {
                    self.collect_decision(&arm.decision, result_type)?;
                }
            }
            Decision::Record {
                owner, decision, ..
            } => {
                self.collect_type(*owner)?;
                self.collect_decision(decision, result_type)?;
            }
            Decision::Let {
                subject, decision, ..
            } => {
                self.collect_body(subject, result_type)?;
                self.collect_decision(decision, result_type)?;
            }
            Decision::Guard {
                condition,
                otherwise,
                matched: yes,
                ..
            } => {
                self.collect_body(condition, result_type)?;
                self.collect_decision(otherwise, result_type)?;
                self.collect_decision(yes, result_type)?;
            }
            Decision::Numeral {
                equal, otherwise, ..
            } => {
                self.collect_type(Type::named(self.prelude.bool_, Vec::new()))?;
                self.collect_decision(equal, result_type)?;
                self.collect_decision(otherwise, result_type)?;
            }
            Decision::Split { decision, .. } => {
                self.collect_type(Type::named(self.prelude.nat, Vec::new()))?;
                self.collect_decision(decision, result_type)?;
            }
            Decision::Unreachable { ty, .. } => {
                self.collect_type(Type::empty())?;
                self.unreachables.insert(*ty);
            }
        }
        Ok(())
    }

    fn collect_body(&mut self, body: &p::Body, result_type: Type) -> Result<(), StepError> {
        for binding in &body.bindings {
            match &binding.value {
                p::Bound::Value(value) => self.collect_expr(value, result_type)?,
                p::Bound::Match { subject, decision } => {
                    self.collect_expr(subject, result_type)?;
                    self.collect_decision(decision, result_type)?;
                }
                p::Bound::If { condition, yes, no } => {
                    self.collect_expr(condition, result_type)?;
                    self.collect_body(yes, result_type)?;
                    self.collect_body(no, result_type)?;
                }
            }
        }
        Ok(self.collect_expr(&body.result, result_type)?)
    }

    fn collect_expr(&mut self, expression: &Expr, result_type: Type) -> Result<(), PassError> {
        self.collect_within(expression, result_type)
            .or_defect_at(expression.site())
    }

    fn collect_within(&mut self, expression: &Expr, result_type: Type) -> Result<(), StepError> {
        self.collect_type(expression.ty)?;
        match &expression.kind {
            ExprKind::Function(_, never)
            | ExprKind::ConstructorFunction(_, never)
            | ExprKind::Invoke(.., never)
            | ExprKind::Lambda(.., never) => never.absurd(),
            ExprKind::Block(_) => unreachable!("pattern compiling takes a block's bindings out"),
            ExprKind::If(..) | ExprKind::Is(..) | ExprKind::Match(..) => {
                unreachable!("pattern compiling binds each `if` on its own")
            }
            ExprKind::Local(_) | ExprKind::Natural(_) | ExprKind::Bytes(_) => {}
            ExprKind::Construct(_, fields) | ExprKind::DirectCall(_, fields) => {
                for field in fields {
                    self.collect_expr(field, result_type)?;
                }
            }
            ExprKind::Connective(_, left, right) => {
                self.collect_expr(left, result_type)?;
                self.collect_expr(right, result_type)?;
            }
            ExprKind::Record(fields) => {
                for (_, field) in fields {
                    self.collect_expr(field, result_type)?;
                }
            }
            ExprKind::Tuple(members) => {
                for member in members {
                    self.collect_expr(member, result_type)?;
                }
            }
            ExprKind::Update(base, fields) => {
                self.collect_expr(base, result_type)?;
                for (_, field) in fields {
                    self.collect_expr(field, result_type)?;
                }
            }
            ExprKind::Project(receiver, _) => self.collect_expr(receiver, result_type)?,
            ExprKind::Return(value) => self.collect_expr(value, result_type)?,
            // An early `Err` may need widening to the function's result type.
            ExprKind::Try(value) => {
                self.collect_expr(value, result_type)?;
                if let (TypeKind::Named(_, taken), TypeKind::Named(_, result_types)) =
                    (value.ty.kind(), result_type.kind())
                    && let ([_, from], [_, to]) = (taken.as_slice(), result_types.as_slice())
                {
                    self.collect_type(result_type)?;
                    self.collect_widening(*from, *to)?;
                }
            }
            ExprKind::Widen(value) => {
                self.collect_expr(value, result_type)?;
                self.collect_widening(value.ty, expression.ty)?;
            }
        }
        Ok(())
    }

    fn collect_widening(&mut self, from: Type, to: Type) -> Result<(), Defect> {
        if from == to || !self.widenings.insert((from, to)) {
            return Ok(());
        }
        self.collect_type(from)?;
        self.collect_type(to)?;
        for FieldWidening { source, target } in self
            .widening_fields(from, to)?
            .into_iter()
            .flat_map(|widening| widening.fields)
        {
            self.collect_widening(source, target)?;
        }
        Ok(())
    }

    fn widening_fields(&self, from: Type, to: Type) -> Result<Vec<Widening>, Defect> {
        if let (Some(source), Some(target)) = (from.members(), to.members()) {
            return Ok(vec![Widening {
                constructor: None,
                fields: pair_fields(source, target),
            }]);
        }
        let target = to.constructors(&self.program.data, &self.cx.symbols)?;
        from.constructors(&self.program.data, &self.cx.symbols)?
            .into_iter()
            .map(|(constructor, fields)| {
                let (_, widened) = target
                    .iter()
                    .find(|(found, _)| *found == constructor)
                    .ok_or_else(|| {
                        defect("a widened type lacks one of its source's constructors")
                    })?;
                Ok(Widening {
                    constructor: Some(constructor),
                    fields: pair_fields(fields, widened.iter().copied()),
                })
            })
            .collect()
    }

    fn collect_type(&mut self, ty: Type) -> Result<(), Defect> {
        if !self.types.insert(ty) {
            return Ok(());
        }
        match ty.kind() {
            TypeKind::Named(name, _) => {
                if !self.program.data.contains_key(name) {
                    return Err(defect(format!(
                        "type `{}` has no data declaration",
                        self.cx.symbols.text(*name)
                    )));
                }
                self.unexpanded.push(ty);
            }
            TypeKind::Function(..) => {
                return Err(defect(
                    "a function is never a value once its callbacks are specialized",
                ));
            }
            TypeKind::Variants(tags) => {
                for field in tags.iter().flat_map(|(_, fields)| fields) {
                    self.collect_type(*field)?;
                }
            }
            TypeKind::Record(fields) => {
                for (_, field) in fields {
                    self.collect_type(*field)?;
                }
            }
            TypeKind::Tuple(members) => {
                for member in members {
                    self.collect_type(*member)?;
                }
            }
        }
        Ok(())
    }

    fn declare_types(&mut self) {
        for ty in &self.types {
            let name = type_name(*ty, &self.cx.symbols);
            let id = if matches!(
                ty.kind(),
                TypeKind::Variants(_) | TypeKind::Record(_) | TypeKind::Tuple(_)
            ) {
                self.output.declare_inline_type(&name)
            } else {
                self.output.declare_type(&name)
            };
            self.type_ids.insert(*ty, id);
        }
    }

    fn define_types(&mut self) -> Result<(), Defect> {
        let types: Vec<_> = self.types.iter().copied().collect();
        for ty in types {
            let id = self.type_ids[&ty];
            match ty.kind() {
                TypeKind::Named(_, _) if self.record_wrappers.contains_key(&ty) => {
                    self.define_record_wrapper(ty, id);
                }
                TypeKind::Named(_, _) | TypeKind::Variants(_) => {
                    let constructors = ty.constructors(&self.program.data, &self.cx.symbols)?;
                    let variants: Vec<_> = constructors
                        .iter()
                        .map(|(name, fields)| {
                            (
                                self.cx.symbols.spelling(*name).to_owned(),
                                fields
                                    .iter()
                                    .map(|field| self.type_ids[field])
                                    .collect::<Vec<_>>(),
                            )
                        })
                        .collect();
                    let borrowed: Vec<_> = variants
                        .iter()
                        .map(|(name, fields)| barb::constructor(name.as_str(), fields))
                        .collect();
                    self.output.define_type(id, &borrowed);
                    for (tag, (name, _)) in constructors.iter().enumerate() {
                        let tag = u32::try_from(tag).expect("a sane constructor count");
                        self.constructor_ids
                            .insert((*name, ty), self.output.ctor_at(id, tag));
                    }
                }
                TypeKind::Record(fields) => {
                    let fields = self.named_fields(fields);
                    self.output
                        .define_fields(id, &[barb::constructor("Record", fields.as_slice())]);
                    self.record_constructor_ids
                        .insert(ty, self.output.ctor_at(id, 0));
                }
                TypeKind::Tuple(members) => {
                    let members: Vec<_> =
                        members.iter().map(|member| self.type_ids[member]).collect();
                    self.output
                        .define_type(id, &[barb::constructor("Tuple", members.as_slice())]);
                    self.record_constructor_ids
                        .insert(ty, self.output.ctor_at(id, 0));
                }
                TypeKind::Function(..) => {
                    unreachable!("type collection must exclude function types")
                }
            }
        }
        let nat = Type::named(self.prelude.nat, Vec::new());
        if let Some(&nat) = self.type_ids.get(&nat) {
            self.output
                .intern_number(nat, 0)
                .map_err(|cause| defect(cause.to_string()))?;
        }
        Ok(())
    }

    fn named_fields(&self, fields: &[(Symbol, Type)]) -> Vec<barb::Field<'a>> {
        fields
            .iter()
            .map(|(name, ty)| barb::Field::of(self.type_ids[ty]).named(self.cx.symbols.text(*name)))
            .collect()
    }

    /// The target finds startup values by their field names on `Host`.
    fn define_record_wrapper(&mut self, ty: Type, id: TypeId) {
        let TypeKind::Named(name, _) = ty.kind() else {
            unreachable!("a record wrapper is a named type")
        };
        let TypeKind::Record(fields) = self.record_wrappers[&ty].kind() else {
            unreachable!("record wrappers map to record types")
        };
        let fields = self.named_fields(fields);
        let wrapper = self.program.data[name]
            .wrapper
            .as_ref()
            .expect("a record wrapper")
            .constructor;
        let spelled = self.cx.symbols.spelling(wrapper).to_owned();
        self.output
            .define_fields(id, &[barb::constructor(spelled.as_str(), &fields)]);
        self.constructor_ids
            .insert((wrapper, ty), self.output.ctor_at(id, 0));
    }

    fn declare_functions(&mut self) {
        for function in &self.program.functions {
            let parameters = &function.key.signature.parameters;
            let result = function.key.signature.result;
            let parameters: Vec<_> = parameters
                .iter()
                .enumerate()
                .map(|(index, parameter)| (format!("v{index}"), self.type_ids[parameter]))
                .collect();
            let borrowed: Vec<_> = parameters
                .iter()
                .map(|(name, ty)| barb::parameter(name.as_str(), *ty))
                .collect();
            let result = self.type_ids[&result];
            let name = function_name(&function.key, &self.cx.symbols);
            let id = self.output.declare_named(&name, &borrowed, result);
            if self.source_locations {
                let site = function.site;
                let location = self.cx.location(site.module, site.span);
                self.output
                    .note_definition(id, &source_name(&location), location.line);
            }
            if let p::Definition::External(provider) = function.definition {
                let provider = self.cx.symbols.text(provider);
                self.output.set_external_symbol(id, provider);
            }
            self.function_ids.insert(function.key.clone(), id);
        }
        for (from, to) in &self.widenings {
            let id = self
                .output
                .declare("widen", &[self.type_ids[from]], self.type_ids[to]);
            self.widen_ids.insert((*from, *to), id);
        }
        for list in &self.unreachables {
            let id = self.output.declare(
                "unreachable",
                &[self.type_ids[list]],
                self.type_ids[&Type::empty()],
            );
            self.unreachable_ids.insert(*list, id);
        }
    }

    /// The self-call never returns, so its `[]` fits any result type.
    /// The split list is unknown on this path, so constant folding skips it.
    fn define_unreachables(&mut self) {
        for id in self.unreachable_ids.values().copied() {
            self.output
                .define(id, |builder, parameters| builder.call(id, parameters));
        }
    }

    fn define_widenings(&mut self) -> Result<(), Defect> {
        let widenings: Vec<_> = self.widenings.iter().copied().collect();
        for (from, to) in widenings {
            let plan = self.widening_fields(from, to)?;
            let id = self.widen_ids[&(from, to)];
            let context = EmitContext {
                type_ids: &self.type_ids,
                constructor_ids: &self.constructor_ids,
                record_constructor_ids: &self.record_constructor_ids,
                record_wrappers: &self.record_wrappers,
                function_ids: &self.function_ids,
                widen_ids: &self.widen_ids,
                unreachable_ids: &self.unreachable_ids,
                prelude: self.prelude,
                numerals: self.numerals,
                result_type: &to,
                source: None,
            };
            self.output.define(id, |builder, parameters| {
                builder.match_(
                    parameters[0],
                    context.type_ids[&from],
                    |builder, built, fields| {
                        let widening = plan
                            .iter()
                            .find(|widening| {
                                widening.constructor.is_none_or(|constructor| {
                                    context.constructor_ids[&(constructor, from)] == built
                                })
                            })
                            .expect("the plan has every constructor of its source");
                        let fields = match widening.constructor {
                            Some(_) => context.arm_fields(builder, from, fields),
                            None => fields.to_vec(),
                        };
                        let widened: Vec<_> = fields
                            .iter()
                            .zip(&widening.fields)
                            .map(|(field, FieldWidening { source, target })| {
                                context.widen(builder, *field, *source, *target)
                            })
                            .collect();
                        match widening.constructor {
                            Some(constructor) => {
                                context.construct(builder, constructor, to, &widened)
                            }
                            None => builder.con(context.record_constructor_ids[&to], &widened),
                        }
                    },
                )
            });
        }
        Ok(())
    }

    fn define_functions(&mut self) {
        let functions = std::mem::take(&mut self.program.functions);
        for function in functions {
            let p::Definition::Body(decision) = function.definition else {
                continue;
            };
            if decision.tests_numerals() && self.numerals.is_none() {
                self.numerals = Some(self.define_numerals());
            }
            let function_id = self.function_ids[&function.key];
            let result_type = &function.key.signature.result;
            let context = EmitContext {
                type_ids: &self.type_ids,
                constructor_ids: &self.constructor_ids,
                record_constructor_ids: &self.record_constructor_ids,
                record_wrappers: &self.record_wrappers,
                function_ids: &self.function_ids,
                widen_ids: &self.widen_ids,
                unreachable_ids: &self.unreachable_ids,
                prelude: self.prelude,
                numerals: self.numerals,
                result_type,
                source: self.source_locations.then_some(Source {
                    cx: self.cx,
                    function: function_id,
                }),
            };
            self.output.define(function_id, |builder, parameters| {
                let values = parameters
                    .iter()
                    .enumerate()
                    .map(|(index, atom)| {
                        (Value(u32::try_from(index).expect("a sane arity")), *atom)
                    })
                    .collect();
                emit_decision(&context, builder, &decision, &values, &HashMap::default())
            });
        }
    }

    /// These definitions use the comparison forms recognized by Barb.
    fn define_numerals(&mut self) -> Numerals {
        let nat_ty = Type::named(self.prelude.nat, Vec::new());
        let bool_ty = Type::named(self.prelude.bool_, Vec::new());
        let (nat, bool_) = (self.type_ids[&nat_ty], self.type_ids[&bool_ty]);
        let yes = self.constructor_ids[&(self.prelude.bool_true, bool_ty)];
        let no = self.constructor_ids[&(self.prelude.bool_false, bool_ty)];
        let equals = self.output.declare("numeral.equals", &[nat, nat], bool_);
        self.output.define(equals, |b, args| {
            let other = args[1];
            b.match_(args[0], nat, |b, _, fields| {
                let first = fields.first().copied();
                b.match_(other, nat, |b, _, rest| match (first, rest.first()) {
                    (None, None) => b.con(yes, &[]),
                    (Some(a), Some(&c)) => b.call(equals, &[a, c]),
                    _ => b.con(no, &[]),
                })
            })
        });
        let less = self.output.declare("numeral.less", &[nat, nat], bool_);
        self.output.define(less, |b, args| {
            let first = args[0];
            b.match_(args[1], nat, |b, _, rest| match rest.first().copied() {
                None => b.con(no, &[]),
                Some(c) => b.match_(first, nat, |b, _, fields| match fields.first() {
                    None => b.con(yes, &[]),
                    Some(&a) => b.call(less, &[a, c]),
                }),
            })
        });
        let within = self
            .output
            .declare("numeral.within", &[nat, nat, nat], bool_);
        self.output.define(within, |b, args| {
            let below = b.call(less, &[args[0], args[1]]);
            b.match_(below, bool_, |b, constructor, _| {
                if constructor == yes {
                    b.con(no, &[])
                } else {
                    b.call(less, &[args[0], args[2]])
                }
            })
        });
        Numerals {
            equals,
            less,
            within,
        }
    }
}

#[derive(Clone, Copy)]
struct Numerals {
    equals: FnId,
    less: FnId,
    within: FnId,
}

struct Source<'a> {
    cx: &'a Context,
    function: FnId,
}

fn source_name(location: &crate::diagnostic::Location) -> std::borrow::Cow<'_, str> {
    location
        .path
        .file_name()
        .unwrap_or(location.path.as_os_str())
        .to_string_lossy()
}

struct EmitContext<'a> {
    type_ids: &'a HashMap<Type, TypeId>,
    constructor_ids: &'a HashMap<(Symbol, Type), CtorId>,
    record_constructor_ids: &'a HashMap<Type, CtorId>,
    record_wrappers: &'a HashMap<Type, Type>,
    function_ids: &'a HashMap<FunctionKey, FnId>,
    widen_ids: &'a HashMap<(Type, Type), FnId>,
    unreachable_ids: &'a HashMap<Type, FnId>,
    prelude: &'a PreludeIds,
    numerals: Option<Numerals>,
    /// The function's result type is the destination for a propagated `Err`.
    result_type: &'a Type,
    source: Option<Source<'a>>,
}

impl EmitContext<'_> {
    fn note_expression(&self, builder: &mut Builder<'_>, value: Atom, expression: &Expr) {
        if let Some(source) = &self.source {
            let site = expression.site();
            let location = source.cx.location(site.module, site.span);
            builder.note_expression(
                source.function,
                value,
                &source_name(&location),
                location.line,
            );
        }
    }

    fn widen(&self, builder: &mut Builder<'_>, value: Atom, from: Type, to: Type) -> Atom {
        if from == to {
            return value;
        }
        builder.call(self.widen_ids[&(from, to)], &[value])
    }

    fn construct(
        &self,
        builder: &mut Builder<'_>,
        constructor: Symbol,
        ty: Type,
        fields: &[Atom],
    ) -> Atom {
        let id = self.constructor_ids[&(constructor, ty)];
        let Some(record) = self.record_wrappers.get(&ty) else {
            return builder.con(id, fields);
        };
        let [record_value] = fields else {
            unreachable!("a record wrapper is built from one record")
        };
        builder.match_(
            *record_value,
            self.type_ids[record],
            |builder, _, fields| builder.con(id, fields),
        )
    }

    fn arm_fields(&self, builder: &mut Builder<'_>, owner: Type, fields: &[Atom]) -> Vec<Atom> {
        self.record_wrappers.get(&owner).map_or_else(
            || fields.to_vec(),
            |record| vec![builder.con(self.record_constructor_ids[record], fields)],
        )
    }
}

mod emit;
use emit::emit_decision;

fn type_name(ty: Type, symbols: &crate::Symbols) -> String {
    match ty.kind() {
        TypeKind::Named(name, arguments) if arguments.is_empty() => {
            symbols.spelling(*name).to_owned()
        }
        TypeKind::Named(name, arguments) => format!(
            "{}<{}>",
            symbols.spelling(*name),
            arguments
                .iter()
                .map(|argument| type_name(*argument, symbols))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        TypeKind::Function(signature) => format!(
            "({}) -> {}",
            signature
                .parameters
                .iter()
                .map(|parameter| type_name(*parameter, symbols))
                .collect::<Vec<_>>()
                .join(", "),
            type_name(signature.result, symbols)
        ),
        TypeKind::Variants(tags) => format!(
            "[{}]",
            tags.iter()
                .map(|(label, fields)| if fields.is_empty() {
                    symbols.text(*label).to_owned()
                } else {
                    format!(
                        "{}({})",
                        symbols.text(*label),
                        fields
                            .iter()
                            .map(|field| type_name(*field, symbols))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                })
                .collect::<Vec<_>>()
                .join(" ")
        ),
        TypeKind::Tuple(members) => format!(
            "({})",
            members
                .iter()
                .map(|member| type_name(*member, symbols))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        TypeKind::Record(fields) => format!(
            "{{{}}}",
            fields
                .iter()
                .map(|(name, ty)| format!(
                    "{}: {}",
                    symbols.spelling(*name),
                    type_name(*ty, symbols)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

fn function_name(key: &FunctionKey, symbols: &crate::Symbols) -> String {
    let name = symbols.spelling(key.name);
    match key.instance {
        specialize::Instance::Lambda(_) => format!("lambda in {name}"),
        specialize::Instance::Join(_) => format!("{name}, going on"),
        specialize::Instance::Written | specialize::Instance::Called(_) => name.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn checked_example(name: &str) -> crate::Checked {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("examples")
            .join(name);
        crate::checked_for_test(&entry)
    }

    /// The example's own definition spelled `suffix`, not the standard
    /// library's.
    fn named(checked: &crate::Checked, suffix: &str) -> Symbol {
        checked
            .program
            .functions
            .iter()
            .map(|function| function.name)
            .find(|symbol| {
                let text = checked.cx.symbols.text(*symbol);
                text.ends_with(suffix) && !text.starts_with("Mstd_")
            })
            .unwrap()
    }

    #[test]
    fn lowers_literals() {
        let checked = checked_example("literals.fn");
        for suffix in ["$$natural", "$$integer", "$$text"] {
            let entry = named(&checked, suffix);
            let program = program(&checked, entry).unwrap();
            barb::test_support::validate(&program).unwrap();
            if suffix == "$$text" {
                // Text is a wrapper around a sequence, which is all a
                // backend needs to hold it as bytes.
                let text = program.function(program.entry()).result;
                let bytes = barb::single_field(&program, text).unwrap().field;
                assert!(matches!(
                    barb::type_shape(&program, bytes),
                    barb::TypeShape::Sequence { .. }
                ));
            }
        }
    }

    #[test]
    fn preserves_host_entry() {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/main.fn");
        let loaded =
            crate::modules::load_program(&entry, crate::standard_path(), &crate::test_host())
                .unwrap();
        let main = crate::host::Main::find_in(&loaded).unwrap().unwrap();
        let crate::Checked {
            program: mut typed,
            mut cx,
        } = crate::checked_for_test(&entry);
        let entry = crate::host::start(&mut typed, &mut cx, &main).unwrap();
        let specialized = specialize::monomorphize_package(&typed, &cx, Some(entry)).unwrap();
        crate::second_class::check(&specialized, &typed, &cx).unwrap();
        let program = crate::callbacks::lower(specialized).unwrap();
        let program = p::compile(program, &cx).unwrap();
        let mut program = lower_package_to_barb(program, &cx, false).unwrap();
        barb::test_support::schedule(&mut program);
        let rendered = program.render();
        // The entry is the host's `start!` of `main!`, both inlined into it, and
        // only the system's `exit!` is defined elsewhere. What the machine tier
        // makes of it is the driver's test.
        assert!(rendered.contains("start main!() -> [] ="), "{rendered}");
        assert!(
            rendered.contains("\nexit!(v0: U8) -> [] = <elsewhere>"),
            "{rendered}"
        );
        assert!(!rendered.contains('$'));
    }

    #[test]
    fn folds_division_and_remainder() {
        let checked = checked_example("arithmetic.fn");
        for (suffix, expected) in [("$$natural_arithmetic", 14), ("$$signed_arithmetic", 8)] {
            let entry = named(&checked, suffix);
            let mut program = program(&checked, entry).unwrap();
            barb::test_support::schedule(&mut program);
            barb::test_support::validate(&program).unwrap();
            let body = program.function(program.entry()).body().unwrap();
            let barb::Expr::Static(value) = program.expr(body.tail) else {
                panic!("{suffix} did not fold\n{}", program.render());
            };
            let barb::ConstantView::Natural(value) = program.constant(value).view() else {
                panic!("{suffix} did not return a natural");
            };
            assert_eq!(value.try_u64(), Ok(expected));
        }
    }

    #[test]
    fn specializes_callbacks() {
        let checked = checked_example("utilities.fn");
        for suffix in ["$$mapped", "$$combined", "$$signed_sum"] {
            let entry = named(&checked, suffix);
            let program = program(&checked, entry).unwrap();
            barb::test_support::validate(&program).unwrap();
        }
        let choose = named(&checked, "$$choose");
        assert!(program(&checked, choose).is_err());

        let checked = checked_example("lowering.fn");
        for suffix in [
            "$$multi_specialized",
            "$$mapped_global",
            "$$mapped_capture",
            "$$wrapped",
            "$$wrapped_each",
            "$$guarded_entry",
            "$$record_entry",
        ] {
            let entry = named(&checked, suffix);
            let program = program(&checked, entry).unwrap();
            barb::test_support::validate(&program).unwrap();
            if suffix == "$$record_entry" {
                let rendered = program.render();
                assert!(rendered.find("= 22").unwrap() < rendered.find("= 20").unwrap());
            }
        }
    }
}
