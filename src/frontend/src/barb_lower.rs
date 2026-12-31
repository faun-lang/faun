//! Emits Barb from a pattern-compiled program. [`lower_package_to_barb`] is the
//! entry point.
//!
//! Pattern compilation has already turned the clauses and patterns into
//! decisions, which are lowered directly.

#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use rustc_hash::FxHashMap as HashMap;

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
    crate::second_class::check(&specialized, &checked.program, &cx.package, &cx.symbols)?;
    let program = crate::callbacks::lower(specialized)?;
    let program = p::compile(program, cx)?;
    lower_package_to_barb(&program, cx, None)
}

/// Lowers a program to Barb. The program must have an entry.
///
/// # Errors
/// Reports Barb construction failures.
pub(crate) fn lower_package_to_barb(
    program: &p::Program,
    cx: &Context,
    written: Option<Definitions>,
) -> Result<barb::Program, PassError> {
    Ok(lower(program, cx, written)?.program)
}

pub(crate) struct Definition {
    pub(crate) program: barb::Program,
    pub(crate) constructors: HashMap<CtorId, Symbol>,
}

pub(crate) fn lower_definition(
    program: &p::Program,
    cx: &Context,
) -> Result<Definition, PassError> {
    let lowered = lower(program, cx, None)?;
    let constructors = lowered
        .constructor_ids
        .into_iter()
        .map(|((name, _), id)| (id, name))
        .collect();
    Ok(Definition {
        program: lowered.program,
        constructors,
    })
}

struct Lowered {
    program: barb::Program,
    constructor_ids: HashMap<(Symbol, Type), CtorId>,
}

fn lower(
    program: &p::Program,
    cx: &Context,
    written: Option<Definitions>,
) -> Result<Lowered, PassError> {
    let plan = plan::discover(program, cx)?;
    let declared = declare(program, &plan, cx, written)?;
    Ok(define(declared))
}

struct Declared<'a> {
    functions: &'a [p::Function],
    bindings: Bindings<'a>,
    output: barb::Program,
}

fn define(declared: Declared<'_>) -> Lowered {
    let Declared {
        functions,
        bindings,
        mut output,
    } = declared;
    bindings.define_functions(functions, &mut output);
    bindings.define_widenings(&mut output);
    bindings.define_unreachables(&mut output);
    Lowered {
        program: output,
        constructor_ids: bindings.constructor_ids,
    }
}

mod plan;
mod written;
use plan::{FieldWidening, Plan};
pub(crate) use written::Definitions;
use written::Sources;

struct Bindings<'a> {
    cx: &'a Context,
    plan: &'a Plan,
    bodies: &'a p::Bodies,
    type_ids: HashMap<Type, TypeId>,
    constructor_ids: HashMap<(Symbol, Type), CtorId>,
    record_constructor_ids: HashMap<Type, CtorId>,
    function_ids: HashMap<FunctionKey, FnId>,
    widen_ids: HashMap<(Type, Type), FnId>,
    unreachable_ids: HashMap<Type, FnId>,
    /// The functions that compare numerals, if the program matches on a
    /// numeral.
    numerals: Option<Numerals>,
    /// The source locations, if they were requested.
    sources: Option<Sources<'a>>,
}

fn declare<'a>(
    program: &'a p::Program,
    plan: &'a Plan,
    cx: &'a Context,
    written: Option<Definitions>,
) -> Result<Declared<'a>, PassError> {
    let mut output = barb::Program::default();
    let entry = program
        .entry
        .as_ref()
        .expect("only programs with an entry reach Barb");
    let site = program
        .functions
        .iter()
        .find(|function| &function.key == entry)
        .expect("the entry is declared in this program")
        .site;
    let mut bindings = Bindings {
        cx,
        plan,
        sources: written.map(|written| Sources::new(written, cx, output.places().clone())),
        bodies: &program.bodies,
        type_ids: HashMap::default(),
        constructor_ids: HashMap::default(),
        record_constructor_ids: HashMap::default(),
        function_ids: HashMap::with_capacity_and_hasher(
            program.functions.len(),
            rustc_hash::FxBuildHasher,
        ),
        widen_ids: HashMap::default(),
        unreachable_ids: HashMap::default(),
        numerals: None,
    };
    bindings.declare_types(&mut output);
    bindings.define_types(&mut output).or_defect_at(site)?;
    bindings.declare_functions(&program.functions, &mut output);
    bindings.declare_helpers(&mut output);
    output.set_entry(bindings.function_ids[entry]);
    Ok(Declared {
        functions: &program.functions,
        bindings,
        output,
    })
}

impl<'a> Bindings<'a> {
    fn declare_types(&mut self, output: &mut barb::Program) {
        for ty in &self.plan.types {
            let name = type_name(*ty, &self.cx.symbols);
            let id = if matches!(
                ty.kind(),
                TypeKind::Variants(_) | TypeKind::Record(_) | TypeKind::Tuple(_)
            ) {
                output.declare_inline_type(&name)
            } else {
                output.declare_type(&name)
            };
            self.type_ids.insert(*ty, id);
            if let (Some(sources), TypeKind::Named(declared, _)) = (&self.sources, ty.kind()) {
                sources.declare_type(*declared, &name);
            }
        }
    }

    fn define_types(&mut self, output: &mut barb::Program) -> Result<(), Defect> {
        for &ty in &self.plan.types {
            let id = self.type_ids[&ty];
            match ty.kind() {
                TypeKind::Named(_, _) if self.plan.record_wrappers.contains_key(&ty) => {
                    self.define_record_wrapper(ty, id, output);
                }
                TypeKind::Named(_, _) => self.define_variants(ty, &self.plan.named[&ty], output),
                TypeKind::Variants(tags) => self.define_variants(ty, tags, output),
                TypeKind::Record(fields) => {
                    let fields = self.named_fields(fields);
                    output.define_fields(id, &[barb::constructor("Record", fields.as_slice())]);
                    self.record_constructor_ids
                        .insert(ty, output.ctor_at(id, 0));
                }
                TypeKind::Tuple(members) => {
                    let members: Vec<_> =
                        members.iter().map(|member| self.type_ids[member]).collect();
                    output.define_type(id, &[barb::constructor("Tuple", members.as_slice())]);
                    self.record_constructor_ids
                        .insert(ty, output.ctor_at(id, 0));
                }
                TypeKind::Function(..) => {
                    unreachable!("type collection must exclude function types")
                }
            }
        }
        let nat = Type::named(self.cx.prelude.nat, Vec::new());
        if let Some(&nat) = self.type_ids.get(&nat) {
            output
                .intern_number(nat, 0)
                .map_err(|cause| defect(cause.to_string()))?;
        }
        Ok(())
    }

    fn define_variants(
        &mut self,
        ty: Type,
        constructors: &[(Symbol, Vec<Type>)],
        output: &mut barb::Program,
    ) {
        let id = self.type_ids[&ty];
        let variants: Vec<_> = constructors
            .iter()
            .map(|(name, fields)| {
                (
                    self.cx.symbols.spelling(*name),
                    fields
                        .iter()
                        .map(|field| self.type_ids[field])
                        .collect::<Vec<_>>(),
                )
            })
            .collect();
        let borrowed: Vec<_> = variants
            .iter()
            .map(|(name, fields)| barb::constructor(name, fields))
            .collect();
        output.define_type(id, &borrowed);
        for (tag, (name, _)) in constructors.iter().enumerate() {
            let tag = u32::try_from(tag).expect("a sane constructor count");
            self.constructor_ids
                .insert((*name, ty), output.ctor_at(id, tag));
        }
    }

    fn named_fields(&self, fields: &[(Symbol, Type)]) -> Vec<barb::Field<'a>> {
        fields
            .iter()
            .map(|(name, ty)| barb::Field::of(self.type_ids[ty]).named(self.cx.symbols.text(*name)))
            .collect()
    }

    /// The field names must be kept, because the target finds a program's
    /// startup values by the names of the fields of `Host`.
    fn define_record_wrapper(&mut self, ty: Type, id: TypeId, output: &mut barb::Program) {
        let wrapper = &self.plan.record_wrappers[&ty];
        let TypeKind::Record(fields) = wrapper.record.kind() else {
            unreachable!("record wrappers map to record types")
        };
        let fields = self.named_fields(fields);
        let spelled = self.cx.symbols.spelling(wrapper.constructor);
        output.define_fields(id, &[barb::constructor(spelled, &fields)]);
        self.constructor_ids
            .insert((wrapper.constructor, ty), output.ctor_at(id, 0));
    }

    fn declare_functions(&mut self, functions: &[p::Function], output: &mut barb::Program) {
        for function in functions {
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
            let id = output.declare_named(&name, &borrowed, result);
            if let Some(sources) = &self.sources
                && let Some((place, parameters)) = sources.function(&function.key, function.site)
            {
                output.note_definition(id, place, &parameters);
            }
            if self.cx.library.contains(&function.site.module) {
                output.set_in_library(id);
            }
            if let p::Definition::External(routine) = function.definition {
                let provider = self.cx.symbols.text(routine.provider);
                output.set_external_symbol(id, provider);
            }
            let marks = match &function.definition {
                p::Definition::External(routine) => Some(routine.marks),
                p::Definition::Body(_) => self.cx.marked.get(&function.key.name).copied(),
            };
            if let Some(crate::hir::Waits::As(request)) = marks.map(|marks| marks.waits) {
                output.set_request(id, self.cx.symbols.text(request));
            }
            self.function_ids.insert(function.key.clone(), id);
        }
    }

    fn declare_helpers(&mut self, output: &mut barb::Program) {
        for (from, to) in self.plan.widenings.keys() {
            let id = output.declare("widen", &[self.type_ids[from]], self.type_ids[to]);
            self.widen_ids.insert((*from, *to), id);
        }
        for list in &self.plan.unreachables {
            let id = output.declare(
                "unreachable",
                &[self.type_ids[list]],
                self.type_ids[&Type::empty()],
            );
            self.unreachable_ids.insert(*list, id);
        }
        self.numerals = self
            .plan
            .needs_numerals
            .then(|| self.define_numerals(output));
    }

    const fn context(&self, result_type: Type, source: Option<Source<'a>>) -> EmitContext<'_> {
        EmitContext {
            bodies: self.bodies,
            type_ids: &self.type_ids,
            constructor_ids: &self.constructor_ids,
            record_constructor_ids: &self.record_constructor_ids,
            record_wrappers: &self.plan.record_wrappers,
            function_ids: &self.function_ids,
            widen_ids: &self.widen_ids,
            unreachable_ids: &self.unreachable_ids,
            prelude: &self.cx.prelude,
            numerals: self.numerals,
            result_type,
            source,
        }
    }

    /// Each of these definitions calls itself forever. The matched value isn't
    /// known on a path that can't run, so constant folding skips the call.
    fn define_unreachables(&self, output: &mut barb::Program) {
        for id in self.unreachable_ids.values().copied() {
            output.define(id, |builder, parameters| {
                never_returning(builder, id, parameters)
            });
        }
    }

    fn define_widenings(&self, output: &mut barb::Program) {
        for (&(from, to), plan) in &self.plan.widenings {
            let id = self.widen_ids[&(from, to)];
            let context = self.context(to, None);
            output.define(id, |builder, parameters| {
                if plan.is_empty() {
                    return never_returning(builder, id, parameters);
                }
                // The plan and Barb both list the source constructors in tag
                // order.
                let mut cases = plan.iter();
                builder.match_(
                    parameters[0],
                    context.type_ids[&from],
                    |builder, built, fields| {
                        let widening = cases.next().expect("a widening case per constructor");
                        if let Some(name) = widening.constructor {
                            assert_eq!(context.constructor_ids[&(name, from)], built);
                        }
                        let fields = context.arm_fields(builder, from, fields);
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
    }

    fn define_functions(&self, functions: &[p::Function], output: &mut barb::Program) {
        for function in functions {
            let p::Definition::Body(decision) = &function.definition else {
                continue;
            };
            let function_id = self.function_ids[&function.key];
            let source = self.sources.as_ref().map(|sources| Source {
                sources,
                definition: function.key.name,
            });
            let context = self.context(function.key.signature.result, source);
            output.define(function_id, |builder, parameters| {
                emit::function(&context, builder, decision, parameters)
            });
        }
    }

    /// Barb recognizes the comparisons in these definitions.
    fn define_numerals(&self, output: &mut barb::Program) -> Numerals {
        let nat_ty = Type::named(self.cx.prelude.nat, Vec::new());
        let bool_ty = Type::named(self.cx.prelude.bool_, Vec::new());
        let (nat, bool_) = (self.type_ids[&nat_ty], self.type_ids[&bool_ty]);
        let yes = self.constructor_ids[&(self.cx.prelude.bool_true, bool_ty)];
        let no = self.constructor_ids[&(self.cx.prelude.bool_false, bool_ty)];
        let equals = output.declare("numeral.equals", &[nat, nat], bool_);
        output.define(equals, |b, args| {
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
        let less = output.declare("numeral.less", &[nat, nat], bool_);
        output.define(less, |b, args| {
            let first = args[0];
            b.match_(args[1], nat, |b, _, rest| match rest.first().copied() {
                None => b.con(no, &[]),
                Some(c) => b.match_(first, nat, |b, _, fields| match fields.first() {
                    None => b.con(yes, &[]),
                    Some(&a) => b.call(less, &[a, c]),
                }),
            })
        });
        let within = output.declare("numeral.within", &[nat, nat, nat], bool_);
        output.define(within, |b, args| {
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

/// The body of a definition that is never reached. It calls itself and so never
/// returns, which fits any result type.
fn never_returning(builder: &mut Builder<'_>, id: FnId, parameters: &[Atom]) -> Atom {
    builder.call(id, parameters)
}

#[derive(Clone, Copy)]
struct Numerals {
    equals: FnId,
    less: FnId,
    within: FnId,
}

#[derive(Clone, Copy)]
struct Source<'a> {
    sources: &'a Sources<'a>,
    definition: Symbol,
}

struct EmitContext<'a> {
    bodies: &'a p::Bodies,
    type_ids: &'a HashMap<Type, TypeId>,
    constructor_ids: &'a HashMap<(Symbol, Type), CtorId>,
    record_constructor_ids: &'a HashMap<Type, CtorId>,
    record_wrappers: &'a HashMap<Type, plan::RecordWrapper>,
    function_ids: &'a HashMap<FunctionKey, FnId>,
    widen_ids: &'a HashMap<(Type, Type), FnId>,
    unreachable_ids: &'a HashMap<Type, FnId>,
    prelude: &'a PreludeIds,
    numerals: Option<Numerals>,
    /// The result type of the function. A propagated `Error` is returned at
    /// this type.
    result_type: Type,
    source: Option<Source<'a>>,
}

impl EmitContext<'_> {
    fn note_expression(&self, builder: &mut Builder<'_>, value: Atom, expression: &Expr) {
        if let Some(Source {
            sources,
            definition,
        }) = self.source
            && let Some(place) = sources.expression(definition, expression)
        {
            builder.note_expression(value, place);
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
        let Some(wrapper) = self.record_wrappers.get(&ty) else {
            return builder.con(id, fields);
        };
        let [record_value] = fields else {
            unreachable!("a record wrapper is built from one record")
        };
        builder.match_(
            *record_value,
            self.type_ids[&wrapper.record],
            |builder, _, fields| builder.con(id, fields),
        )
    }

    fn arm_fields<'b>(
        &self,
        builder: &mut Builder<'_>,
        owner: Type,
        fields: &'b [Atom],
    ) -> std::borrow::Cow<'b, [Atom]> {
        let Some(wrapper) = self.record_wrappers.get(&owner) else {
            return std::borrow::Cow::Borrowed(fields);
        };
        let record = builder.con(self.record_constructor_ids[&wrapper.record], fields);
        std::borrow::Cow::Owned(vec![record])
    }
}

mod emit;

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

    fn checked_program(name: &str) -> crate::Checked {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/programs")
            .join(name);
        crate::checked_for_test(&entry)
    }

    /// The definition in the example whose symbol ends in `suffix`. The symbols
    /// of the standard library start with `Mfaun_`.
    fn named(checked: &crate::Checked, suffix: &str) -> Symbol {
        checked
            .program
            .functions
            .iter()
            .map(|function| function.name)
            .find(|symbol| {
                let text = checked.cx.symbols.text(*symbol);
                text.ends_with(suffix) && !text.starts_with("Mfaun_")
            })
            .unwrap()
    }

    #[test]
    fn lowers_literals() {
        let checked = checked_program("literals.fn");
        for suffix in ["$$natural", "$$integer", "$$text"] {
            let entry = named(&checked, suffix);
            let program = program(&checked, entry).unwrap();
            barb::test_support::validate(&program).unwrap();
            if suffix == "$$text" {
                // A `Str` wraps a sequence, and a backend can store that as
                // bytes.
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
    fn declares_numeral_helpers_once_only_for_matches() {
        let files = crate::scratch::Scratch::new("numerals");
        let entry = files.write(
            "numbers.fn",
            "plain : Nat
plain = 10

pick : Nat -> Nat
pick(9) -> 1
pick(12) -> 2
pick(_) -> 0

chosen : Nat
chosen = pick(12)
",
        );
        let checked = crate::checked_for_test(&entry);
        for (suffix, expected) in [("$$plain", 0), ("$$chosen", 1)] {
            let program = program(&checked, named(&checked, suffix)).unwrap();
            barb::test_support::validate(&program).unwrap();
            let comparisons = program
                .functions()
                .iter()
                .filter(|function| program.name(function.name) == "numeral.equals")
                .count();
            assert_eq!(comparisons, expected, "{suffix}");
        }
    }

    #[test]
    fn source_locations_follow_the_application_setting() {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/main.fn");
        let platform = crate::test_platform();
        let plain = crate::lower_to_barb(&entry, &platform).unwrap();
        assert!(
            plain
                .function_ids()
                .all(|id| plain.definition(id).is_none())
        );
        let located = crate::lower_to_barb(&entry, &platform.with_source_locations()).unwrap();
        let places = located.places();
        let files: Vec<_> = located
            .function_ids()
            .filter_map(|id| Some(places.path(places.definition(located.definition(id)?).at.file)))
            .collect();
        assert!(files.iter().any(|file| file.ends_with("examples/main.fn")));
        assert!(files.iter().any(|file| &**file == "library/nat.fn"));
        assert_eq!(plain.functions().len(), located.functions().len());
    }

    #[test]
    fn preserves_host_entry() {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/main.fn");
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
        crate::second_class::check(&specialized, &typed, &cx.package, &cx.symbols).unwrap();
        let program = crate::callbacks::lower(specialized).unwrap();
        let program = p::compile(program, &cx).unwrap();
        let mut program = lower_package_to_barb(&program, &cx, None).unwrap();
        barb::test_support::schedule(&mut program);
        let rendered = program.render();
        // The entry is the host's `start!` applied to `main!`, with both
        // inlined. Only `exit!` is defined elsewhere, in the target's system
        // module. A test of the driver covers the machine tier.
        assert!(rendered.contains("start main!() -> [] ="), "{rendered}");
        assert!(
            rendered.contains("\nexit!(v0: U8) -> [] = <external>"),
            "{rendered}"
        );
        assert!(!rendered.contains('$'));
    }

    #[test]
    fn folds_division_and_remainder() {
        let checked = checked_program("arithmetic.fn");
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
        let checked = checked_program("utilities.fn");
        for suffix in ["$$mapped", "$$combined", "$$signed_sum"] {
            let entry = named(&checked, suffix);
            let program = program(&checked, entry).unwrap();
            barb::test_support::validate(&program).unwrap();
        }
        let choose = named(&checked, "$$choose");
        assert!(program(&checked, choose).is_err());

        let checked = checked_program("lowering.fn");
        for suffix in [
            "$$multi_specialized",
            "$$mapped_global",
            "$$mapped_capture",
            "$$wrapped",
            "$$wrapped_each",
            "$$guarded_entry",
        ] {
            let entry = named(&checked, suffix);
            let program = program(&checked, entry).unwrap();
            barb::test_support::validate(&program).unwrap();
        }
    }

    #[test]
    fn evaluates_record_fields_in_source_order() {
        let checked = checked_program("lowering.fn");
        let program = program(&checked, named(&checked, "$$record_entry")).unwrap();
        barb::test_support::validate(&program).unwrap();
        let body = program.function(program.entry()).body().unwrap();
        // The printer shows literals inline, in field order. The bindings are
        // in evaluation order.
        let numbers: Vec<_> = program
            .bindings(body.bindings)
            .iter()
            .filter_map(|&id| {
                let barb::Expr::Static(value) = program.expr(id) else {
                    return None;
                };
                let barb::ConstantView::Natural(number) = program.constant(value).view() else {
                    return None;
                };
                Some(number.try_u64().unwrap())
            })
            .collect();
        assert_eq!(numbers, [22, 20]);
    }
}
