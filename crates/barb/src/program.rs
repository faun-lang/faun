//! Program storage, queries, and construction entry points.

use rustc_hash::FxHashMap as HashMap;
use std::borrow::Cow;

use super::budget::Budget;
use super::builder::Builder;
use super::constant::{
    self, Constant, ConstantPool, ConstructionError, OwnedConstant, Shape, Value,
};
use super::facts::{Facts, Recognised};
use super::model::{
    Arm, Atom, Body, ConstId, Ctor, CtorId, Expr, ExprId, Field, FieldDetail, FnId, Function,
    Parameter, Symbol, Type, TypeDefinition, TypeId,
};
use super::terms::TermArena;
use super::types::{TypeInfo, TypeShape};
use crate::index::{Pool, Range, append_range};

#[derive(Clone, Copy, Debug)]
pub struct ConstructorDeclaration<'a, F> {
    pub name: &'a str,
    pub fields: &'a [F],
}

#[must_use]
pub const fn constructor<'a, F>(name: &'a str, fields: &'a [F]) -> ConstructorDeclaration<'a, F> {
    ConstructorDeclaration { name, fields }
}

#[derive(Clone, Copy, Debug)]
pub struct NamedParameter<N> {
    pub name: N,
    pub ty: TypeId,
}

#[must_use]
pub const fn parameter<N>(name: N, ty: TypeId) -> NamedParameter<N> {
    NamedParameter { name, ty }
}

pub(super) struct FunctionBody {
    pub(super) function: FnId,
    pub(super) body: Body,
}

impl FunctionBody {
    pub(super) const fn new(function: FnId, body: Body) -> Self {
        Self { function, body }
    }
}

/// A program, and the pools every part of it lives in.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Program {
    pub(super) types: Pool<TypeId, Type>,
    pub(super) ctors: Pool<CtorId, Ctor>,
    pub(super) functions: Pool<FnId, Function>,
    pub(super) terms: TermArena,
    /// Field and parameter types.
    pub(super) types_pool: Vec<TypeId>,
    /// Function parameter names.
    pub(super) parameters: Vec<Parameter>,
    /// Constructor field names.
    pub(super) field_details: Vec<FieldDetail>,
    /// Known values, encoded. See [`super::constant`].
    pub(super) constants: ConstantPool,
    /// Every name the program uses, each once, end to end. A [`Symbol`] is
    /// an index into `symbols`, which says where in here its characters are,
    /// so naming something allocates nothing.
    pub(super) names: Vec<u8>,
    pub(super) symbols: Pool<Symbol, Range>,
    /// Each name's symbol, by its characters, so that naming something
    /// again finds it without reading every name before it.
    spelled: Derived<HashMap<Box<str>, Symbol>>,
    pub(super) entry: Option<FnId>,
    /// Which functions are recognised equations, one entry per function once
    /// worked out. Rewriting a body keeps what it means, so this outlives
    /// every optimization; only defining a body or a type forgets it.
    recognised: Derived<Recognised>,
    /// Whether every float operation answers by its body: see
    /// [`Program::walk_floats`].
    floats_walked: bool,
}

/// What was worked out from a program rather than said by it. Two programs
/// saying the same thing are equal whatever either has worked out so far.
#[derive(Clone, Debug, Default)]
struct Derived<T>(T);

impl<T> PartialEq for Derived<T> {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl<T> Eq for Derived<T> {}

/// How a type's constants are encoded, derived from its declaration.
#[must_use]
pub(crate) fn shape(program: &Program, id: TypeId) -> Shape {
    constant::shape(program.type_info(), id)
}

/// A constructor's fields' types and names, as a copy of its type gives them.
type NamedFields = Vec<(TypeId, Option<String>)>;

/// Classify a type for representation selection from its declaration alone.
#[must_use]
pub fn type_shape(program: &Program, id: TypeId) -> TypeShape {
    program.type_info().shape(id)
}

#[derive(Clone, Copy, Debug)]
pub struct SingleField {
    pub constructor: CtorId,
    pub field: TypeId,
}

/// The sole constructor and field of a one-field product.
#[must_use]
pub fn single_field(program: &Program, id: TypeId) -> Option<SingleField> {
    match type_shape(program, id) {
        TypeShape::Wrapper { constructor, field } => Some(SingleField { constructor, field }),
        _ => None,
    }
}

/// Peel nested one-field products from an already validated constant.
///
/// # Panics
/// If the constant does not have the validated encoding for its type.
#[must_use]
pub fn single_field_constant<'a>(program: &'a Program, mut value: Constant<'a>) -> Constant<'a> {
    let mut budget = Budget::new(super::FoldLimits {
        work: u64::MAX,
        work_per_function: u64::MAX,
        max_bytes: usize::MAX,
        max_depth: program.types().len(),
    });
    while single_field(program, value.owner()).is_some() {
        let super::ConstantView::Constructor(product) = value.view() else {
            unreachable!("a one-field product is constructor encoded")
        };
        let fields = product
            .fields_within(&mut budget)
            .expect("validated constant fields can be revisited");
        value = fields[0];
    }
    value
}

impl Program {
    pub(super) fn type_info(&self) -> TypeInfo<'_> {
        TypeInfo::new(&self.types, &self.ctors, &self.types_pool)
    }

    // Keep the pool paired with this program's declarations while splitting the
    // mutable storage borrow from immutable metadata. No public schema argument.
    fn constant_parts(&mut self) -> (TypeInfo<'_>, &mut ConstantPool) {
        (
            TypeInfo::new(&self.types, &self.ctors, &self.types_pool),
            &mut self.constants,
        )
    }

    /// The name a symbol stands for.
    ///
    /// # Panics
    ///
    /// If the symbol came from another program.
    #[must_use]
    pub fn name(&self, symbol: Symbol) -> &str {
        let at = self.symbols[symbol];
        std::str::from_utf8(&self.names[at.range()]).expect("a name was written as text")
    }

    #[must_use]
    pub fn type_(&self, id: TypeId) -> &Type {
        &self.types[id]
    }

    #[must_use]
    pub fn ctor(&self, id: CtorId) -> &Ctor {
        &self.ctors[id]
    }

    #[must_use]
    pub fn function(&self, id: FnId) -> &Function {
        &self.functions[id]
    }

    #[must_use]
    pub fn expr(&self, id: ExprId) -> Expr {
        self.terms.expr(id)
    }

    /// How many terms the program holds, which is what anything keeping an
    /// answer per term needs.
    #[must_use]
    pub const fn exprs_count(&self) -> usize {
        self.terms.exprs_count()
    }

    /// Put another term where one is. A term is a slot in the arena rather
    /// than something owned, so replacing one is a store and nothing that
    /// named it has to hear about it.
    pub(super) fn write(&mut self, id: ExprId, expr: Expr) {
        self.terms.write(id, expr);
    }

    /// Which functions are recognised equations or questions about a
    /// sequence, by function: worked out the first time anything asks, and
    /// kept while bodies are only rewritten.
    pub(super) fn recognised(&mut self) -> &Recognised {
        if !self.has_cached_recognition() {
            self.recognised.0 = self.recognise();
        }
        &self.recognised.0
    }

    /// The same, for a reader: what was kept where it still holds, and
    /// otherwise worked out afresh and not kept.
    pub(super) fn recognition(&self) -> Cow<'_, Recognised> {
        if self.has_cached_recognition() {
            Cow::Borrowed(&self.recognised.0)
        } else {
            Cow::Owned(self.recognise())
        }
    }

    /// Whether what was recognised was recognised of these functions: no
    /// function has been added or taken away since, and nothing redefined.
    const fn has_cached_recognition(&self) -> bool {
        self.recognised.0.operations.len() == self.functions.len()
    }

    fn recognise(&self) -> Recognised {
        let operations = super::arithmetic::recognise(self);
        let sequences = super::arithmetic::recognise_sequences(self, &operations);
        let floats = self
            .functions
            .iter()
            .map(|function| function.float)
            .collect();
        let rotations = super::rotation::recognize(self, &operations);
        let counts = super::counting::recognize(self, &operations);
        Recognised {
            operations,
            sequences,
            floats,
            rotations,
            counts,
        }
    }

    /// What every term, parameter, result and field can hold, as the
    /// program alone says: nothing known of anything from outside it.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn analyze(&self) -> Facts {
        self.assuming(&super::Assumed::default())
    }

    /// What analysis finds when values from outside the program are what
    /// `assumed` says.
    #[must_use]
    pub(crate) fn assuming(&self, assumed: &super::Assumed) -> Facts {
        super::facts::analyze(self, self.recognition().into_owned(), assumed)
    }

    /// The program a target lowers, and its facts under `assumed`: this
    /// one, or, where the program has a counted walk, a copy with each such
    /// walk split from one handed only numbers as small as `counted` says. Whether that trade is worth it, and how small,
    /// is the target's to say; the rewrite is Barb's.
    pub(crate) fn for_target(
        self,
        assumed: &super::Assumed,
        counted: super::Counted,
    ) -> super::Optimized {
        let mut program = self;
        if counted.sequences == super::split::CountedSequences::Rewrite
            && let Some(fronted) = super::fronts::fronts(&program)
        {
            program = fronted;
        }
        if let Some(split) = super::split::counted(&program, counted) {
            program = split;
        }
        // Each family of lists of numbers is then a type of its own, held
        // as its own elements say: see `instances`.
        if let Some(split) = super::instances::split(&program, assumed) {
            program = split;
        }
        let facts = program.assuming(assumed);
        super::Optimized::new(program, facts)
    }

    /// Forget what was recognised of this program: a declaration or a body
    /// now says something it did not.
    pub(super) fn redefined(&mut self) {
        self.recognised.0 = Recognised::default();
    }

    #[must_use]
    pub fn ctors(&self, id: TypeId) -> &[Ctor] {
        self.type_info().ctors(id)
    }

    /// Where `ctor` sits among its type's constructors, which is the tag a
    /// known value carries.
    #[must_use]
    pub fn tag(&self, ctor: CtorId) -> u32 {
        self.type_info().tag(ctor)
    }

    #[must_use]
    pub fn ctor_at(&self, owner: TypeId, tag: u32) -> CtorId {
        self.type_info().ctor_at(owner, tag)
    }

    /// The types a range of the pool holds.
    #[must_use]
    pub fn types_of(&self, range: Range) -> &[TypeId] {
        &self.types_pool[range.range()]
    }

    #[must_use]
    pub fn fields(&self, ctor: CtorId) -> &[TypeId] {
        self.type_info().fields(ctor)
    }

    #[must_use]
    pub fn params(&self, id: FnId) -> &[TypeId] {
        &self.types_pool[self.function(id).params.range()]
    }

    /// Parameter names, in signature order.
    pub fn parameter_names(&self, id: FnId) -> impl Iterator<Item = &str> {
        self.parameters[self.function(id).parameters.range()]
            .iter()
            .map(|parameter| self.name(parameter.name))
    }

    #[must_use]
    pub fn bindings(&self, range: Range) -> &[ExprId] {
        self.terms.bindings(range)
    }

    #[must_use]
    pub fn atoms(&self, range: Range) -> &[Atom] {
        self.terms.atoms(range)
    }

    #[must_use]
    pub fn arms(&self, range: Range) -> &[Arm] {
        self.terms.arms(range)
    }

    /// A constant carries its own type; callers cannot reinterpret its bytes.
    #[must_use]
    pub fn constant(&self, value: ConstId) -> Constant<'_> {
        self.constants.get(self.type_info(), value)
    }

    /// The function a target enters, which every reachability question and
    /// every assumption about what comes in from outside starts from.
    ///
    /// # Panics
    ///
    /// If no entry was set, which [`super::optimize`] refuses.
    #[must_use]
    pub const fn entry(&self) -> FnId {
        self.entry
            .expect("a program has an entry; validation refuses one without")
    }

    #[must_use]
    pub fn types(&self) -> &[Type] {
        self.types.as_slice()
    }

    #[must_use]
    pub fn functions(&self) -> &[Function] {
        self.functions.as_slice()
    }

    /// Every function's ID, in the order [`Self::functions`] holds them.
    #[must_use]
    pub fn function_ids(
        &self,
    ) -> impl DoubleEndedIterator<Item = FnId> + ExactSizeIterator + use<> {
        self.functions.ids()
    }
}

impl Program {
    /// The symbol for `name`, the same symbol every time.
    ///
    /// A scan rather than a table beside it. This runs once per declaration
    /// and nowhere else: nothing here mints a name, since specialisation
    /// happens above this tier, so the cost is over what a program declares
    /// rather than over its terms. Reading one back is an index and a slice.
    ///
    /// # Panics
    ///
    /// If the program outgrew the names it may have.
    pub fn symbol(&mut self, name: &str) -> Symbol {
        if let Some(&id) = self.spelled.0.get(name) {
            return id;
        }
        let at = append_range(&mut self.names, name.as_bytes());
        let id = self.symbols.push(at);
        self.spelled.0.insert(name.into(), id);
        id
    }

    /// Reserve a nominal type. Its constructors follow, so that a field may
    /// name the type being declared.
    pub fn declare_type(&mut self, name: &str) -> TypeId {
        self.declare_type_with_display(name, false)
    }

    /// Reserve a structural type whose diagnostic name is its complete inline
    /// spelling. Rendering omits a redundant top-level declaration.
    pub fn declare_inline_type(&mut self, name: &str) -> TypeId {
        self.declare_type_with_display(name, true)
    }

    fn declare_type_with_display(&mut self, name: &str, inline: bool) -> TypeId {
        self.redefined();
        let name = self.symbol(name);
        self.types.push(Type {
            name,
            inline,
            definition: TypeDefinition::Declared,
        })
    }

    /// Give a reserved type its constructors, once, in tag order.
    ///
    /// # Panics
    /// If the type was already defined, a field is undeclared, or a pool overflows.
    pub fn define_type(&mut self, id: TypeId, ctors: &[ConstructorDeclaration<'_, TypeId>]) {
        let fields: Vec<Vec<Field>> = ctors
            .iter()
            .map(|ctor| ctor.fields.iter().copied().map(Field::of).collect())
            .collect();
        let ctors: Vec<_> = ctors
            .iter()
            .zip(&fields)
            .map(|(ctor, fields)| constructor(ctor.name, fields))
            .collect();
        self.define_fields(id, &ctors);
    }

    /// Define a type whose constructors' fields may be named.
    ///
    /// # Panics
    /// If the type is already defined, or a field's type is not declared.
    pub fn define_fields(&mut self, id: TypeId, ctors: &[ConstructorDeclaration<'_, Field<'_>>]) {
        assert_eq!(
            self.types[id].definition,
            TypeDefinition::Declared,
            "type definitions are immutable"
        );
        for ctor in ctors {
            for field in ctor.fields {
                assert!(self.types.get(field.ty).is_some(), "a declared field type");
            }
        }
        self.redefined();
        let start = self.ctors.len();
        for &ConstructorDeclaration { name, fields } in ctors {
            let name = self.symbol(name);
            let types: Vec<_> = fields.iter().map(|field| field.ty).collect();
            let details: Vec<_> = fields
                .iter()
                .map(|field| FieldDetail {
                    name: field.name.map(|name| self.symbol(name)),
                })
                .collect();
            let fields = append_range(&mut self.types_pool, &types);
            let details = append_range(&mut self.field_details, &details);
            self.ctors.push(Ctor {
                name,
                owner: id,
                fields,
                details,
            });
        }
        self.types[id].definition = TypeDefinition::Defined(Range::of(start, ctors.len()));
    }

    /// Each field's name, in order, where its definition gave one.
    pub(super) fn field_names(&self, ctor: &Ctor) -> impl Iterator<Item = Option<&str>> + '_ {
        self.field_details[ctor.details.range()]
            .iter()
            .map(|detail| detail.name.map(|name| self.name(name)))
    }

    /// What field `at` of `ctor` is called, if its definition named it.
    #[must_use]
    pub fn field_name(&self, ctor: CtorId, at: usize) -> Option<&str> {
        let detail = self.field_details[self.ctor(ctor).details.range()].get(at)?;
        detail.name.map(|name| self.name(name))
    }

    /// A definition declared beside `id`, named after it with `suffix`,
    /// taking its parameters, names and all, as `edit` leaves them and
    /// answering what it answers.
    pub(super) fn declare_variant(
        &mut self,
        id: FnId,
        suffix: &str,
        edit: impl FnOnce(&mut Vec<NamedParameter<String>>),
    ) -> FnId {
        let mut params: Vec<_> = self
            .parameter_names(id)
            .map(str::to_owned)
            .zip(self.params(id).iter().copied())
            .map(|(name, ty)| parameter(name, ty))
            .collect();
        edit(&mut params);
        let named: Vec<_> = params
            .iter()
            .map(|param| parameter(param.name.as_str(), param.ty))
            .collect();
        let function = self.function(id);
        let (name, result) = (function.name, function.result);
        let name = format!("{}.{suffix}", self.name(name));
        self.declare_named(&name, &named, result)
    }

    /// # Panics
    ///
    /// If the program outgrew the pools it may have.
    pub fn declare(&mut self, name: &str, params: &[TypeId], result: TypeId) -> FnId {
        let names: Vec<_> = (0..params.len()).map(|at| format!("v{at}")).collect();
        let params: Vec<_> = names
            .iter()
            .zip(params)
            .map(|(name, &ty)| parameter(name.as_str(), ty))
            .collect();
        self.declare_named(name, &params, result)
    }

    /// Declare a function with source-level parameter names.
    pub fn declare_named(
        &mut self,
        name: &str,
        params: &[NamedParameter<&str>],
        result: TypeId,
    ) -> FnId {
        self.redefined();
        let name = self.symbol(name);
        let types: Vec<_> = params.iter().map(|param| param.ty).collect();
        let types = append_range(&mut self.types_pool, &types);
        let names: Vec<_> = params.iter().map(|param| self.symbol(param.name)).collect();
        let start = self.parameters.len();
        self.parameters
            .extend(names.into_iter().map(|name| Parameter { name }));
        let parameters = Range::of(start, params.len());
        self.functions.push(Function {
            name,
            params: types,
            parameters,
            result,
            definition: super::Definition::External { symbol: name },
            float: None,
        })
    }

    /// Record that `id`'s code is the reference routine for `float`: see
    /// [`super::floats::recognise`].
    pub(super) fn recognise_float(&mut self, id: FnId, float: crate::float::Float) {
        self.redefined();
        self.functions[id].float = Some(float);
    }

    /// Recognize no float operation, so that each answers by its body
    /// wherever it is called: how the reference routines are checked
    /// against the host's arithmetic, and nothing else. A test asks it,
    /// through `test_support`; what is recognized of a program otherwise
    /// turns on its code alone.
    #[cfg_attr(
        not(feature = "test-support"),
        expect(dead_code, reason = "only the tests of the tiers below walk floats")
    )]
    pub(crate) fn walk_floats(&mut self) {
        self.redefined();
        self.floats_walked = true;
        for function in &mut self.functions {
            function.float = None;
        }
    }

    /// Whether [`Program::walk_floats`] was asked for.
    pub(super) const fn floats_walked(&self) -> bool {
        self.floats_walked
    }

    /// Say what answers for a declaration out there, where a program calls
    /// it by another name. Two declarations may name the same one, which is
    /// how a program reaches it at more than one type.
    ///
    /// # Panics
    /// If the function already has a body.
    pub fn set_external_symbol(&mut self, id: FnId, name: &str) {
        self.redefined();
        let name = self.symbol(name);
        let super::Definition::External { symbol, .. } = &mut self.functions[id].definition else {
            panic!("only an external declaration can name a provider");
        };
        *symbol = name;
    }

    /// The function a target enters. Every program has one.
    pub const fn set_entry(&mut self, id: FnId) {
        self.entry = Some(id);
    }

    /// Validate and encode a constructor tree.
    ///
    /// # Errors
    /// If its constructors, field counts or field types do not match declarations.
    pub fn intern(&mut self, id: TypeId, value: &Value) -> Result<ConstId, ConstructionError> {
        let (types, pool) = self.constant_parts();
        pool.intern(types, id, value)
    }

    /// Encode a number directly, without building its unary constructor chain.
    ///
    /// # Errors
    /// If the type is undefined or is not a natural-number shape.
    pub fn intern_number(&mut self, id: TypeId, value: u64) -> Result<ConstId, ConstructionError> {
        let (types, pool) = self.constant_parts();
        pool.number(types, id, value)
    }

    /// Encode an arbitrary-precision natural without constructing its spine.
    ///
    /// # Errors
    /// If the type is undefined or is not a natural-number shape.
    pub fn intern_natural(
        &mut self,
        id: TypeId,
        value: &num_bigint::BigUint,
    ) -> Result<ConstId, ConstructionError> {
        let (types, pool) = self.constant_parts();
        pool.natural(types, id, value)
    }

    /// Encode bytes as a spine whose one element field is a natural, or wraps one.
    ///
    /// # Errors
    /// If the owner is undefined or does not have that structural shape.
    pub fn intern_byte_spine(
        &mut self,
        owner: TypeId,
        bytes: &[u8],
    ) -> Result<ConstId, ConstructionError> {
        let (types, pool) = self.constant_parts();
        pool.byte_spine(types, owner, bytes)
    }

    pub(super) fn intern_owned(&mut self, value: &OwnedConstant) -> ConstId {
        self.constants.intern_owned(value)
    }

    /// A type of its own built as `of` is, constructor for constructor,
    /// each field of the type `field` says: handed where the field is, by
    /// constructor and place, its type, and the new type's id. A list of
    /// the same elements, or a pair of such lists, whose values a target
    /// may hold apart from those of `of`.
    pub(super) fn copy_type(
        &mut self,
        of: TypeId,
        suffix: &str,
        field: &mut dyn FnMut(usize, usize, TypeId, TypeId) -> TypeId,
    ) -> TypeId {
        let Type { name, inline, .. } = self.types[of];
        let name = format!("{}{suffix}", self.name(name));
        let id = self.declare_type_with_display(&name, inline);
        let ctors: Vec<(String, NamedFields)> = self
            .ctors(of)
            .iter()
            .enumerate()
            .map(|(tag, ctor)| {
                let fields = self
                    .types_of(ctor.fields)
                    .iter()
                    .zip(self.field_names(ctor))
                    .enumerate()
                    .map(|(at, (&ty, name))| (field(tag, at, ty, id), name.map(str::to_owned)))
                    .collect();
                (self.name(ctor.name).to_owned(), fields)
            })
            .collect();
        let fields: Vec<Vec<Field>> = ctors
            .iter()
            .map(|(_, fields)| {
                fields
                    .iter()
                    .map(|(ty, name)| Field {
                        ty: *ty,
                        name: name.as_deref(),
                    })
                    .collect()
            })
            .collect();
        let named: Vec<_> = ctors
            .iter()
            .zip(&fields)
            .map(|((name, _), fields)| constructor(name.as_str(), fields))
            .collect();
        self.define_fields(id, &named);
        id
    }

    /// Hold field `at` of `ctor` as a value of `ty`, built as the type it
    /// held is: see [`Self::copy_type`].
    pub(super) fn retype_field(&mut self, ctor: CtorId, at: usize, ty: TypeId) {
        self.redefined();
        let fields = self.ctors[ctor].fields;
        self.types_pool[fields.range()][at] = ty;
    }

    /// The constant `id` holds, held as a value of `owner`, built as its
    /// own type is: see [`Self::copy_type`].
    pub(super) fn retype_constant(&mut self, id: ConstId, owner: TypeId) -> ConstId {
        self.constants.retyped(id, owner)
    }

    /// Give `id` these parameter and result types, each built as the one
    /// it had is: see [`Self::copy_type`].
    pub(super) fn retype_function(&mut self, id: FnId, params: &[TypeId], result: TypeId) {
        self.redefined();
        let params = append_range(&mut self.types_pool, params);
        let function = &mut self.functions[id];
        function.params = params;
        function.result = result;
    }

    /// A copy of `id`, named after it with `suffix`, taking parameters of
    /// these types and answering `result`. Its body is `id`'s until a pass
    /// replaces it.
    pub(super) fn copy_function(
        &mut self,
        id: FnId,
        suffix: &str,
        params: &[TypeId],
        result: TypeId,
    ) -> FnId {
        self.redefined();
        let function = self.functions[id].clone();
        let name = format!("{}{suffix}", self.name(function.name));
        let name = self.symbol(&name);
        let params = append_range(&mut self.types_pool, params);
        let names = self.parameters[function.parameters.range()].to_vec();
        let start = self.parameters.len();
        self.parameters.extend(names);
        self.functions.push(Function {
            name,
            params,
            parameters: Range::of(start, function.parameters.len()),
            result,
            ..function
        })
    }

    /// Give `id` the parameters `extra` after those it has. Its body and
    /// every call of it must then be rewritten to match, which the caller
    /// does before anything reads them.
    pub(super) fn add_params(&mut self, id: FnId, extra: &[NamedParameter<&str>]) {
        self.redefined();
        let mut types = self.params(id).to_vec();
        types.extend(extra.iter().map(|param| param.ty));
        let mut names: Vec<_> = self.parameters[self.function(id).parameters.range()].to_vec();
        for param in extra {
            let name = self.symbol(param.name);
            names.push(Parameter { name });
        }
        let params = append_range(&mut self.types_pool, &types);
        let parameters = append_range(&mut self.parameters, &names);
        let function = &mut self.functions[id];
        function.params = params;
        function.parameters = parameters;
    }

    pub(super) fn replace_body(&mut self, function: FnId, body: Body) {
        self.functions[function].define(body);
    }

    /// Publish roots only after a pass has finished reading the original bodies.
    pub(super) fn replace_bodies(&mut self, bodies: Vec<FunctionBody>) {
        for FunctionBody { function, body } in bodies {
            self.replace_body(function, body);
        }
    }

    /// Install a rebuilt arena and its roots without moving declarations or constants.
    /// The rebuilder must supply every defined function's remapped body; old term
    /// IDs, ranges and expression-indexed analyses are invalid after this operation.
    pub(super) fn replace_terms(&mut self, terms: TermArena, bodies: Vec<FunctionBody>) {
        self.terms = terms;
        self.replace_bodies(bodies);
    }

    /// Build a declared function's body. Its parameters are the first locals.
    ///
    /// # Panics
    ///
    /// If the function takes more parameters than the tier allows.
    pub fn define(&mut self, id: FnId, build: impl FnOnce(&mut Builder, &[Atom]) -> Atom) {
        self.redefined();
        let arity = u32::try_from(self.params(id).len()).expect("a sane arity");
        let body = Builder::build(self, arity, build);
        self.functions[id].define(body);
    }
}
