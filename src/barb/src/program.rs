//! This module owns Barb's program storage and construction interfaces.

use rustc_hash::FxHashMap as HashMap;
use std::cell::OnceCell;
use std::rc::Rc;

use super::budget::Budget;
use super::builder::Builder;
use super::calls::Graph;
use super::constant::{
    self, Constant, ConstantPool, ConstructionError, OwnedConstant, Shape, Value,
};
use super::facts::Facts;
use super::model::{
    Arm, Atom, Body, ConstId, Ctor, CtorId, Expr, ExprId, Field, FieldDetail, FnId, Function,
    Origin, Parameter, Symbol, Type, TypeDefinition, TypeDisplay, TypeId,
};
use super::places::{DefinitionId, PlaceId, Places};
use super::recognised::{Meaning, Recognised};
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

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Program {
    pub(super) types: Pool<TypeId, Type>,
    pub(super) ctors: Pool<CtorId, Ctor>,
    pub(super) functions: Pool<FnId, Function>,
    pub(super) terms: TermArena,
    pub(super) types_pool: Vec<TypeId>,
    pub(super) parameters: Vec<Parameter>,
    pub(super) field_details: Vec<FieldDetail>,
    pub(super) constants: ConstantPool,
    /// A `Symbol` refers to stored name bytes without allocating.
    pub(super) names: Vec<u8>,
    pub(super) symbols: Pool<Symbol, Range>,
    spelled: Derived<HashMap<Box<str>, Symbol>>,
    pub(super) entry: Option<FnId>,
    /// Equivalent body rewrites preserve recognition results.
    recognised: Derived<OnceCell<Rc<Recognised>>>,
    graph: Derived<OnceCell<Rc<Graph>>>,
    floats_walked: bool,
    /// See [`super::Target::floats`].
    without_floats: bool,
}

/// Cached results do not affect program equality.
#[derive(Clone, Debug, Default)]
pub(super) struct Derived<T>(pub(super) T);

impl<T> PartialEq for Derived<T> {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl<T> Eq for Derived<T> {}

#[must_use]
pub(crate) fn shape(program: &Program, id: TypeId) -> Shape {
    constant::shape(program.type_info(), id)
}

type NamedFields = Vec<(TypeId, Option<String>)>;

#[must_use]
pub fn type_shape(program: &Program, id: TypeId) -> TypeShape {
    program.type_info().shape(id)
}

#[derive(Clone, Copy, Debug)]
pub struct SingleField {
    pub constructor: CtorId,
    pub field: TypeId,
}

#[must_use]
pub fn single_field(program: &Program, id: TypeId) -> Option<SingleField> {
    match type_shape(program, id) {
        TypeShape::Wrapper { constructor, field } => Some(SingleField { constructor, field }),
        _ => None,
    }
}

/// This operation expects a validated constant.
///
/// # Panics
/// Panics if the constant's encoding does not match its type.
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
    /// Look through wrappers, declining a cycle of single-field types.
    pub(super) fn bare_shape(&self, ty: TypeId) -> Option<TypeShape> {
        Some(type_shape(self, peeled(self, ty)?))
    }

    pub(super) fn type_info(&self) -> TypeInfo<'_> {
        TypeInfo::new(&self.types, &self.ctors, &self.types_pool)
    }

    // The constant pool and its declarations must come from the same program.
    fn constant_parts(&mut self) -> (TypeInfo<'_>, &mut ConstantPool) {
        (
            TypeInfo::new(&self.types, &self.ctors, &self.types_pool),
            &mut self.constants,
        )
    }

    /// Symbols are local to their program.
    ///
    /// # Panics
    /// Panics if the symbol came from another program.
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

    /// Where source wrote what this program holds.
    #[must_use]
    pub const fn places(&self) -> &Places {
        self.terms.places()
    }

    /// Record that source wrote `id` at `place`, and which parameter of the
    /// definition there each of its parameters is.
    pub fn note_definition(&mut self, id: FnId, place: PlaceId, parameters: &[Option<usize>]) {
        self.functions[id].written = Derived(Some(Origin {
            place,
            parameters: parameters.into(),
        }));
    }

    /// Where source wrote `id`, or what it is a copy of, where source
    /// locations were requested.
    #[must_use]
    pub fn written(&self, id: FnId) -> Option<PlaceId> {
        self.function(id).written.0.as_ref().map(|from| from.place)
    }

    /// The definition of the source that `id` is, is a copy of, or is a
    /// lambda in.
    #[must_use]
    pub fn definition(&self, id: FnId) -> Option<DefinitionId> {
        Some(self.places().innermost(self.written(id)?).definition)
    }

    /// Which parameter of its definition the parameter of `id` at `at` is,
    /// or is a field of. Copies keep the names of the parameters they keep.
    #[must_use]
    pub fn source_parameter(&self, id: FnId, at: usize) -> Option<usize> {
        let from = self.function(id).written.0.as_ref()?;
        let name = self.parameter_names(id).nth(at)?;
        let first = name.split('.').next()?.strip_prefix('v')?;
        *from.parameters.get(first.parse::<usize>().ok()?)?
    }

    /// Where source wrote the expression `expr` came from.
    #[must_use]
    pub fn place(&self, expr: ExprId) -> Option<PlaceId> {
        self.terms.place(expr)
    }

    /// `copy` is another copy of the definition that `original` is.
    pub(super) fn copy_written(&mut self, original: FnId, copy: FnId) {
        self.functions[copy].written = self.function(original).written.clone();
    }

    /// Give each expression of `body` a place in the definition that
    /// `function` is, so that inlining it says what the caller had done.
    fn place_within(&mut self, function: FnId, body: Body) {
        let Some(definition) = self.definition(function) else {
            return;
        };
        let around = self.places().at(definition, None);
        self.terms.place_within(body, around);
    }

    #[must_use]
    pub fn function(&self, id: FnId) -> &Function {
        &self.functions[id]
    }

    #[must_use]
    pub fn expr(&self, id: ExprId) -> Expr {
        self.terms.expr(id)
    }

    /// The outer constructor of a direct construction or constant.
    pub(super) fn constructor_of(&self, id: ExprId) -> Option<CtorId> {
        match self.expr(id) {
            Expr::Con(ctor, _) => Some(ctor),
            Expr::Static(value) => Some(self.constant(value).constructor()),
            Expr::Atom(_) | Expr::Call(..) | Expr::Match(..) => None,
        }
    }

    #[must_use]
    pub const fn exprs_count(&self) -> usize {
        self.terms.exprs_count()
    }

    /// Replacement preserves existing expression IDs.
    pub(super) fn write(&mut self, id: ExprId, expr: Expr) {
        self.graph.0.take();
        self.terms.write(id, expr);
    }

    /// Which definitions call which, found again only once one is rewritten.
    pub(super) fn graph(&self) -> Rc<Graph> {
        Rc::clone(self.graph.0.get_or_init(|| Rc::new(Graph::of(self))))
    }

    /// The functions that the compiler recognizes. The table is kept until
    /// [`Self::redefined`] clears it. [`Self::replace_body`] and [`Self::write`]
    /// keep it, so they must not change what a recognized function computes.
    pub(super) fn recognised(&self) -> Rc<Recognised> {
        let recognised = self.recognised.0.get_or_init(|| Rc::new(self.recognise()));
        Rc::clone(recognised)
    }

    fn recognise(&self) -> Recognised {
        let mut found = super::arithmetic::recognise(self);
        found
            .search(|found, id| super::sequence::recognise(self, found, id).map(Meaning::Sequence));
        found.search(|found, id| {
            let function = self.function(id);
            (function.float.map(Meaning::Float))
                .or_else(|| function.truncation.map(Meaning::Truncation))
                .or_else(|| super::rotation::recognise(self, found, id).map(Meaning::Rotation))
                .or_else(|| super::counting::recognise(self, found, id).map(Meaning::BitCount))
                .or_else(|| super::tags::recognise(self, found, id).map(Meaning::TagConversion))
        });
        found
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn analyze(&self) -> Facts {
        self.assuming(&super::Assumed::default())
    }

    #[must_use]
    pub(crate) fn assuming(&self, assumed: &super::Assumed) -> Facts {
        super::facts::analyze(self, self.recognised(), assumed)
    }

    pub(crate) fn for_target(
        self,
        assumed: &super::Assumed,
        counted: super::Counted,
    ) -> super::Optimized {
        let mut program = self;
        if let Some(split) = super::split::counted(&program, counted) {
            program = split;
        }
        if let Some(split) = super::instances::split(&program, assumed) {
            program = split;
        }
        super::inline::bounded(&mut program, assumed);
        let facts = program.assuming(assumed);
        super::Optimized::new(program, facts)
    }

    pub(super) fn redefined(&mut self) {
        self.recognised.0.take();
        self.graph.0.take();
    }

    #[must_use]
    pub fn ctors(&self, id: TypeId) -> &[Ctor] {
        self.type_info().ctors(id)
    }

    #[must_use]
    pub fn tag(&self, ctor: CtorId) -> u32 {
        self.type_info().tag(ctor)
    }

    #[must_use]
    pub fn ctor_at(&self, owner: TypeId, tag: u32) -> CtorId {
        self.type_info().ctor_at(owner, tag)
    }

    #[must_use]
    pub fn types_of(&self, range: Range) -> &[TypeId] {
        &self.types_pool[range.range()]
    }

    #[must_use]
    pub fn fields(&self, ctor: CtorId) -> &[TypeId] {
        self.type_info().fields(ctor)
    }

    /// Some constructor has at least two children of its own type.
    pub(super) fn branches(&self, ty: TypeId) -> bool {
        self.ctors(ty).iter().any(|ctor| {
            self.types_of(ctor.fields)
                .iter()
                .filter(|&&field| field == ty)
                .nth(1)
                .is_some()
        })
    }

    #[must_use]
    pub fn params(&self, id: FnId) -> &[TypeId] {
        &self.types_pool[self.function(id).params.range()]
    }

    /// Names follow signature order.
    pub fn parameter_names(&self, id: FnId) -> impl Iterator<Item = &str> {
        self.parameters[self.function(id).parameters.range()]
            .iter()
            .map(|parameter| self.name(parameter.name))
    }

    #[must_use]
    pub fn bindings(&self, range: Range) -> &[ExprId] {
        self.terms.bindings(range)
    }

    /// The bindings in order and then the tail, without descending into match arms.
    pub fn expressions(&self, body: Body) -> impl DoubleEndedIterator<Item = ExprId> {
        self.bindings(body.bindings)
            .iter()
            .copied()
            .chain([body.tail])
    }

    #[must_use]
    pub fn atoms(&self, range: Range) -> &[Atom] {
        self.terms.atoms(range)
    }

    /// Match a call or constructor only when it has the expected arity.
    pub(super) fn operands<const N: usize>(&self, range: Range) -> Option<[Atom; N]> {
        self.atoms(range).try_into().ok()
    }

    #[must_use]
    pub fn arms(&self, range: Range) -> &[Arm] {
        self.terms.arms(range)
    }

    /// Validation puts arms in declaration order. Check the constructor
    /// as well, since different types can share a tag.
    pub(super) fn arm(&self, arms: Range, ctor: CtorId) -> Option<&Arm> {
        let tag = usize::try_from(self.tag(ctor)).ok()?;
        self.arms(arms).get(tag).filter(|arm| arm.ctor == ctor)
    }

    /// The constant's own type determines how its bytes are interpreted.
    #[must_use]
    pub fn constant(&self, value: ConstId) -> Constant<'_> {
        self.constants.get(self.type_info(), value)
    }

    /// The entry is the root for reachability and external input assumptions.
    ///
    /// # Panics
    /// Panics if no entry was set.
    #[must_use]
    pub const fn entry(&self) -> FnId {
        self.entry.expect("a validated program must have an entry")
    }

    #[must_use]
    pub fn types(&self) -> &[Type] {
        self.types.as_slice()
    }

    pub fn type_ids(&self) -> impl DoubleEndedIterator<Item = TypeId> + ExactSizeIterator + use<> {
        self.types.ids()
    }

    #[must_use]
    pub fn functions(&self) -> &[Function] {
        self.functions.as_slice()
    }

    /// IDs follow the order of [`Self::functions`].
    pub fn function_ids(
        &self,
    ) -> impl DoubleEndedIterator<Item = FnId> + ExactSizeIterator + use<> {
        self.functions.ids()
    }
}

impl Program {
    /// Repeated names resolve to the same symbol.
    ///
    /// # Panics
    /// Panics if the name pool overflows.
    pub fn symbol(&mut self, name: &str) -> Symbol {
        if let Some(&id) = self.spelled.0.get(name) {
            return id;
        }
        let at = append_range(&mut self.names, name.as_bytes());
        let id = self.symbols.push(at);
        self.spelled.0.insert(name.into(), id);
        id
    }

    /// Separate constructor definitions allow self-referential fields.
    pub fn declare_type(&mut self, name: &str) -> TypeId {
        self.declare_type_with_display(name, TypeDisplay::Declaration)
    }

    /// Rendering omits a standalone declaration because the name is complete.
    pub fn declare_inline_type(&mut self, name: &str) -> TypeId {
        self.declare_type_with_display(name, TypeDisplay::Inline)
    }

    fn declare_type_with_display(&mut self, name: &str, display: TypeDisplay) -> TypeId {
        self.redefined();
        let name = self.symbol(name);
        self.types.push(Type {
            name,
            display,
            chained: false,
            definition: TypeDefinition::Declared,
        })
    }

    /// Store a type shaped as a sequence as a chain of cells: its shape
    /// becomes a spine's, so nothing recognized of sequences is recognized
    /// of it. Its constants keep their encoding.
    pub(super) fn chain(&mut self, id: TypeId) {
        self.redefined();
        self.types[id].chained = true;
        let constructors = self.types[id].constructors();
        self.types[id].definition = self.type_info().definition(id, constructors);
    }

    /// Gives a type other constructors than it was declared with.
    pub(super) fn redefine_type(
        &mut self,
        id: TypeId,
        ctors: &[ConstructorDeclaration<'_, TypeId>],
    ) {
        self.types[id].definition = TypeDefinition::Declared;
        self.define_type(id, ctors);
    }

    /// Constructors must appear in tag order.
    ///
    /// # Panics
    /// Panics for a redefinition, an undeclared field type, or pool overflow.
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

    /// Constructors may have named fields.
    ///
    /// # Panics
    /// Panics for a redefinition or an undeclared field type.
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
        self.types[id].definition = self
            .type_info()
            .definition(id, Range::of(start, ctors.len()));
    }

    pub(super) fn field_names(&self, ctor: &Ctor) -> impl Iterator<Item = Option<&str>> + '_ {
        self.field_details[ctor.details.range()]
            .iter()
            .map(|detail| detail.name.map(|name| self.name(name)))
    }

    #[must_use]
    pub fn field_name(&self, ctor: CtorId, at: usize) -> Option<&str> {
        let detail = self.field_details[self.ctor(ctor).details.range()].get(at)?;
        detail.name.map(|name| self.name(name))
    }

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
        let spelling = format!("{}.{suffix}", self.name(name));
        let copy = self.declare_named(&spelling, &named, result);
        self.functions[copy].variant = Some(Rc::new(super::model::Variant {
            original: name,
            reason: super::model::VariantReason::Generated,
        }));
        self.copy_written(id, copy);
        copy
    }

    /// This reserves a function declaration.
    ///
    /// # Panics
    /// Panics if a program pool overflows.
    pub fn declare(&mut self, name: &str, params: &[TypeId], result: TypeId) -> FnId {
        let names: Vec<_> = (0..params.len()).map(|at| format!("v{at}")).collect();
        let params: Vec<_> = names
            .iter()
            .zip(params)
            .map(|(name, &ty)| parameter(name.as_str(), ty))
            .collect();
        self.declare_named(name, &params, result)
    }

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
            definition: super::Definition::External {
                symbol: name,
                request: None,
            },
            in_library: false,
            float: None,
            truncation: None,
            variant: None,
            written: Derived::default(),
        })
    }

    /// See [`super::floats::recognise`] for reference routine recognition.
    pub(super) fn recognise_float(&mut self, id: FnId, float: crate::float::Float) {
        self.redefined();
        self.functions[id].float = Some(float);
    }

    /// See [`super::floats::recognise`] for reference routine recognition.
    pub(super) fn recognise_truncation(&mut self, id: FnId, format: crate::float::Format) {
        self.redefined();
        self.functions[id].truncation = Some(format);
    }

    /// Reference tests compare float bodies with host arithmetic.
    #[cfg_attr(
        not(feature = "test-support"),
        expect(dead_code, reason = "only the tests of the tiers below walk floats")
    )]
    pub(crate) fn walk_floats(&mut self) {
        self.redefined();
        self.floats_walked = true;
        for function in &mut self.functions {
            function.float = None;
            function.truncation = None;
        }
    }

    pub(super) const fn floats_walked(&self) -> bool {
        self.floats_walked
    }

    /// Leaves `product_error` unrecognized, for a target without float
    /// instructions.
    pub(super) fn leave_without_floats(&mut self) {
        self.redefined();
        self.without_floats = true;
    }

    pub(super) const fn without_floats(&self) -> bool {
        self.without_floats
    }

    /// Several typed declarations may refer to the same external symbol.
    ///
    /// # Panics
    /// Panics if the function already has a body.
    pub fn set_external_symbol(&mut self, id: FnId, name: &str) {
        self.redefined();
        let name = self.symbol(name);
        let super::Definition::External { symbol, .. } = &mut self.functions[id].definition else {
            panic!("only an external declaration can name a provider");
        };
        *symbol = name;
    }

    /// Notes the request that a call of the routine is in a task.
    ///
    /// # Panics
    /// Panics if the function has a body.
    pub fn set_request(&mut self, id: FnId, name: &str) {
        self.redefined();
        let name = self.symbol(name);
        let super::Definition::External { request, .. } = &mut self.functions[id].definition else {
            panic!("only an external declaration can be a request");
        };
        *request = Some(name);
    }

    /// Note that the standard package or the target's defines a function.
    pub fn set_in_library(&mut self, id: FnId) {
        self.functions[id].in_library = true;
    }

    /// A valid program must have an entry.
    pub const fn set_entry(&mut self, id: FnId) {
        self.entry = Some(id);
    }

    /// Encoding checks the tree against its declarations.
    ///
    /// # Errors
    /// Returns an error for mismatched constructors, field counts or types.
    pub fn intern(&mut self, id: TypeId, value: &Value) -> Result<ConstId, ConstructionError> {
        let (types, pool) = self.constant_parts();
        pool.intern(types, id, value)
    }

    /// The encoding avoids allocating a unary constructor chain.
    ///
    /// # Errors
    /// Returns an error if the type is undefined or has a non-natural shape.
    pub fn intern_number(&mut self, id: TypeId, value: u64) -> Result<ConstId, ConstructionError> {
        let (types, pool) = self.constant_parts();
        pool.number(types, id, value)
    }

    /// The encoding avoids building the natural's constructor spine.
    ///
    /// # Errors
    /// Returns an error if the type is undefined or has a non-natural shape.
    pub fn intern_natural(
        &mut self,
        id: TypeId,
        value: &num_bigint::BigUint,
    ) -> Result<ConstId, ConstructionError> {
        let (types, pool) = self.constant_parts();
        pool.natural(types, id, value)
    }

    /// The spine's element field must be a natural or wrap one.
    ///
    /// # Errors
    /// Returns an error if the owner is undefined or has an incompatible shape.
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

    /// About how many bytes `body` takes: its constants, and a word for
    /// each other expression.
    pub(super) fn code_size(&self, body: Body) -> usize {
        /// What an expression other than a constant counts for.
        const EXPR_BYTES: usize = 4;
        super::walk::within(self, body)
            .map(|expr| match self.expr(expr) {
                Expr::Static(value) => self.constant(value).encoded_len(),
                _ => EXPR_BYTES,
            })
            .sum()
    }

    /// A value's id when the program already holds it.
    pub(super) fn find_owned(&self, value: &OwnedConstant) -> Option<ConstId> {
        self.constants.find_owned(value)
    }

    /// A type named as `of` with `suffix`, displayed and stored as it is.
    fn declare_copy(&mut self, of: TypeId, suffix: &str) -> TypeId {
        let Type {
            name,
            display,
            chained,
            ..
        } = self.types[of];
        let name = format!("{}{suffix}", self.name(name));
        let id = self.declare_type_with_display(&name, display);
        self.types[id].chained = chained;
        id
    }

    /// A target can give the copied type its own representation.
    pub(super) fn copy_type(
        &mut self,
        of: TypeId,
        suffix: &str,
        field: &mut dyn FnMut(usize, usize, TypeId, TypeId) -> TypeId,
    ) -> TypeId {
        let id = self.declare_copy(of, suffix);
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

    /// Existing constants must still decode, and every writer and reader
    /// of the field must agree on its new type.
    pub(super) fn retype_field(&mut self, ctor: CtorId, at: usize, ty: TypeId) {
        self.redefined();
        let Ctor { owner, fields, .. } = self.ctors[ctor];
        self.types_pool[fields.range()][at] = ty;
        let constructors = self.types[owner].constructors();
        self.types[owner].definition = self.type_info().definition(owner, constructors);
    }

    /// The replacement type must have the same constructor structure.
    pub(super) fn retype_constant(&mut self, id: ConstId, owner: TypeId) -> ConstId {
        self.constants.retyped(id, owner)
    }

    /// The new types must have the original constructor structures.
    pub(super) fn retype_function(&mut self, id: FnId, params: &[TypeId], result: TypeId) {
        self.redefined();
        let params = append_range(&mut self.types_pool, params);
        let function = &mut self.functions[id];
        function.params = params;
        function.result = result;
    }

    /// The copy retains the original body until the caller replaces it.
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
            variant: Some(Rc::new(super::model::Variant {
                original: function.name,
                reason: super::model::VariantReason::NumericLayout,
            })),
            ..function
        })
    }

    /// The caller must update the body and calls before any further reads.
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
        self.graph.0.take();
        self.place_within(function, body);
        self.functions[function].define(body);
    }

    /// Visit the selected definitions in order. Each rewrite sees the original
    /// bodies, even when it adds helper functions. Return whether any changed.
    pub(super) fn rewrite_bodies(
        &mut self,
        functions: impl Iterator<Item = FnId>,
        mut rewrite: impl FnMut(&mut Self, FnId, Body) -> Option<Body>,
    ) -> bool {
        let bodies: Vec<_> = functions
            .filter_map(|id| {
                let original = self.function(id).body()?;
                Some(FunctionBody::new(id, rewrite(self, id, original)?))
            })
            .collect();
        let changed = !bodies.is_empty();
        self.replace_bodies(bodies);
        changed
    }

    /// Passes must read the original bodies before publishing replacements.
    pub(super) fn replace_bodies(&mut self, bodies: Vec<FunctionBody>) {
        for FunctionBody { function, body } in bodies {
            self.replace_body(function, body);
        }
    }

    /// Every defined function needs a remapped body.
    /// Old term IDs, ranges and expression analyses become invalid.
    pub(super) fn replace_terms(&mut self, terms: TermArena, bodies: Vec<FunctionBody>) {
        self.terms = terms;
        self.replace_bodies(bodies);
    }

    /// Parameters occupy the first locals in the body.
    ///
    /// # Panics
    /// Panics if the function exceeds the parameter limit.
    pub fn define(&mut self, id: FnId, build: impl FnOnce(&mut Builder, &[Atom]) -> Atom) {
        self.redefined();
        let arity = u32::try_from(self.params(id).len()).expect("a sane arity");
        let outer = self.terms.write_anew();
        let body = Builder::build(self, arity, build);
        self.terms.resume(outer);
        self.replace_body(id, body);
    }
}

/// Follow single-field wrappers to their underlying type, stopping on cycles.
#[must_use]
pub fn peeled(program: &Program, id: TypeId) -> Option<TypeId> {
    crate::types::peeled(program.type_info(), id)
}
