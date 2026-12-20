//! This module owns Barb's program storage and construction interfaces.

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
    Parameter, Symbol, Type, TypeDefinition, TypeDisplay, TypeId,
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
    source_sites: Derived<SourceSites>,
    pub(super) entry: Option<FnId>,
    /// Equivalent body rewrites preserve recognition results.
    recognised: Derived<Recognised>,
    floats_walked: bool,
    /// See [`super::Target::floats`].
    without_floats: bool,
}

#[derive(Clone, Debug, Default)]
struct SourceSites {
    /// Each file's path, as the frontend read it.
    files: Vec<Box<str>>,
    definitions: HashMap<Symbol, Line>,
    expressions: HashMap<(Symbol, SourceTerm), Option<Line>>,
}

impl SourceSites {
    fn file(&mut self, path: &str) -> usize {
        if let Some(at) = self.files.iter().position(|file| &**file == path) {
            at
        } else {
            let at = self.files.len();
            self.files.push(path.into());
            at
        }
    }

    /// A report names a file without its directory.
    fn file_name(&self, file: usize) -> &str {
        let path = &*self.files[file];
        std::path::Path::new(path)
            .file_name()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or(path)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Line {
    file: usize,
    number: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum SourceTerm {
    Constructor(CtorId),
    Call(Symbol),
    Constant(ConstId),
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

    /// Save the source location of a definition for reports.
    pub fn note_definition(&mut self, id: FnId, file: &str, number: usize) {
        let name = self.function(id).name;
        let file = self.source_sites.0.file(file);
        self.source_sites
            .0
            .definitions
            .insert(name, Line { file, number });
    }

    pub(super) fn note_expression(&mut self, id: FnId, expr: ExprId, file: &str, number: usize) {
        let name = self.function(id).name;
        let Some(term) = self.source_term(expr) else {
            return;
        };
        let file = self.source_sites.0.file(file);
        let location = Some(Line { file, number });
        self.terms.set_line(expr, location);
        self.source_sites
            .0
            .expressions
            .entry((name, term))
            .and_modify(|found| {
                if *found != location {
                    *found = None;
                }
            })
            .or_insert(location);
    }

    fn source_term(&self, expr: ExprId) -> Option<SourceTerm> {
        match self.expr(expr) {
            Expr::Con(ctor, _) => Some(SourceTerm::Constructor(ctor)),
            Expr::Call(id, _) => {
                let callee = self.function(id);
                let original = callee
                    .variant
                    .as_ref()
                    .map_or(callee.name, |variant| variant.original);
                Some(SourceTerm::Call(original))
            }
            Expr::Static(id) => Some(SourceTerm::Constant(id)),
            Expr::Atom(_) | Expr::Match(..) => None,
        }
    }

    /// The only source site in the function for this constructor, call or
    /// literal. These keys survive term pool rebuilding. A generated
    /// expression can share the same key as its source counterpart.
    #[must_use]
    pub fn expression_location(&self, id: FnId, expr: ExprId) -> Option<(&str, usize)> {
        let function = self.function(id);
        let source = &self.source_sites.0;
        let term = self.source_term(expr)?;
        let find = |name| source.expressions.get(&(name, term)).copied().flatten();
        let found = find(function.name).or_else(|| find(function.variant.as_ref()?.original))?;
        Some((source.file_name(found.file), found.number))
    }

    /// A call or use location, including source inlined from the host entry.
    #[must_use]
    pub fn destination_location(&self, id: FnId, expr: ExprId) -> Option<(&str, usize)> {
        if let Expr::Call(callee, _) = self.expr(expr)
            && self.has_multiple_call_signatures(callee)
        {
            return None;
        }
        self.expression_location(id, expr).or_else(|| {
            let source = &self.source_sites.0;
            let name = self.source_entry_name(id)?;
            let term = self.source_term(expr)?;
            let line = source.expressions.get(&(name, term)).copied().flatten()?;
            Some((source.file_name(line.file), line.number))
        })
    }

    fn has_multiple_call_signatures(&self, id: FnId) -> bool {
        let name = |function: &Function| {
            function
                .variant
                .as_ref()
                .map_or(function.name, |variant| variant.original)
        };
        let callee = self.function(id);
        self.function_ids().any(|other| {
            let function = self.function(other);
            name(function) == name(callee)
                && (function.result != callee.result || self.params(other) != self.params(id))
        })
    }

    fn source_entry_name(&self, id: FnId) -> Option<Symbol> {
        if id != self.entry() {
            return None;
        }
        let name = self.name(self.function(id).name).strip_prefix("start ")?;
        let entry = self.definition(id)?;
        let source = &self.source_sites.0;
        let mut names = source.definitions.iter().filter_map(|(&definition, line)| {
            (line.file == entry.file && self.name(definition) == name).then_some(definition)
        });
        let only = names.next()?;
        names.next().is_none().then_some(only)
    }

    /// A function's definition site where source locations were requested.
    #[must_use]
    pub fn source_location(&self, id: FnId) -> Option<(&str, usize)> {
        let found = self.definition(id)?;
        Some((self.source_sites.0.file_name(found.file), found.number))
    }

    /// [`Self::source_location`], with the file's whole path, for a debugger
    /// to find the file by.
    #[must_use]
    pub fn definition_path(&self, id: FnId) -> Option<(&str, usize)> {
        let found = self.definition(id)?;
        Some((&*self.source_sites.0.files[found.file], found.number))
    }

    /// The path and line where source wrote the expression `expr` came
    /// from, where every pass since has kept track of it.
    #[must_use]
    pub fn expression_path(&self, expr: ExprId) -> Option<(&str, usize)> {
        let line = self.terms.line(expr)?;
        Some((&*self.source_sites.0.files[line.file], line.number))
    }

    fn definition(&self, id: FnId) -> Option<Line> {
        let function = self.function(id);
        let definitions = &self.source_sites.0.definitions;
        definitions
            .get(&function.name)
            .or_else(|| definitions.get(&function.variant.as_ref()?.original))
            .copied()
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
        self.terms.write(id, expr);
    }

    pub(super) fn recognised(&mut self) -> &Recognised {
        if !self.has_cached_recognition() {
            self.recognised.0 = self.recognise();
        }
        &self.recognised.0
    }

    pub(super) fn recognition(&self) -> Cow<'_, Recognised> {
        if self.has_cached_recognition() {
            Cow::Borrowed(&self.recognised.0)
        } else {
            Cow::Owned(self.recognise())
        }
    }

    /// Redefinition clears recognition even if the function count stays fixed.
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
        let truncations = self
            .functions
            .iter()
            .map(|function| function.truncation)
            .collect();
        let rotations = super::rotation::recognize(self, &operations);
        let counts = super::counting::recognize(self, &operations);
        let tags = super::tags::recognize(self, &operations);
        Recognised {
            operations,
            sequences,
            floats,
            truncations,
            rotations,
            counts,
            tags,
        }
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn analyze(&self) -> Facts {
        self.assuming(&super::Assumed::default())
    }

    #[must_use]
    pub(crate) fn assuming(&self, assumed: &super::Assumed) -> Facts {
        super::facts::analyze(self, self.recognition().into_owned(), assumed)
    }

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
        if let Some(split) = super::instances::split(&program, assumed) {
            program = split;
        }
        super::inline::bounded(&mut program, assumed);
        let facts = program.assuming(assumed);
        super::Optimized::new(program, facts)
    }

    pub(super) fn redefined(&mut self) {
        self.recognised.0 = Recognised::default();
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

    #[must_use]
    pub fn atoms(&self, range: Range) -> &[Atom] {
        self.terms.atoms(range)
    }

    #[must_use]
    pub fn arms(&self, range: Range) -> &[Arm] {
        self.terms.arms(range)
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
        self.functions[copy].variant = Some(std::rc::Rc::new(super::model::Variant {
            original: name,
            reason: super::model::VariantReason::Generated,
        }));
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
            definition: super::Definition::External { symbol: name },
            float: None,
            truncation: None,
            variant: None,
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

    /// The replacement type must have the same constructor structure.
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
            variant: Some(std::rc::Rc::new(super::model::Variant {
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
        self.functions[function].define(body);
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
        self.functions[id].define(body);
    }
}

/// Follow single-field wrappers to their underlying type, stopping on cycles.
#[must_use]
pub fn peeled(program: &Program, id: TypeId) -> Option<TypeId> {
    crate::types::peeled(program.type_info(), id)
}
