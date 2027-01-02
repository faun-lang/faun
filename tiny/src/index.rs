//! Index clause heads, retaining token ranges instead of parsed bodies.

mod construct;
pub(crate) mod literal;
mod signature;

use crate::{
    Diagnostic,
    check::{ERRORS, PAIR, TUPLES, Ty},
    clauses::needs_cases,
    modules,
    reach::Reach,
    ssa::narrow,
    standard, wide,
};
use faun_diagnostics::Span;
use faun_syntax::lex::Kind::{
    Arrow, Bar, CallParen, Char, Colon, Comma, Decimal, Dot, EffectIdent, Eq, Ident, KwElse,
    KwExpect, KwIf, KwIs, KwReturn, KwThen, KwWhere, LBrace, LBracket, LParen, Number, Question,
    RBrace, RBracket, RParen, Star, StrText, TypeIdent, Wild,
};
use faun_syntax::{
    Module, SyntaxError,
    ast::{self, Clause, DataRepresentation, Item, MethodItem, Pattern, SignatureDecl},
    lex::Token,
};
use rustc_hash::{FxHashMap, FxHashSet};
pub(crate) use signature::{Bound, Signature, Type};
use std::{borrow::Cow, iter::once, ops::Range, path::Path, rc::Rc};

/// Once local bindings have been checked, a bare name can denote a member
/// or a module definition. Neither takes priority over the other.
pub(crate) fn bare<T>(
    name: &str,
    member: Option<T>,
    global: Option<T>,
) -> Result<Option<T>, String> {
    if member.is_some() && global.is_some() {
        return Err(format!("ambiguous name {name}"));
    }
    Ok(member.or(global))
}

/// The most fields that a record can have.
pub(crate) const MAX_FIELDS: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct DefId(u32);

impl DefId {
    pub(crate) fn new(i: usize) -> Option<Self> {
        u32::try_from(i).ok().map(Self)
    }
    pub(crate) fn index(self) -> usize {
        wide(self.0)
    }
}

pub(crate) struct Methods<'a> {
    pub(crate) name: &'a str,
    /// The token of the name, where the type is declared.
    start: usize,
    pub(crate) ty: Ty,
    pub(crate) body: Range<usize>,
    pub(crate) equality: bool,
    pub(crate) ordered: bool,
    pub(crate) printable: bool,
    pub(crate) names: FxHashMap<&'a str, DefId>,
}

/// A value has its constructor's place in the type if there are others, then the
/// fields.
pub(crate) struct Constructor<'a> {
    pub(crate) name: &'a str,
    /// Where the source declares it.
    start: u32,
    pub(crate) ty: Ty,
    pub(crate) index: u32,
    /// Number of alternatives, or zero for a set of errors.
    pub(crate) variants: u32,
    /// A field that uses a type parameter has `SCHEMA` and then its place in the
    /// file's signature types.
    pub(crate) fields: Cow<'a, [Ty]>,
    /// The names of the fields in `Map({slots, *})`, if it has any.
    pub(crate) names: Vec<&'a str>,
}

impl<'a> Constructor<'a> {
    pub(crate) fn record(ty: Ty, n: usize, names: Vec<&'a str>) -> Self {
        Self {
            name: "",
            start: 0,
            ty,
            index: 0,
            variants: 1,
            fields: Cow::Borrowed(&BUILTIN_FIELDS[..n]),
            names,
        }
    }

    /// The word that holds field `i`. A type with one constructor has no word for
    /// the constructor.
    pub(crate) fn slot(&self, i: usize) -> usize {
        i + usize::from(self.variants != 1)
    }
}

/// The errors of all files that have the type `ERRORS`.
#[derive(Clone, Default)]
pub(crate) struct Tags<'a> {
    /// The name of each and the types of its fields, as `Constructor` has them.
    all: Vec<(&'a str, Cow<'a, [Ty]>)>,
    types: Vec<Type>,
    /// The names of errors without fields, which sets can have before `all` has them.
    plain: FxHashSet<&'a str>,
    /// The sets with parameters, such as `Fill(o) = [Full(o), Partial(o)]`.
    generic: Vec<GenericSet<'a>>,
}

/// A set with parameters.
#[derive(Clone)]
struct GenericSet<'a> {
    ty: Ty,
    parameters: usize,
    /// The name of each value and the types of its fields.
    values: Vec<(&'a str, Vec<Type>)>,
}

impl<'a> Tags<'a> {
    /// Add errors such as `Error(Late)` that no set has. A result whose errors aren't
    /// written, as in `Result(a, _)`, can have them and others that have fields.
    pub(crate) fn add_written<'f>(&mut self, files: impl IntoIterator<Item = &'f Index<'a>>)
    where
        'a: 'f,
    {
        if self.all.is_empty() {
            return;
        }
        for tag in files.into_iter().flat_map(Index::bare_errors) {
            if self.all.iter().all(|t| !is_written(t.0, tag)) {
                self.all.push((tag, Cow::Borrowed(&[])));
            }
        }
    }
}

/// The name of an error as the source writes it. One that has other fields than an
/// earlier error with its name is called by a longer piece of the source.
pub(crate) fn written_name(name: &str) -> &str {
    let end = name.find(|c: char| !c.is_alphanumeric() && c != '_');
    &name[..end.unwrap_or(name.len())]
}

/// Whether the source writes `tag` for the error called `name`.
#[inline]
pub(crate) fn is_written(name: &str, tag: &str) -> bool {
    name.len() >= tag.len() && name.starts_with(tag) && written_name(name).len() == tag.len()
}

/// The types and constructors that a file can use from the library and imports.
#[derive(Clone, Default)]
pub(crate) struct Prelude<'a> {
    /// Each type, and how many parameters it has.
    pub(crate) types: Vec<(&'a str, Ty, usize)>,
    /// The name of each constructor, its type and the name in its declaration.
    pub(crate) constructors: Vec<(&'a str, Ty, &'a str)>,
    /// Records of the files before this one. The same fields are the same type.
    pub(crate) records: SharedRecords<'a>,
    /// Imported types whose file keeps their constructors to itself.
    pub(crate) sealed: Vec<Ty>,
    pub(crate) host: Option<&'a str>,
    /// Names in packages with set aliases.
    pub(crate) sets: Option<Rc<FxHashMap<&'a str, SetUse>>>,
    synonyms: Vec<(&'a str, Type)>,
    templates: Vec<(&'a str, usize, Type)>,
    /// Imported sets of bounds.
    constraints: Vec<(&'a str, Vec<Bound<'a>>, usize)>,
    errors: Vec<(&'a str, ErrorSet<'a>)>,
    pub(crate) tags: Tags<'a>,
    /// The types inside those of `synonyms`, `templates` and `constraints`.
    signatures: Vec<Type>,
}

impl<'a> Prelude<'a> {
    /// Add the type that another file calls `name`, if it has one.
    pub(crate) fn share(&mut self, from: &Index<'a>, name: &str, local: &'a str) -> Option<()> {
        if let Some(ty) = from.scalar(name) {
            self.types.push((local, ty, from.parameters(ty)));
            if ty == ERRORS {
                self.share_errors(from, name, local);
                // Its constructors need no import of their own.
                let set = self.errors.last().map_or(&[][..], |e| &e.1);
                let set = set.iter().map(|t| (written_name(t.0), ty, t.0));
                self.constructors.extend(set);
            } else if from.sets.contains(&ty) {
                let shared = from.constructors.iter().filter(|c| c.ty == ty);
                self.constructors
                    .extend(shared.map(|c| (c.name, ty, c.name)));
            }
        } else if let Some(&(_, t)) = from.synonyms.iter().find(|s| s.0 == name) {
            let t = from.copy(t, &mut self.signatures);
            self.synonyms.push((local, t));
        } else if let Some(&(_, count, t)) = from.templates.iter().find(|s| s.0 == name) {
            let t = from.copy(t, &mut self.signatures);
            self.templates.push((local, count, t));
        } else if let Some((_, bounds, count)) = from.constraints.iter().find(|c| c.0 == name) {
            let mut bounds = bounds.clone();
            for b in &mut bounds {
                b.result = b.result.map(|t| from.copy(t, &mut self.signatures));
            }
            self.constraints.push((local, bounds, *count));
        } else {
            self.share_errors(from, name, local)?;
        }
        Some(())
    }

    fn share_errors(&mut self, from: &Index<'a>, name: &str, local: &'a str) -> Option<()> {
        let &(_, set) = from.errors.iter().find(|e| e.0 == name)?;
        let set = from.error_sets[wide(set)].clone();
        self.errors.push((local, set));
        Some(())
    }

    /// Add what `import faun {name: local}` names, if it is a type or a
    /// constructor. With `open`, a type's constructors come with it.
    pub(crate) fn import(&mut self, from: &Index<'a>, name: &'a str, local: &'a str, open: bool) {
        if name == standard::ty::HOST {
            self.host = Some(local);
            return;
        }
        let builtin = match name {
            standard::ty::CONS | standard::ty::NIL => Some(crate::check::LIST),
            standard::ty::SUCC | standard::ty::ZERO => Some(crate::check::NAT),
            _ => None,
        };
        if let Some(owner) = builtin {
            self.constructors.push((local, owner, name));
            return;
        }
        let ty = from.scalar(name);
        if self.share(from, name, local).is_none()
            && let Some(&(_, ty, count)) = self.types.iter().find(|t| t.0 == name)
        {
            self.types.push((local, ty, count));
        }
        for c in &from.constructors {
            if c.name == name {
                self.constructors.push((local, c.ty, c.name));
            } else if open && Some(c.ty) == ty {
                self.constructors.push((c.name, c.ty, c.name));
            }
        }
    }

    /// A prelude for the files after the built-in types.
    pub(crate) fn after(builtin: &Index<'a>) -> Self {
        Self {
            tags: Tags {
                all: vec![],
                types: builtin.signatures.clone(),
                plain: FxHashSet::default(),
                generic: vec![],
            },
            ..Self::default()
        }
    }

    pub(crate) fn has(&self, name: &str) -> bool {
        self.host == Some(name)
            || self.types.iter().any(|t| t.0 == name)
            || self.constructors.iter().any(|c| c.0 == name)
    }
}

/// Records that several files use, each with its fields.
pub(crate) type SharedRecords<'a> = Vec<(Ty, Vec<(&'a str, Ty)>)>;

pub(crate) const SCHEMA: Ty = 1 << 31;

const BUILTIN_FIELDS: [Ty; 8] = {
    let t = SCHEMA;
    [t, t | 1, t | 2, t | 3, t | 4, t | 5, t | 6, t | 7]
};

/// What every error with the type `ERRORS` starts with.
const ERROR: [(&str, Ty); 1] = [("", crate::check::U64)];

/// The errors of a field that is a `Result` or a set of them.
#[derive(Clone, Copy, PartialEq)]
pub(crate) struct FieldErrors<'a> {
    /// The type with the field, once it is known.
    pub(crate) owner: Ty,
    /// The name of the field and `NAMED_FIELD`, or that of its constructor and a position.
    pub(crate) place: (&'a str, u32),
    pub(crate) set: u32,
    /// Whether this field holds the tag itself, as in `C([Early, Late])`.
    value: bool,
}

const fn is_function(ty: &ast::Type) -> bool {
    matches!(ty, ast::Type::Function { .. })
}

/// Where the name of a type starts and how many parameters it has, if that is what
/// comes last, as in `Tree(a)`.
fn type_head(tokens: &[Token]) -> Option<(usize, usize)> {
    let last = tokens.len().checked_sub(1)?;
    let i = tokens
        .iter()
        .rposition(|t| !matches!(t.kind, CallParen | Ident | Comma | RParen))?;
    let parameters = tokens[i..].iter().filter(|t| t.kind == Ident).count();
    let whole = i == last || tokens[last].kind == RParen && parameters > 0;
    (tokens[i].kind == TypeIdent && whole).then_some((i, parameters))
}

struct Alias<'a> {
    name: &'a str,
    arity: usize,
    body: Option<(u32, usize)>,
    open: bool,
}

impl<'a> Alias<'a> {
    fn new(name: &'a str, arity: usize, start: u32, tokens: &[Token]) -> Self {
        let mut depth = 0;
        let mut open = false;
        let len = tokens.windows(2).position(|t| {
            match t[0].kind {
                LBrace | LBracket | LParen | CallParen => depth += 1,
                RBrace | RBracket | RParen => depth -= 1,
                Star => open = true,
                _ => (),
            }
            depth == 0 && t[1].kind != CallParen
        });
        Self {
            name,
            arity,
            body: len.map(|last| (start, last)),
            open,
        }
    }
}

/// The name of each error and how many fields it has.
type ErrorSet<'a> = Vec<(&'a str, usize)>;

/// What `dbg` writes.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Trace {
    #[default]
    Nothing,
    Values,
    /// The records of [`crate::explain`], and nothing for the calls in the source.
    Parts,
}

#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "facts that don't exclude each other"
)]
pub(crate) struct Index<'a> {
    pub(crate) trace: Trace,
    /// The expectations to run in place of `main!`.
    pub(crate) tests: Option<Vec<DefId>>,
    pub(crate) library: bool,
    pub(crate) prelude: Prelude<'a>,
    /// The file that `source` is from, unless `origin` is set.
    pub(crate) path: Option<&'a Path>,
    pub(crate) source: &'a str,
    pub(crate) origin: Option<&'static standard::Entry>,
    pub(crate) base: usize,
    pub(crate) tokens: Cow<'a, [Token]>,
    pub(crate) names: FxHashMap<&'a str, DefId>,
    pub(crate) defs: Vec<Def>,
    pub(crate) record_base: Ty,
    pub(crate) records: Vec<Vec<(&'a str, Ty)>>,
    pub(crate) methods: Vec<Methods<'a>>,
    pub(crate) constructors: Vec<Constructor<'a>>,
    /// Types with parameters, and how many.
    pub(crate) generics: Vec<(Ty, usize)>,
    /// The types of records whose fields use type variables.
    pub(crate) shapes: Vec<Ty>,
    aliases: Vec<(&'a str, Ty)>,
    /// The types of sets such as `[Flag, Named(Str)]` that no `Result` names.
    pub(crate) sets: Vec<Ty>,
    /// The names of types such as `Map(Str, Nat)`.
    synonyms: Vec<(&'a str, Type)>,
    /// Aliases with parameters, and how many each has.
    templates: Vec<(&'a str, usize, Type)>,
    /// The sets of errors that signatures name, with how many fields each has.
    pub(crate) error_sets: Vec<ErrorSet<'a>>,
    /// Whether some set has a type because one of its errors has fields.
    pub(crate) union: bool,
    /// A bit for each error in those sets, once a function needs them.
    pub(crate) error_bits: std::cell::OnceCell<Vec<Option<u128>>>,
    /// The set of each argument or result in `signatures` that is a `Result`, or
    /// has one as its item or member.
    pub(crate) outcomes: Vec<(u32, u32)>,
    /// The set of the value in each `Result([Data(Nat), End], _)` in `signatures`.
    pub(crate) values: Vec<(u32, u32)>,
    /// The set of each field that is a `Result` or a set.
    pub(crate) fields: Vec<FieldErrors<'a>>,
    /// The type variables of each signature with a `where` clause.
    bounded: Vec<(u32, signature::Bounds<'a>)>,
    constraints: Vec<(&'a str, Vec<Bound<'a>>, usize)>,
    /// Whether the last type that the index read names a set of errors.
    fallible: bool,
    /// Whether some signature has an error that isn't in such a set.
    pub(crate) error_values: bool,
    /// Some error fields appear unused and have no storage yet.
    pub(crate) erased_fields: bool,
    /// How many parts signatures leave out, as in `parse : Str -> _`.
    holes: usize,
    obligations: bool,
    /// Each `expect`, until the lambdas are known. Then it is one of those.
    expectations: Vec<Def>,
    /// The names of sets of errors.
    errors: Vec<(&'a str, u32)>,
    signatures: Vec<Type>,
    /// Required fields in open record parameters.
    required: Vec<(&'a str, Type)>,
    /// Aliases in source order. An offset stays available until first expansion.
    heads: Vec<Alias<'a>>,
    pub(super) lambda_start: usize,
    /// The types of numbers by their place in the source, if inference found them.
    pub(crate) numbers: FxHashMap<u32, crate::infer::Number>,
    /// The same for each `[]` and each value such as `Map.empty`, as a definition with
    /// a signature.
    pub(crate) empties: FxHashMap<u32, Def>,
    /// The definitions that return a number whose type each call decides.
    pub(crate) varied: FxHashSet<usize>,
    /// How many definitions, from the first, can have unchecked syntax.
    pub(super) unchecked: usize,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Def {
    patterns: u8, // MATCHED, CASES and FAILS
    start: u32,
    end: u32,
    arity: u16,
    pub(crate) signature: u32, // signature index plus one, or zero
}

// Whether a clause has a pattern for a list, a number or a built-in tag, and
// whether any clause needs the pattern matcher.
const MATCHED: u8 = 1;
const CASES: u8 = 2;
/// Whether the signature names an error.
const FAILS: u8 = 4;
/// The signature leaves a type or a function to the caller.
const NEEDS_CALLER: u8 = 8;
/// The result is `[]`, so a call never returns.
const ENDS: u8 = 16;
/// The caller decides more than what the type variables of the parameters are.
const OPEN: u8 = 32;
/// A tag set can be nested too deeply to have a slot of its own.
const NESTED_SET: u8 = 64;
/// Checking a dbg call needs the source type of its argument.
const DEBUG: u8 = 128;

impl Def {
    fn new(start: usize, end: usize, arity: u16) -> Self {
        Self {
            start: narrow(start),
            end: narrow(end),
            arity,
            ..Self::default()
        }
    }

    /// The function that makes the record of `f.{a: x, b: y}`.
    fn builder(start: usize, end: usize) -> Self {
        Self {
            patterns: CASES,
            ..Self::new(start, end, 2)
        }
    }

    pub(crate) const fn concrete(self) -> bool {
        !matches!(self.signature, 0 | u32::MAX) && !self.needs_caller()
    }
    /// Whether the signature is enough to check the body.
    pub(crate) const fn closed(self) -> bool {
        !matches!(self.signature, 0 | u32::MAX) && self.patterns & OPEN == 0
    }
    /// Whether the signature leaves a type or a function to the caller.
    pub(crate) const fn needs_caller(self) -> bool {
        self.patterns & NEEDS_CALLER != 0
    }
    /// Tag sets are erased by the time the code generator checks a call.
    pub(crate) const fn needs_inference(self) -> bool {
        self.needs_caller() || self.patterns & (FAILS | ENDS | NESTED_SET | DEBUG) != 0
    }
    pub(crate) const fn matched(self) -> bool {
        self.patterns & MATCHED != 0
    }
    pub(crate) const fn fails(self) -> bool {
        self.patterns & FAILS != 0
    }
    pub(crate) const fn cases(self) -> bool {
        self.patterns & CASES != 0
    }
    pub(crate) const fn ends(self) -> bool {
        self.patterns & ENDS != 0
    }

    const fn extend(&mut self, clause: Self) {
        self.patterns |= clause.patterns & CASES;
        if clause.end == 0 {
            return;
        }
        self.end = clause.end;
    }

    pub(crate) fn start(self) -> usize {
        wide(self.start)
    }
    // The grammar can skip `f : A -> B` or `f : (A, ...) -> B` with its body.
    fn begin(self) -> usize {
        match self.signature {
            0 | u32::MAX => self.start(),
            _ if self.arity == 1 => self.start() - 5,
            _ => self.start() - 5 - 2 * self.arity(),
        }
    }
    pub(crate) fn end(self) -> usize {
        wide(self.end)
    }
    pub(crate) fn arity(self) -> usize {
        usize::from(self.arity)
    }
}

pub(crate) fn index<'a>(
    path: &'a Path,
    source: &'a str,
    tokens: &'a [Token],
    parsed: Option<&Module>,
    next: (usize, Ty),
    prelude: &Prelude<'a>,
) -> Result<Index<'a>, Diagnostic> {
    let new = || Index::new(path, source, tokens, next, prelude);
    if parsed.is_none()
        && let Some(file) = defer(new(), tokens)
    {
        return Ok(file);
    }
    let mut file = new();
    file.read(tokens, parsed, Vec::new())?;
    Ok(file)
}

// Keep deferred definitions first and lambda spans last.
fn defer<'a>(mut file: Index<'a>, tokens: &[Token]) -> Option<Index<'a>> {
    let source = file.source;
    let (mut lambdas, literals) = file.scan(tokens)?;
    // A zero end requests the grammar. A token per level also bounds deep
    // host calls and method chains, which the expression budget doesn't see.
    let mut mixed = file.defs.first()?.begin() != 0;
    file.defs.retain(|d| {
        let simple = d.end != 0 && d.end - d.start <= faun_syntax::DEEPEST;
        mixed |= !simple || d.signature == u32::MAX;
        simple
    });
    file.defs.first()?;
    file.names.reserve(file.defs.len());
    for (i, d) in file.defs.iter().enumerate() {
        let name = tokens[d.start()].text(source);
        let id = DefId::new(file.base + i)?;
        if file.names.insert(name, id).is_some() {
            return None;
        }
    }
    file.unchecked = file.defs.len();
    if mixed {
        lambdas.retain(|&d| file.enclosing(d).is_some());
        file.read(tokens, None, lambdas).ok()?;
    } else {
        // Batches already check every token. Comments can contain directional controls.
        if literals || !source.is_ascii() {
            faun_syntax::validate_tokens(tokens, source).ok()?;
        }
        file.lambda_start = file.defs.len();
        file.defs.extend(lambdas);
    }
    Some(file)
}

/// In place of a position, for a field with a name of its own.
pub(crate) const NAMED_FIELD: u32 = u32::MAX;

struct Batch<'a, 'm> {
    tree: &'m ast::Tree,
    vars: Vec<&'a str>,
    callbacks: Vec<Option<bool>>,
    /// Aliases of functions, such as `Step = Nat -> Nat`.
    functions: Vec<(&'a str, ast::TypeId)>,
}

impl Batch<'_, '_> {
    /// The signature `f : Step` with the parameters and the result of `Step`.
    fn spelled_out(&self, source: &str, mut sig: SignatureDecl) -> SignatureDecl {
        if sig.ty.arrow.is_none()
            && let ast::Type::Function {
                parameters, result, ..
            } = self.tree[named_function(self.tree, &self.functions, source, sig.ty.result)]
        {
            (sig.ty.parameters, sig.ty.result) = (parameters, result);
        }
        sig
    }
}

/// The function that a type names, or the type itself.
fn named_function(
    tree: &ast::Tree,
    functions: &[(&str, ast::TypeId)],
    source: &str,
    id: ast::TypeId,
) -> ast::TypeId {
    if !functions.is_empty()
        && let ast::Type::Named {
            name, arguments, ..
        } = tree[id]
        && tree[arguments].is_empty()
        && let Some(f) = functions.iter().find(|f| f.0 == name.text(source))
    {
        return f.1;
    }
    id
}

#[derive(Default)]
struct Lambdas {
    defs: Vec<Def>,
    active: Vec<(usize, usize)>, // opening depth and definition
    parameters: bool,
}

impl Lambdas {
    /// A section such as `.append(x)`, or the dot in `f.{a: x, b: y}`.
    fn dot(&mut self, tokens: &[Token], i: usize, depth: usize) {
        if depth != 0 && matches!(tokens[i - 1].kind, CallParen | Comma) {
            self.active.push((depth, self.defs.len()));
            self.defs.push(Def::new(i, 0, 1));
        } else if tokens.get(i + 1).is_some_and(|t| t.kind == LBrace) {
            self.defs.push(Def::builder(i + 1, i + 2));
        }
    }

    // An argument delimiter at the opening depth ends a lambda body.
    fn delimiter(&mut self, tokens: &[Token], i: usize, depth: usize) -> Option<()> {
        if tokens[i].kind == Bar {
            if self.parameters {
                self.parameters = self.active.last()?.0 != depth;
            } else if depth != 0 && matches!(tokens[i - 1].kind, CallParen | Comma) {
                self.parameters = true;
                self.active.push((depth, self.defs.len()));
                self.defs.push(Def::new(i, 0, 1));
            }
        } else if let Some(&(level, id)) = self.active.last()
            && level == depth
        {
            let lambda = &mut self.defs[id];
            if self.parameters {
                (tokens[i].kind == Comma).then_some(())?;
                lambda.arity = lambda.arity.checked_add(1)?;
            } else {
                lambda.end = i.try_into().ok()?;
                self.active.pop();
            }
        }
        Some(())
    }
}

// Walk back over the parameter list, including constructor patterns.
fn head(tokens: &[Token], source: &str, guard: bool) -> Option<Def> {
    let mut d = Def::new(0, 0, 1);
    let mut depth = 0;
    for (i, token) in tokens.iter().enumerate().rev() {
        match token.kind {
            RParen | RBrace => depth += 1,
            RBracket => {
                d.patterns |= MATCHED;
                depth += 1;
            }
            Star | Colon if depth > 1 => (),
            TypeIdent if depth > 0 => {
                use crate::standard::ty::{CONS, ERROR, FALSE, NIL, OK, SUCC, TRUE, ZERO};
                d.patterns |= match token.text(source) {
                    TRUE | FALSE | OK | ERROR | SUCC | ZERO | CONS | NIL => MATCHED,
                    _ => CASES,
                };
            }
            Number | KwIs if depth > 0 => d.patterns |= MATCHED,
            CallParen if depth == 1 => {
                let start = i.checked_sub(1)?;
                // In `then f(x) if ...`, the call belongs to the previous
                // guard. A new head can only follow a complete expression.
                let ends = |k| matches!(k, Ident | TypeIdent | Number | RParen | RBracket);
                (!guard || start == 0 || ends(tokens[start - 1].kind)).then_some(())?;
                (tokens[i + 1].kind != RParen).then_some(())?;
                matches!(tokens[start].kind, Ident | EffectIdent).then_some(())?;
                d.start = narrow(start);
                return Some(d);
            }
            Comma if depth == 1 && tokens[i + 1].kind != RParen => {
                d.arity = d.arity.checked_add(1)?;
            }
            LBrace | LBracket | CallParen | LParen if depth > 1 => {
                depth -= 1;
            }
            Ident | Wild | Comma if depth > 0 => {}
            _ => break,
        }
    }
    None
}

#[derive(Default, Clone)]
pub(crate) struct SetUse {
    /// Whether a `Result` has this set or this name as its error, or more than one set
    /// has this name. Those sets share the type `ERRORS`, so that a value can go from one
    /// to another.
    error: bool,
    /// Whether a declared set has this name.
    listed: bool,
    mentions: usize,
}

/// What the parentheses or brackets around a name are for.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    Result,
    Errors,
    /// The names in `Speed = [Fast, Slow]`.
    Set,
    Other,
}

impl<'a> Prelude<'a> {
    /// `Result(Str, Problem)` makes `Problem` an error set. A constructor that
    /// only makes errors has one mention outside those calls, its declaration, and
    /// needs no fields until a retry keeps them all.
    #[cold]
    pub(crate) fn note_sets(
        &mut self,
        source: &'a str,
        tokens: &[Token],
        inferred: Option<&FxHashSet<String>>,
    ) {
        let uses = Rc::make_mut(self.sets.get_or_insert_default());
        let whole = inferred.is_some();
        let mut depths = Vec::new();
        for (i, t) in tokens.iter().enumerate() {
            match t.kind {
                CallParen if tokens[i - 1].text(source) == "Result" => depths.push(Place::Result),
                // The errors in `Result(Nat, [Late, Early])`.
                LBracket if depths.last() == Some(&Place::Result) => depths.push(Place::Errors),
                LBracket
                    if i > 1 && (tokens[i - 1].kind, tokens[i - 2].kind) == (Eq, TypeIdent) =>
                {
                    depths.push(Place::Set);
                }
                CallParen | LParen | LBracket => depths.push(Place::Other),
                RParen | RBracket => {
                    depths.pop();
                }
                TypeIdent => {
                    let usage = uses.entry(t.text(source)).or_default();
                    let place = depths.last().copied().unwrap_or(Place::Other);
                    if tokens[i + 1].kind == RParen && place == Place::Result {
                        usage.error = true;
                        continue;
                    }
                    let made = makes_error(&tokens[..i], source);
                    let listed = place == Place::Set;
                    usage.error |= place == Place::Errors
                        || made
                        || listed
                            && (usage.listed
                                || inferred.is_some_and(|tags| tags.contains(t.text(source))));
                    usage.listed |= listed;
                    usage.mentions += if whole { 2 } else { usize::from(!made) };
                }
                _ => {}
            }
        }
    }

    fn needs_fields(&self, name: &str, set: &ErrorSet<'_>) -> bool {
        let Some(uses) = &self.sets else { return true };
        let read = |n: &str| uses.get(n).is_none_or(|s| s.mentions > 1);
        read(name) || set.iter().any(|&(n, fields)| fields > 0 && read(n))
    }
}

fn makes_error(before: &[Token], source: &str) -> bool {
    let [.., start, call, open] = before else {
        return false;
    };
    open.kind == CallParen
        && match call.text(source) {
            "set_error" => start.kind == Dot,
            "Error" => matches!(start.kind, Arrow | KwThen | KwElse | KwReturn | Eq),
            _ => false,
        }
}

pub(super) fn dependency(path: &str) -> Result<(), &'static str> {
    let Some((scheme, rest)) = path.split_once("://") else {
        return Ok(());
    };
    let host = rest.split('/').next().unwrap_or_default();
    let host = host
        .rsplit_once(':')
        .filter(|(_, p)| p.parse::<u16>().is_ok())
        .map_or(host, |x| x.0);
    let local = matches!(host, "localhost" | "127.0.0.1" | "[::1]");
    if !(scheme == "https" || scheme == "http" && local) {
        return Err("a dependency URL needs HTTPS");
    }
    let (prefix, file) = rest.rsplit_once('/').unwrap_or(("", ""));
    if rest.contains(['?', '#']) || !bundle(file) {
        return Err("invalid bundle URL");
    }
    let parts = prefix.split(|c: char| !c.is_ascii_digit() && c != '.');
    let version = |s: &&str| {
        let mut fields = s.split('.');
        (0..3).all(|_| fields.next().is_some_and(|n| n.parse::<u64>().is_ok()))
            && fields.next().is_none()
    };
    if parts.filter(version).nth(1).is_some() {
        return Err("a dependency URL has two versions");
    }
    Ok(())
}

/// A bundle has a 32-byte name in base58. Each leading `1` denotes a zero byte.
fn bundle(file: &str) -> bool {
    const DIGITS: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let Some(hash) = file.strip_suffix(".tar.zst") else {
        return false;
    };
    if !(32..=44).contains(&hash.len()) {
        return false;
    }
    let zeroes = hash.bytes().take_while(|&c| c == b'1').count();
    let mut number = num_bigint::BigUint::default();
    for c in hash.bytes().skip(zeroes) {
        let Some(digit) = DIGITS.iter().position(|&d| d == c) else {
            return false;
        };
        number *= 58u8;
        number += digit;
    }
    number.bits().div_ceil(8) + u64::from(narrow(zeroes)) == 32
}

impl<'a> Index<'a> {
    fn new(
        path: &'a Path,
        source: &'a str,
        tokens: &'a [Token],
        (base, record_base): (usize, Ty),
        prelude: &Prelude<'a>,
    ) -> Self {
        Self {
            prelude: prelude.clone(),
            path: Some(path),
            source,
            base,
            record_base,
            tokens: tokens.into(),
            defs: Vec::with_capacity(tokens.len() / 16),
            synonyms: prelude.synonyms.clone(),
            templates: prelude.templates.clone(),
            constraints: prelude.constraints.clone(),
            errors: prelude.errors.iter().map(|e| e.0).zip(0..).collect(),
            error_sets: prelude.errors.iter().map(|e| e.1.clone()).collect(),
            signatures: prelude.signatures.clone(),
            ..Self::default()
        }
    }

    /// Index the definitions of a module that a program can reach, or all of them. The
    /// build script has checked the syntax of every body and left it out.
    pub(crate) fn module(
        module: &'static standard::Module,
        reach: Option<&Reach>,
        next: (usize, Ty),
        prelude: &Prelude<'a>,
    ) -> Result<Self, Diagnostic> {
        let path = Path::new(module.name);
        let mut file = Self::new(path, module.source, module.tokens, next, prelude);
        file.library = true;
        let lambda = |&(start, end, n): &(u32, u32, u16)| file.spanned(wide(start), wide(end), n);
        if let Some(reach) = reach {
            let (outline, lambdas) = reach.definitions(module);
            let lambdas = lambdas.map(lambda).collect();
            if outline.len() > 1 {
                file.read(&outline, None, lambdas)?;
            }
        } else {
            let lambdas = module.lambdas.iter().map(lambda).collect();
            file.read(module.outline, None, lambdas)?;
        }
        Ok(file)
    }

    fn scan(&mut self, tokens: &[Token]) -> Option<(Vec<Def>, bool)> {
        let mut depth = 0usize;
        let (mut signature, mut effect) = (None, None);
        let (mut guarded, mut literals) = (false, false);
        let mut lambdas = Lambdas::default();
        for i in 1..tokens.len() {
            let (prev, kind) = (tokens[i - 1].kind, tokens[i].kind);
            if prev == Question && !matches!(kind, RParen | Comma | Dot | RBracket | RBrace) {
                self.defer();
            }
            match kind {
                Char | Decimal | StrText => literals = true,
                EffectIdent => self.effect(i, &mut effect)?,
                KwElse => guarded = false,
                CallParen | LParen | LBracket | LBrace => depth += 1,
                RBrace | RBracket => depth = depth.checked_sub(1)?,
                Dot => lambdas.dot(tokens, i, depth),
                Comma | Bar | RParen => {
                    lambdas.delimiter(tokens, i, depth)?;
                    depth = depth.checked_sub(usize::from(kind == RParen))?;
                }
                Colon if depth == 0 && prev == Ident => {
                    signature.replace(i - 1).is_none().then_some(())?;
                }
                Colon | Eq if depth != 0 => {}
                Colon if i == 1 => (),
                KwWhere => return None,
                Eq | Colon | KwExpect | KwReturn => {
                    // A constant can have a signature. Leave both to the grammar.
                    signature = signature.filter(|_| depth != 0);
                    self.defer();
                }
                Arrow | KwIf if prev == RParen && depth == 0 => {
                    guarded = self.scan_head(i, &mut signature, guarded, &mut effect)?;
                }
                _ => {}
            }
        }
        (effect.is_none() && signature.is_none() && depth == 0 && lambdas.active.is_empty())
            .then_some((lambdas.defs, literals))
    }

    /// Let the grammar check a definition with bindings or a discarded `?`.
    fn defer(&mut self) {
        if let Some(d) = self.defs.last_mut() {
            d.end = 0;
        }
    }

    fn effect(&self, i: usize, first: &mut Option<usize>) -> Option<()> {
        // Leave passing an effect as an argument to the grammar.
        if matches!(self.tokens.get(i + 1)?.kind, Comma | RParen) {
            return None;
        }
        if self
            .defs
            .last()
            .is_some_and(|d| self.tokens[d.start()].kind == Ident)
        {
            first.get_or_insert(i);
        }
        Some(())
    }

    fn scan_head(
        &mut self,
        i: usize,
        signature: &mut Option<usize>,
        guarded: bool,
        effect: &mut Option<usize>,
    ) -> Option<bool> {
        let guard = self.tokens[i].kind == KwIf;
        let Some(d) = head(&self.tokens[..i], self.source, guard) else {
            // A parenthesized type before an arrow has no clause head.
            return (guard || signature.is_some()).then_some(guarded);
        };
        // The first effect after a pure head must begin the next definition.
        if let Some(at) = effect.take() {
            (d.start() == at).then_some(())?;
        }
        self.declare(d, signature.take(), guarded || d.matched())
            .ok()?;
        // Only effects can discard a value. The grammar distinguishes
        // a call on its own from a call somewhere in its arguments.
        if self.tokens[d.start()].kind == EffectIdent && self.tokens[i + 1].kind == LParen {
            self.defs.last_mut()?.end = 0;
        }
        Some(guard)
    }

    fn record_fields(&mut self, tree: &ast::Tree, id: ast::TypeId) -> Option<Vec<(&'a str, Ty)>> {
        let ast::Type::Record {
            fields,
            open: false,
            ..
        } = tree[id]
        else {
            return None;
        };
        (fields.len() <= MAX_FIELDS).then_some(())?;
        tree[fields]
            .iter()
            .map(|field| {
                let ty = self.schema(tree, field.ty, ast::Run::default())?;
                let name = field.name.text(self.source);
                self.field_errors(tree, field.ty, (name, NAMED_FIELD));
                Some((name, ty))
            })
            .collect()
    }

    // Name every type before reading fields, because types can refer to each other.
    fn declare_types(&mut self, tokens: &[Token], skip: &[Range<usize>]) -> Result<(), Diagnostic> {
        let mut start = 0;
        for body in skip.iter().chain(once(&(tokens.len()..0))) {
            let mut depth = 0;
            for i in start..body.start {
                match tokens[i].kind {
                    LBrace | LBracket | LParen | CallParen => depth += 1,
                    RBrace | RBracket | RParen => depth -= 1,
                    _ => (),
                }
                if depth == 0
                    && matches!(tokens[i].kind, Colon | Eq)
                    && i > start
                    && let Some((at, count)) = type_head(&tokens[..i])
                {
                    self.declare_type(&tokens[at..], i - at, count)?;
                }
            }
            start = body.end;
        }
        Ok(())
    }

    fn declare_type(&mut self, tokens: &[Token], i: usize, arity: usize) -> Result<(), Diagnostic> {
        let name = tokens[0].text(self.source);
        if self.declares_type(name) || !self.in_library() && standard::PRELUDE.contains(&name) {
            return Err(self.at(tokens[0].span(), format!("duplicate type {name}")));
        }
        // `Tree(a) : [` or `Age : Nat`. A set has a type of its own unless a
        // `Result` uses it for errors, and so does a set or record with parameters.
        let rhs = &tokens[i + 1..];
        let alias = tokens[i].kind == Eq;
        let nominal = if !alias {
            true
        } else if arity == 0 {
            self.is_plain_set(tokens)
        } else {
            matches!(rhs[0].kind, LBracket | LBrace)
        };
        if !nominal {
            if rhs[0].kind != KwWhere {
                self.heads
                    .push(Alias::new(name, arity, tokens[0].start, rhs));
            }
            return Ok(());
        }
        // The empty names keep a record literal from having this type.
        let ty = self.add_record(name, vec![("", crate::check::U64)], true)?;
        if arity > 0 {
            self.generics.push((ty, arity));
        }
        if alias && rhs[0].kind == LBracket {
            self.sets.push(ty);
        }
        Ok(())
    }

    /// Whether these tokens declare a set whose values aren't errors.
    fn is_plain_set(&self, tokens: &[Token]) -> bool {
        tokens[2].kind == LBracket
            && tokens[3].kind == TypeIdent
            && self.prelude.sets.as_ref().is_some_and(|uses| {
                !uses[tokens[0].text(self.source)].error && !self.lists_errors(&tokens[3..], uses)
            })
    }

    /// Whether one of the values of a set is an error elsewhere.
    fn lists_errors(&self, tokens: &[Token], uses: &FxHashMap<&str, SetUse>) -> bool {
        let mut depth = 0;
        for t in tokens {
            match t.kind {
                TypeIdent if depth == 0 && uses[t.text(self.source)].error => return true,
                CallParen | LParen | LBracket | LBrace => depth += 1,
                RBracket if depth == 0 => break,
                RParen | RBracket | RBrace => depth -= 1,
                _ => {}
            }
        }
        false
    }

    // Leave out a type with an unsupported field until something uses it.
    fn sum(&mut self, tree: &ast::Tree, d: ast::DataDecl) -> Option<Ty> {
        let name = d.name.text(self.source);
        let ty = self.aliases.iter().find(|a| a.0 == name)?.1;
        let variants = match d.representation {
            DataRepresentation::Sum(all) => narrow(tree[all].len()),
            DataRepresentation::Wrapper(_) => 1,
        };
        let (mut constructors, noted) = (Vec::new(), self.fields.len());
        let mut add =
            |file: &mut Self, name: ast::Name, types: &[ast::TypeId], names: Vec<&'a str>| {
                constructors.push(Constructor {
                    name: name.text(file.source),
                    start: name.0.start,
                    ty,
                    index: narrow(constructors.len()),
                    variants,
                    fields: file.constructor_fields(tree, (d, name), types, &names)?,
                    names,
                });
                Some(())
            };
        match d.representation {
            DataRepresentation::Sum(all) => {
                for c in &tree[all] {
                    add(self, c.name, &tree[c.fields], vec![])?;
                }
            }
            DataRepresentation::Wrapper(t) => match tree[t] {
                ast::Type::Record { fields, open, .. } => {
                    let fields = tree[fields].iter();
                    let types: Vec<_> = fields.clone().map(|f| f.ty).collect();
                    let names = fields.map(|f| f.name.text(self.source)).collect();
                    (!open).then(|| add(self, d.name, &types, names))??;
                }
                _ => add(self, d.name, &[t], vec![])?,
            },
        }
        self.constructors.extend(constructors);
        self.own_fields(noted, ty);
        Some(ty)
    }

    /// The types of the fields of the constructor `name`. Note which errors they can hold.
    fn constructor_fields(
        &mut self,
        tree: &ast::Tree,
        (d, name): (ast::DataDecl, ast::Name),
        types: &[ast::TypeId],
        names: &[&'a str],
    ) -> Option<Cow<'a, [Ty]>> {
        let fields = types.iter().map(|&t| self.schema(tree, t, d.params));
        let fields = fields.collect::<Option<Vec<_>>>()?;
        (fields.len() <= 100).then_some(())?;
        for (i, &t) in types.iter().enumerate() {
            let place = match names.get(i) {
                Some(&name) => (name, NAMED_FIELD),
                None => (name.text(self.source), narrow(i)),
            };
            self.field_errors(tree, t, place);
        }
        Some(fields.into())
    }

    /// The type of errors such as `[Missing, Malformed(Nat)]`, if one has fields.
    /// All the sets of a file share it, so that an error can go from one to another.
    fn union(&mut self, tree: &ast::Tree, id: ast::TypeId) -> Option<Ty> {
        let ast::Type::Variants {
            constructors,
            open: false,
            ..
        } = tree[id]
        else {
            return None;
        };
        let tags = &tree[constructors];
        tags.iter().any(|c| !c.fields.is_empty()).then_some(())?;
        let mut all = Vec::with_capacity(tags.len());
        for tag in tags {
            let fields = tree[tag.fields].iter();
            let fields = fields.map(|&t| self.schema(tree, t, ast::Run::default()));
            let fields = fields.collect::<Option<_>>()?;
            all.push((tag.name.text(self.source), fields));
        }
        let ty = self.union_of(all);
        for tag in tags {
            let noted = self.fields.len();
            let name = self.error_name(tree, tag.name.text(self.source), &tree[tag.fields]);
            for (i, &t) in tree[tag.fields].iter().enumerate() {
                self.field_errors(tree, t, (name, narrow(i)));
            }
            self.own_fields(noted, ty);
        }
        Some(ty)
    }

    /// Say that `ty` has the fields that were noted since there were `first` of them.
    fn own_fields(&mut self, first: usize, ty: Ty) {
        for mut field in self.fields.split_off(first) {
            if field.owner == 0 {
                field.owner = ty;
            }
            if !self.fields.contains(&field) {
                self.fields.push(field);
            }
        }
    }

    /// The type of values such as `Fast` in `[Fast, Slow]`, which only have names. They
    /// can be errors as well.
    fn plain_set(&mut self, set: u32) -> Option<Ty> {
        let set = self.error_sets[wide(set)].iter();
        let all = set.map(|&(name, fields)| (fields == 0).then_some((written_name(name), vec![])));
        let all = all.collect::<Option<_>>()?;
        Some(self.union_of(all))
    }

    fn union_of(&mut self, tags: Vec<(&'a str, Vec<Ty>)>) -> Ty {
        self.union = true;
        self.error_values = true;
        for (name, fields) in tags {
            self.shared_error(name, fields);
        }
        ERRORS
    }

    /// The name of an error in the type `ERRORS`, which this adds unless it is there.
    fn shared_error(&mut self, label: &'a str, fields: Vec<Ty>) -> &'a str {
        let name = written_name(label);
        let own = self.constructors.iter().filter(|c| c.ty == ERRORS);
        let earlier = &self.prelude.tags;
        let known = own.clone().find(|c| {
            is_written(c.name, name) && self.same_fields(&self.signatures, &c.fields, &fields)
        });
        if let Some(c) = known {
            return c.name;
        }
        let known = earlier
            .all
            .iter()
            .find(|t| is_written(t.0, name) && self.same_fields(&earlier.types, &t.1, &fields));
        if let Some(&(known, _)) = known {
            let shared = (name, ERRORS, known);
            if !self.prelude.constructors.contains(&shared) {
                self.prelude.constructors.push(shared);
            }
            return known;
        }
        let has_fields = !fields.is_empty();
        let taken = |name: &str| {
            own.clone().any(|c| c.name == name)
                || earlier.all.iter().any(|t| t.0 == name)
                || has_fields && self.is_plain(name)
        };
        let name = self.unused_name(label, taken);
        let index = narrow(earlier.all.len() + own.count());
        self.constructors.push(Constructor {
            name,
            start: 0,
            ty: ERRORS,
            index,
            variants: 0,
            fields: fields.into(),
            names: vec![],
        });
        name
    }

    /// Whether a set has an error without fields that is called `name`.
    fn is_plain(&self, name: &str) -> bool {
        self.prelude.tags.plain.contains(name)
            || standard::TAGS.iter().any(|t| t.0 == name)
            || self.error_sets.iter().flatten().any(|&t| t == (name, 0))
    }

    /// The source from `name` on, up to where nothing else has that name.
    fn unused_name(&self, label: &'a str, taken: impl Fn(&str) -> bool) -> &'a str {
        let name = written_name(label);
        if !taken(name) {
            return name;
        }
        if name != label {
            return label;
        }
        let start = name
            .as_ptr()
            .addr()
            .checked_sub(self.source.as_ptr().addr());
        let Some(rest) = start.and_then(|start| self.source.get(start..)) else {
            return name;
        };
        let ends = rest.char_indices().map(|(i, _)| i).skip(name.len() + 1);
        let mut longer = ends.map(|end| &rest[..end]);
        longer.find(|name| !taken(name)).unwrap_or(rest)
    }

    /// A set with parameters whose types are in `types`.
    fn generic_set(&self, ty: Ty, parameters: usize, types: &mut Vec<Type>) -> GenericSet<'a> {
        let mut field = |&t: &Ty| match u16::try_from(t) {
            Ok(t) if Ty::from(t) < SCHEMA => Type::Data(t),
            _ => self.copy(self.schema_type(t), types),
        };
        let all = self.constructors.iter().filter(|c| c.ty == ty);
        GenericSet {
            ty,
            parameters,
            values: all
                .map(|c| (c.name, c.fields.iter().map(&mut field).collect()))
                .collect(),
        }
    }

    /// The type of a set such as `[Full(Nat), Partial(Nat)]` with the values of a
    /// declared set that `tags` or this file has.
    fn declared_set(
        &mut self,
        tree: &ast::Tree,
        id: ast::TypeId,
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        let ast::Type::Variants {
            constructors,
            open: false,
            ..
        } = tree[id]
        else {
            return None;
        };
        let tags = &tree[constructors];
        let text = self.source;
        let tags = tags.iter().map(|c| (c.name.text(text), &tree[c.fields]));
        self.match_set(tags, |file, &id| file.atom(tree, id, vars))
    }

    fn match_set<'t, T: 't>(
        &mut self,
        tags: impl ExactSizeIterator<Item = (&'a str, &'t [T])> + Clone,
        mut field_type: impl FnMut(&mut Self, &'t T) -> Option<Type>,
    ) -> Option<Type> {
        let named = |set: &GenericSet<'_>| {
            set.values.len() == tags.len()
                && tags
                    .clone()
                    .all(|(name, _)| set.values.iter().any(|v| v.0 == name))
        };
        let mut types = Vec::new();
        let own = self.generics.iter().filter(|g| self.sets.contains(&g.0));
        let mut own = own.map(|g| self.generic_set(g.0, g.1, &mut types));
        let set = own.find(named);
        let set = set.or_else(|| {
            types.clone_from(&self.prelude.tags.types);
            self.prelude.tags.generic.iter().find(|s| named(s)).cloned()
        })?;
        let mut args = vec![None; set.parameters];
        for (name, actual) in tags {
            let (_, fields) = set.values.iter().find(|v| v.0 == name)?;
            (fields.len() == actual.len()).then_some(())?;
            for (&field, part) in fields.iter().zip(actual) {
                let written = field_type(self, part)?;
                self.bind((&types, field), written, &mut args)
                    .then_some(())?;
            }
        }
        self.name_values(&set);
        let args = args.into_iter().collect::<Option<Vec<_>>>()?;
        if args.is_empty() {
            return Some(Type::Data(set.ty.try_into().ok()?));
        }
        self.apply(set.ty, &args)
    }

    /// Let this file name the values of a set that another one declares.
    fn name_values(&mut self, set: &GenericSet<'a>) {
        if self.constructors.iter().any(|c| c.ty == set.ty) {
            return;
        }
        for &(name, _) in &set.values {
            let shared = (name, set.ty, name);
            if !self.prelude.constructors.contains(&shared) {
                self.prelude.constructors.push(shared);
            }
        }
    }

    /// Let the signatures that inference writes for other files have the values of the
    /// sets that this one declares, whose names those files may not import.
    pub(crate) fn share_sets(&self, shared: &mut Tags<'a>) {
        for &ty in &self.sets {
            if self.generics.iter().all(|g| g.0 != ty) {
                let set = self.generic_set(ty, 0, &mut shared.types);
                shared.generic.push(set);
            }
        }
    }

    /// Whether the fields `a`, whose types are in `types`, are like those of this file.
    fn same_fields(&self, types: &[Type], a: &[Ty], b: &[Ty]) -> bool {
        let same = |(&a, &b): (&Ty, &Ty)| {
            if a.min(b) < SCHEMA {
                return a == b;
            }
            let [a, b] = [a, b].map(|t| wide(t & !SCHEMA));
            self.same_type((types, types[a]), self.signatures[b])
        };
        a.len() == b.len() && a.iter().zip(b).all(same)
    }

    /// Let later files use the errors that this one adds.
    pub(crate) fn share_errors(&mut self, shared: &mut Tags<'a>) {
        for &(ty, parameters) in &self.generics {
            if self.sets.contains(&ty) && shared.generic.iter().all(|s| s.ty != ty) {
                shared
                    .generic
                    .push(self.generic_set(ty, parameters, &mut shared.types));
            }
        }
        let names = self.error_sets.iter().flatten().filter(|t| t.1 == 0);
        shared.plain.extend(names.map(|t| t.0));
        if self.constructors.iter().all(|c| c.ty != ERRORS) {
            return;
        }
        let (tags, own): (Vec<_>, _) = std::mem::take(&mut self.constructors)
            .into_iter()
            .partition(|c| c.ty == ERRORS);
        self.constructors = own;
        for tag in tags {
            let mut field = |&t: &Ty| {
                if t < SCHEMA {
                    return t;
                }
                let t = self.copy(self.schema_type(t), &mut shared.types);
                shared.types.push(t);
                SCHEMA | narrow(shared.types.len() - 1)
            };
            let fields = tag.fields.iter().map(&mut field).collect();
            shared.all.push((tag.name, fields));
            let own = (written_name(tag.name), ERRORS, tag.name);
            self.prelude.constructors.push(own);
        }
    }

    /// Take the errors that every file has added.
    pub(crate) fn declare_errors(&mut self, shared: Tags<'a>) {
        self.constructors.retain(|c| c.ty != ERRORS);
        let tags = shared.all.iter().cloned().zip(0..);
        self.constructors
            .extend(tags.map(|((name, fields), index)| Constructor {
                name,
                start: 0,
                ty: ERRORS,
                index,
                variants: 0,
                fields,
                names: vec![],
            }));
        self.signatures.clone_from(&shared.types);
        self.prelude.tags = shared;
    }

    // Named wrappers have distinct layouts, even when their fields match.
    pub(crate) fn layouts(&self) -> impl Iterator<Item = (Ty, &[(&'a str, Ty)])> {
        self.records
            .iter()
            .enumerate()
            .map(|(i, fields)| (self.record_base + narrow(i), fields.as_slice()))
            .filter(|&(ty, _)| self.methods.iter().all(|m| m.ty != ty))
    }

    fn add_record(
        &mut self,
        name: &'a str,
        fields: Vec<(&'a str, Ty)>,
        nominal: bool,
    ) -> Result<Ty, Diagnostic> {
        let ty = self
            .layout(fields, nominal)
            .ok_or("too many record layouts")?;
        self.aliases.push((name, ty));
        Ok(ty)
    }

    fn layout(&mut self, fields: Vec<(&'a str, Ty)>, nominal: bool) -> Option<Ty> {
        let new = self.record_base + narrow(self.records.len());
        let shared = self.prelude.records.iter();
        let shared = shared.map(|(ty, fields)| (*ty, fields.as_slice()));
        let mut layouts = self.layouts().chain(shared);
        // Records have the same type if their fields are in another order.
        let same = |f: &[(&str, Ty)]| {
            let equal = |a: &(&str, Ty)| {
                let mut all = fields.iter();
                all.any(|b| a.0 == b.0 && (a.1 == b.1 || self.same_schema(a.1, b.1)))
            };
            f.len() == fields.len() && f.iter().all(equal)
        };
        if !nominal && let Some((ty, _)) = layouts.find(|&(_, f)| same(f)) {
            return Some(ty);
        }
        drop(layouts);
        (new < ERRORS).then_some(())?;
        self.records.push(fields);
        Some(new)
    }

    /// Whether this is library code, which can use how numbers and text are stored.
    pub(crate) const fn in_library(&self) -> bool {
        self.library || self.origin.is_some()
    }

    /// An error at a token.
    #[cold]
    pub(crate) fn error(&self, token: usize, message: impl Into<String>) -> Diagnostic {
        self.at(self.tokens[token].span(), message)
    }

    #[cold]
    pub(super) fn at(&self, span: Span, message: impl Into<String>) -> Diagnostic {
        let error = Diagnostic::new(message);
        match (self.path, self.origin) {
            (Some(path), _) => error.at(&modules::source(path, self.source), span),
            (None, Some(entry)) => error.note(format!(
                "this is in `{}`, a function of the standard library",
                entry.key()
            )),
            (None, None) => error,
        }
    }

    #[cold]
    pub(super) fn syntax(&self, errors: Vec<SyntaxError>) -> Diagnostic {
        modules::diagnostic(
            self.path.unwrap_or_else(|| "".as_ref()),
            self.source,
            errors,
        )
    }

    fn read(
        &mut self,
        tokens: &[Token],
        module: Option<&Module>,
        mut lambdas: Vec<Def>,
    ) -> Result<(), Diagnostic> {
        let source = self.source;
        self.names.reserve(tokens.len() / 16);
        // Merge consecutive definitions so sparse exceptions need few ranges.
        let skip: Vec<_> = self
            .defs
            .chunk_by(|a, b| a.end() == b.begin())
            .map(|group| group[0].begin()..group.last().unwrap().end())
            .collect();
        self.declare_types(tokens, &skip)?;
        let (mut cursor, mut types) = (0, construct::Types::default());
        let mut result = Ok(());
        let callbacks = source.contains('|') || source.contains('.');
        let mut visit = |m: &Module| {
            if result.is_err() {
                return;
            }
            result = self.add(m, &mut cursor, &mut types);
            if callbacks {
                for (span, n) in m.tree.lambdas() {
                    let Ok(arity) = u16::try_from(n) else {
                        result = Err("too many lambda parameters".into());
                        return;
                    };
                    lambdas.push(self.lambda(span.start, span.end, arity));
                }
            }
        };
        if let Some(m) = module {
            visit(m);
        } else if !skip.is_empty() {
            if !faun_syntax::try_batches(source, tokens, skip.into_iter(), visit) {
                return Err("invalid definition boundary".into());
            }
        } else {
            faun_syntax::parse_batches(source, tokens, visit)
                .map_err(|errors| self.syntax(errors))?;
        }
        result?;
        types.check(self)?;
        self.add_callbacks(lambdas);
        Ok(())
    }

    /// Add the lambdas. For each type that wraps a record, also add what `Log` in
    /// `logs.map(Log)` calls, and a type for the record itself.
    fn add_callbacks(&mut self, mut lambdas: Vec<Def>) {
        for m in &self.methods {
            let fields = &self.records[wide(m.ty - self.record_base)];
            if fields.iter().any(|f| f.0.is_empty()) {
                continue;
            }
            lambdas.push(Def::new(m.start, m.start + 1, 1));
            let known = self.layouts().any(|(_, l)| {
                l.len() == fields.len() && l.iter().all(|a| fields.iter().any(|b| a.0 == b.0))
            });
            if !known && self.record_base + narrow(self.records.len()) < ERRORS {
                self.records.push(fields.clone());
            }
        }
        for c in self
            .constructors
            .iter()
            .filter(|c| !c.fields.is_empty() && c.names.is_empty())
        {
            let start = self.tokens.partition_point(|t| t.start < c.start);
            lambdas.push(Def::new(
                start,
                start + 1,
                c.fields.len().try_into().unwrap_or(0),
            ));
        }
        lambdas.extend(&self.expectations);
        lambdas.sort_unstable_by_key(|d| d.start);
        self.lambda_start = self.defs.len();
        self.defs.extend(lambdas);
    }

    /// What a type that wraps a record calls to make one.
    pub(crate) fn wrapper(&self, name: &str) -> Option<usize> {
        let m = self.methods.iter().find(|m| m.name == name)?;
        self.callback(m.start)
    }

    fn batch<'t>(&self, module: &'t Module) -> Batch<'a, 't> {
        let tree = &module.tree;
        let functions = module.items.iter().filter_map(|item| match item {
            Item::Alias(a) if a.params.is_empty() && is_function(&tree[a.ty]) => {
                Some((a.name.text(self.source), a.ty))
            }
            _ => None,
        });
        Batch {
            tree,
            vars: vec![],
            callbacks: vec![],
            functions: functions.collect(),
        }
    }

    fn add(
        &mut self,
        module: &Module,
        cursor: &mut usize,
        types: &mut construct::Types<'a>,
    ) -> Result<(), Diagnostic> {
        let mut batch = self.batch(module);
        let tree = batch.tree;
        let (mut items, mut continues) = (module.items.iter(), false);
        while let Some(item) = items.next() {
            match item {
                Item::Clause(c) => {
                    continues = self.clause(&mut batch, cursor, c, None, continues)?;
                    continue;
                }
                Item::Signature(sig) => {
                    let sig = &batch.spelled_out(self.source, *sig);
                    if !self.attach_signature(&mut batch, *sig)? {
                        let Some(Item::Clause(c)) = items.next() else {
                            return Err(self.at(sig.span, "signature without a definition"));
                        };
                        continues = self.clause(&mut batch, cursor, c, Some(*sig), continues)?;
                    }
                    continue;
                }
                Item::Expect(c) => {
                    let d = self.clause_span(tree, cursor, c, None)?.1;
                    self.expectations.push(d);
                }
                Item::Constraints(a) if !self.in_library() => self.constraint_alias(tree, *a)?,
                Item::Alias(a) => self.add_alias(tree, *a)?,
                Item::Data(d) => self.add_data(&mut batch, cursor, *d)?,
                _ => (),
            }
            types.add(self.source, tree, item);
            continues = false;
        }
        Ok(())
    }

    /// Check that the type of an alias has each of its parameters.
    fn uses_parameters(&self, tree: &ast::Tree, a: ast::AliasDecl) -> Result<(), Diagnostic> {
        for &param in &tree[a.params] {
            let body = tree[a.ty].span();
            let start = self.tokens.partition_point(|t| t.start < body.start);
            let mut names = self.tokens[start..]
                .windows(2)
                .take_while(|t| t[0].start < body.end);
            if !names.any(|t| {
                t[0].kind == Ident
                    && t[1].kind != Colon
                    && t[0].text(self.source) == param.text(self.source)
            }) {
                return Err(self.at(param.0, "unused alias parameter"));
            }
        }
        Ok(())
    }

    fn add_alias(&mut self, tree: &ast::Tree, a: ast::AliasDecl) -> Result<(), Diagnostic> {
        if !self.in_library() {
            let scope = self.parameters_of(&tree[a.params], Some(a.name))?;
            self.position(tree, a.ty, signature::Position::Parameter, scope)?;
        }
        self.uses_parameters(tree, a)?;
        self.alias_body(tree, a)
    }

    fn alias_body(&mut self, tree: &ast::Tree, a: ast::AliasDecl) -> Result<(), Diagnostic> {
        let name = a.name.text(self.source);
        if let ast::Type::Variants {
            constructors,
            open: false,
            ..
        } = tree[a.ty]
            && (!a.params.is_empty() || self.scalar(name).is_some_and(|ty| self.sets.contains(&ty)))
        {
            self.sum(
                tree,
                ast::DataDecl {
                    span: a.span,
                    name: a.name,
                    params: a.params,
                    representation: DataRepresentation::Sum(constructors),
                    methods: ast::Run::default(),
                },
            );
            return Ok(());
        }
        if let ast::Type::Record {
            fields,
            open: false,
            ..
        } = tree[a.ty]
            && !a.params.is_empty()
        {
            let types: Vec<_> = tree[fields].iter().map(|f| f.ty).collect();
            let types = types.iter().map(|&t| self.schema(tree, t, a.params));
            let types = types.collect();
            if let (Some(ty), Some(types)) = (self.scalar(name), types) {
                let names = tree[fields]
                    .iter()
                    .map(|f| f.name.text(self.source))
                    .collect();
                self.add_shape(ty, names, types);
            }
            return Ok(());
        }
        self.define_alias(tree, a)
    }

    /// Give the type `ty` to records with these fields, some of which use its
    /// parameters. A literal finds the type by the names.
    fn add_shape(&mut self, ty: Ty, names: Vec<&'a str>, fields: Vec<Ty>) {
        self.constructors.push(Constructor {
            fields: fields.into(),
            names,
            ..Constructor::record(ty, 0, vec![])
        });
        self.shapes.push(ty);
    }

    /// Read an alias such as `Size = {width: Nat}` that the file declares further on.
    fn read_ahead(&mut self, name: &'a str) -> Option<()> {
        let head = self
            .heads
            .iter_mut()
            .find(|h| h.name == name && h.arity == 0)?;
        let (byte, last) = head.body.take()?;
        let start = self.tokens.partition_point(|t| t.start < byte);
        let end = start + 2 + last;
        let mut item = self.tokens.get(start..=end)?.to_vec();
        item.push(*self.tokens.last()?);
        let module = faun_syntax::parse_part(self.source, &item)?;
        match module.items.first() {
            Some(Item::Alias(a)) => self.add_alias(&module.tree, *a).ok(),
            _ => None,
        }
    }

    fn define_alias(&mut self, tree: &ast::Tree, a: ast::AliasDecl) -> Result<(), Diagnostic> {
        let name = a.name.text(self.source);
        if let Some(set) = self.add_errors(tree, a.ty) {
            self.errors.push((name, set));
            let tags = &self.error_sets[wide(set)];
            if !self.prelude.needs_fields(name, tags) {
                self.erased_fields |= tags.iter().any(|&(_, n)| n > 0);
            } else if let Some(ty) = self.union(tree, a.ty) {
                self.aliases.push((name, ty));
            }
            return Ok(());
        }
        let params = &tree[a.params];
        let mut vars = params.iter().map(|p| p.text(self.source)).collect();
        match self.atom(tree, a.ty, &mut vars) {
            Some(t) if self.parts(t).nth(signature::LIMIT).is_some() => {
                return Err(self.at(a.span, "alias expands to more than 10000 parts"));
            }
            Some(t) if !params.is_empty() && vars.len() == params.len() => {
                self.templates.push((name, params.len(), t));
            }
            Some(Type::Data(t)) => self.aliases.push((name, t.into())),
            Some(t @ (Type::Applied(..) | Type::List(_))) => self.synonyms.push((name, t)),
            _ => {}
        }
        Ok(())
    }

    fn sign(
        &mut self,
        d: &mut Def,
        batch: &mut Batch<'a, '_>,
        sig: SignatureDecl,
    ) -> Result<(), Diagnostic> {
        let check = |name: ast::Name, ty: ast::SignatureType| {
            let name = name.text(self.source);
            let arrow = ast::Arrow::of_name(name);
            if let Some(w) = ty.arrow
                && arrow != w.arrow
            {
                let why = format!("the type of {name} needs {}", arrow.text());
                return Err(self.at(w.span, why));
            }
            Ok(())
        };
        check(sig.name, sig.ty)?;
        self.positions(
            batch.tree,
            sig.ty,
            signature::Position::Output,
            sig.constraints.is_empty(),
        )?;
        for &constraint in &batch.tree[sig.constraints] {
            self.check_bound(batch.tree, constraint)?;
            if let ast::Constraint::Member { member, ty, .. } = constraint {
                check(member, ty)?;
            }
        }
        let count = self.outcomes.len();
        d.signature = self.types(batch, sig, d).unwrap_or(u32::MAX);
        d.patterns |= u8::from(self.outcomes.len() > count) * FAILS;
        Ok(())
    }

    /// Name a type of another file, for the signatures that inference found.
    pub(crate) fn adopt(&mut self, from: &Self, name: &str, local: &'a str) {
        let mut shared = Prelude::default();
        shared.share(from, name, local);
        self.prelude.types.append(&mut shared.types);
        self.prelude.constructors.append(&mut shared.constructors);
        for (name, set) in shared.errors {
            self.errors.push((name, narrow(self.error_sets.len())));
            self.error_sets.push(set);
        }
    }

    pub(crate) fn debug_call(&mut self, at: u32) {
        let tokens = &self.tokens;
        for d in &mut self.defs[..self.lambda_start] {
            if tokens[d.start()].start <= at && tokens[d.end()].start > at {
                d.patterns |= DEBUG;
                break;
            }
        }
    }

    /// The functions and constants, without the lambdas.
    pub(crate) fn functions(&self) -> &[Def] {
        &self.defs[..self.lambda_start]
    }

    /// Whether this file has expectations, derived members or signatures to check.
    pub(crate) fn needs_caller(&self) -> bool {
        self.obligations
            || !self.expectations.is_empty()
            || self.functions().iter().any(|d| d.needs_inference())
    }

    pub(crate) fn is_function(&self, def: DefId) -> bool {
        let d = self.functions().get(def.index().wrapping_sub(self.base));
        d.is_some_and(|d| d.arity > 0)
    }

    /// Whether some function or constant needs an inferred signature.
    pub(crate) fn lacks_signature(&self) -> bool {
        self.holes > 0 || self.functions().iter().any(|d| self.lacks(d))
    }

    /// Whether a definition without a signature needs one. A number has a type for
    /// each use.
    pub(crate) fn lacks(&self, d: &Def) -> bool {
        let value = |i: usize| matches!(self.tokens[d.start() + i].kind, LBrace | LBracket);
        let head = self.tokens[d.start()];
        let known = d.signature != 0
            || !matches!(head.kind, Ident | EffectIdent)
            || head.text(self.source) == "main!";
        !known && (d.arity > 0 || value(2))
    }

    /// The records that are the same type in another file with the same fields.
    pub(crate) fn shared_records(&self) -> SharedRecords<'a> {
        let plain = |fields: &[(&str, Ty)]| fields.iter().all(|f| !f.0.is_empty() && f.1 < SCHEMA);
        let records = self.layouts().filter(|l| plain(l.1));
        records.map(|(t, fields)| (t, fields.to_vec())).collect()
    }

    // A signature can need the grammar even when its body doesn't.
    fn attach_signature(
        &mut self,
        batch: &mut Batch<'a, '_>,
        sig: SignatureDecl,
    ) -> Result<bool, Diagnostic> {
        let i = match self.names.get(sig.name.text(self.source)) {
            Some(id) if id.index() - self.base < self.unchecked => id.index() - self.base,
            _ => return Ok(false),
        };
        let d = self.defs[i];
        if d.signature != u32::MAX
            || d.arity() != sig.ty.parameters.len()
            || d.start() == 0
            || self.tokens[d.start() - 1].end != sig.span.end
        {
            return Err(self.at(sig.span, "mismatched signature"));
        }
        let mut d = d;
        self.sign(&mut d, batch, sig)?;
        self.defs[i] = d;
        Ok(true)
    }

    /// Fill in the fields of a declared record, or forget it if a field isn't supported.
    fn wrapped(&mut self, tree: &ast::Tree, name: &str, t: ast::TypeId) -> Option<Ty> {
        let at = self.aliases.iter().position(|a| a.0 == name)?;
        let noted = self.fields.len();
        let Some(fields) = self.record_fields(tree, t) else {
            self.aliases.remove(at);
            return None;
        };
        let ty = self.aliases[at].1;
        self.own_fields(noted, ty);
        self.records[wide(ty - self.record_base)] = fields;
        Some(ty)
    }

    fn add_data(
        &mut self,
        batch: &mut Batch<'a, '_>,
        cursor: &mut usize,
        d: ast::DataDecl,
    ) -> Result<(), Diagnostic> {
        let tree = batch.tree;
        let name = d.name.text(self.source);
        let tags = &tree[d.constructors()];
        let mut names = FxHashSet::default();
        for tag in tags {
            let name = tag.name.text(self.source);
            if !names.insert(name) {
                return Err(self.at(tag.name.0, format!("duplicate constructor {name}")));
            }
        }
        let first = self.constructors.len();
        let scope = self.parameters_of(&tree[d.params], None)?;
        let check = |t| self.position(tree, t, signature::Position::Output, scope);
        match d.representation {
            DataRepresentation::Wrapper(t) => check(t)?,
            DataRepresentation::Sum(cs) => {
                for &t in tree[cs].iter().flat_map(|c| &tree[c.fields]) {
                    check(t)?;
                }
            }
        }
        let ty = match d.representation {
            DataRepresentation::Wrapper(t)
                if d.params.is_empty() && matches!(tree[t], ast::Type::Record { .. }) =>
            {
                self.wrapped(tree, name, t)
            }
            _ => self.sum(tree, d),
        };
        let Some(ty) = ty else {
            return Ok(());
        };
        if !d.params.is_empty() && self.grows(ty, first) {
            return Err(self.at(d.span, "recursive type grows at each step"));
        }
        self.add_methods(batch, cursor, d, ty)
    }

    fn enter_methods(&mut self, d: ast::DataDecl, cursor: usize, ty: Ty) {
        let name = d.name.text(self.source);
        // Methods share the file's definition IDs with ordinary functions.
        self.methods.push(Methods {
            name,
            start: self.tokens.partition_point(|t| t.start < d.name.0.start),
            ty,
            body: cursor..cursor,
            names: std::mem::take(&mut self.names),
            equality: false,
            ordered: false,
            printable: false,
        });
    }

    fn add_methods(
        &mut self,
        batch: &mut Batch<'a, '_>,
        cursor: &mut usize,
        d: ast::DataDecl,
        ty: Ty,
    ) -> Result<(), Diagnostic> {
        let tree = batch.tree;
        self.enter_methods(d, *cursor, ty);
        let (mut signature, mut more) = (None, false);
        let (mut equality, mut ordered, mut printable) = (false, false, false);
        for method in &tree[d.methods] {
            match method {
                MethodItem::Signature(s) => {
                    equality |= s.name.text(self.source) == "equals";
                    ordered |= s.name.text(self.source) == "compare";
                    printable |= s.name.text(self.source) == "inspect";
                    signature = Some(*s);
                }
                MethodItem::Expect(c) => {
                    let d = self.clause_span(tree, cursor, c, None)?.1;
                    self.expectations.push(d);
                }
                MethodItem::Clause(c) => {
                    more = self.clause(batch, cursor, c, signature.take(), more)?;
                }
                MethodItem::Error(_) => (),
            }
        }
        let methods = self.methods.last_mut().unwrap();
        methods.body.end = *cursor;
        methods.equality = equality || ordered;
        methods.ordered = ordered;
        methods.printable = printable || self.names.contains_key("inspect");
        std::mem::swap(&mut methods.names, &mut self.names);
        if equality && ordered {
            return Err(self.at(d.span, "compare already supplies equals"));
        }
        for method in &tree[d.methods] {
            if let MethodItem::Signature(s) = *method {
                self.check_method(tree, d, s, ty)?;
            }
        }
        Ok(())
    }

    /// Check the requested implementation even when no caller needs it.
    fn check_method(
        &mut self,
        tree: &ast::Tree,
        d: ast::DataDecl,
        sig: SignatureDecl,
        ty: Ty,
    ) -> Result<(), Diagnostic> {
        let name = sig.name.text(self.source);
        let explicit = self.methods.last().unwrap().names.contains_key(name);
        self.obligations |= !explicit;
        if name == "compare" {
            let result = tree[sig.ty.result];
            let order = match result {
                ast::Type::Named {
                    name, arguments, ..
                } if name.text(self.source) == "Order" => arguments.is_empty(),
                _ => {
                    matches!(self.atom(tree, sig.ty.result, &mut Vec::new()), Some(Type::Data(t)) if Some(Ty::from(t)) == self.scalar("Order"))
                }
            };
            if !order && !matches!(result, ast::Type::Hole { .. }) {
                return Err(self.at(sig.span, "compare must return Order"));
            }
            if !explicit && self.record_payload(tree, d) {
                return Err(self.at(sig.span, "a record has no order"));
            }
        }
        if explicit || self.in_library() {
            return Ok(());
        }
        if !crate::front::Derived::ALL.iter().any(|d| d.name() == name) {
            return Err(self.at(sig.span, format!("missing definition of {name}")));
        }
        if !self.can_derive(tree, sig, ty, name) {
            return Err(self.at(
                sig.span,
                format!("cannot derive {name} with this signature"),
            ));
        }
        Ok(())
    }

    /// Comparing a constructor would compare the record it contains.
    fn record_payload(&self, tree: &ast::Tree, d: ast::DataDecl) -> bool {
        let record = |&id: &ast::TypeId| match tree[id] {
            ast::Type::Record { .. } => true,
            ast::Type::Named { name, .. } => self
                .scalar(name.text(self.source))
                .is_some_and(|t| self.layouts().any(|l| l.0 == t)),
            _ => false,
        };
        match d.representation {
            DataRepresentation::Wrapper(t) => record(&t),
            DataRepresentation::Sum(tags) => tree[tags]
                .iter()
                .any(|tag| tree[tag.fields].iter().any(record)),
        }
    }

    fn can_derive(&mut self, tree: &ast::Tree, sig: SignatureDecl, ty: Ty, name: &str) -> bool {
        let mut vars = Vec::new();
        let mut head = |id| match self.atom(tree, id, &mut vars)? {
            Type::Data(t) => Some(Ty::from(t)),
            Type::Applied(i, n) => Some(self.all_types().applied(i, n).0),
            _ => None,
        };
        if sig.ty.arrow() != ast::Arrow::Pure {
            return false;
        }
        let [a, more @ ..] = &tree[sig.ty.parameters] else {
            return false;
        };
        if head(*a) != Some(ty) {
            return false;
        }
        match (name, more) {
            ("equals", &[b]) => {
                head(b) == Some(ty) && head(sig.ty.result) == Some(crate::check::BOOL)
            }
            ("compare", &[b]) => {
                head(b) == Some(ty) && !matches!(tree[sig.ty.result], ast::Type::Hole { .. })
            }
            ("inspect", []) => head(sig.ty.result) == Some(crate::check::TEXT),
            ("hash_into", &[b]) => {
                matches!(self.atom(tree, b, &mut vars), Some(t @ Type::Variable(_, false)) if self.atom(tree, sig.ty.result, &mut vars) == Some(t))
            }
            _ => false,
        }
    }

    pub(crate) fn find(&self, at: usize, name: &str) -> Result<Option<DefId>, String> {
        let owner = self.methods.iter().find(|m| m.body.contains(&at));
        let member = owner.and_then(|m| m.names.get(name)).copied();
        bare(name, member, self.names.get(name).copied())
    }

    pub(crate) fn enclosing(&self, lambda: Def) -> Option<usize> {
        let deferred = &self.defs[..self.unchecked];
        let i = deferred.partition_point(|d| d.end <= lambda.start);
        (deferred.get(i)?.start < lambda.start).then_some(self.base + i)
    }

    /// What `xs.map(Leaf)` calls.
    pub(crate) fn maker(&self, c: &Constructor<'_>) -> Option<DefId> {
        let start = self.tokens.partition_point(|t| t.start < c.start);
        DefId::new(self.base + self.callback(start)?)
    }

    pub(crate) fn callback(&self, start: usize) -> Option<usize> {
        let i = self.defs[self.lambda_start..]
            .binary_search_by_key(&start, |d| d.start())
            .ok()?;
        Some(self.lambda_start + i)
    }

    fn lambda(&self, start: u32, end: u32, arity: u16) -> Def {
        let at = |byte| self.tokens.partition_point(|t| t.start < byte);
        self.spanned(at(start), at(end), arity)
    }

    fn spanned(&self, start: usize, end: usize, arity: u16) -> Def {
        if self.tokens[start].kind == LBrace {
            return Def::builder(start, end);
        }
        Def::new(start, end, arity)
    }

    /// The names in every `Error(Name)` of the definitions.
    pub(crate) fn bare_errors(&self) -> impl Iterator<Item = &'a str> {
        let defs = self.defs[..self.lambda_start].iter();
        let windows = defs.flat_map(|d| self.tokens[d.start()..d.end()].windows(4));
        let written = windows.filter(|t| {
            t[2].kind == TypeIdent
                && t[1].kind == CallParen
                && t[3].kind == RParen
                && t[0].text(self.source) == standard::ty::ERROR
        });
        written.map(|t| t[2].text(self.source))
    }

    /// The definition and the type that come after this file's. Inferred signatures
    /// can have records that the file doesn't name.
    pub(crate) const fn end(&self) -> (usize, Ty) {
        let room = if self.library { 0 } else { 32 };
        let types = self.record_base + narrow(self.records.len()) + room;
        (self.base + self.defs.len(), types)
    }

    /// Let later files use the types of a library module.
    pub(crate) fn publish(&self, module: &standard::Module, prelude: &mut Prelude<'a>) {
        for &name in module.types {
            if let Some(ty) = self.scalar(name) {
                prelude.types.push((name, ty, self.parameters(ty)));
            }
        }
        let open = self.constructors.iter();
        let open = open.filter(|c| module.constructors.contains(&c.name));
        prelude
            .constructors
            .extend(open.map(|c| (c.name, c.ty, c.name)));
    }

    /// Only a type with visible constructors may export them.
    pub(crate) fn export_type(&self, export: ast::Export) -> Result<(), Diagnostic> {
        let name = export.name.text(self.source);
        if Prelude::default().share(self, name, name).is_none() {
            return Err(self.at(export.name.0, format!("unknown export {name}")));
        }
        let visible = self
            .scalar(name)
            .is_some_and(|ty| !self.prelude.sealed.contains(&ty));
        if export.constructors && (!visible || self.heads.iter().any(|a| a.name == name)) {
            return Err(self.at(
                export.name.0,
                format!("cannot export constructors of {name}"),
            ));
        }
        Ok(())
    }

    pub(crate) fn declares_type(&self, name: &str) -> bool {
        self.aliases.iter().any(|a| a.0 == name) || self.heads.iter().any(|a| a.name == name)
    }

    /// Whether the file declares a type or a constructor with this name.
    pub(crate) fn declares(&self, name: &str) -> bool {
        self.declares_type(name) || self.constructors.iter().any(|c| c.name == name)
    }

    /// Whether this is a constructor's name and not the name of a type.
    pub(crate) fn only_constructor(&self, name: &str) -> bool {
        let Prelude {
            types,
            constructors,
            ..
        } = &self.prelude;
        let own = self.constructors.iter().any(|c| c.name == name);
        (own || constructors.iter().any(|c| c.0 == name))
            && !self.declares_type(name)
            && types.iter().all(|t| t.0 != name)
            || matches!(name, standard::ty::TRUE | standard::ty::FALSE)
    }

    /// The constructors of tuples and results.
    pub(crate) fn builtin() -> Self {
        // The front end writes the bodies of these methods.
        let source = "equals compare hash_into inspect |a, b| (a, b), |a| Ok(a) expect";
        let methods = crate::front::Derived::ALL.len();
        let tokens = faun_syntax::lex::lex(source).unwrap_or_default();
        let (end, ok) = (tokens.len() - 2, tokens.len() - 9);
        let defs = (0..methods).map(|i| Def::new(i, i, 2));
        let lambdas = [
            Def::new(methods, ok - 1, 2),
            Def::new(ok, end, 1),
            Def::new(end, end + 1, 0),
        ];
        let tuples = (0..=BUILTIN_FIELDS.len()).map(|n| (TUPLES + narrow(n), n));
        let tuples = tuples.chain([(PAIR, 2)]);
        let tuples = tuples.map(|(t, n)| Constructor::record(t, n, vec![]));
        Self {
            library: true,
            source,
            tokens: tokens.into(),
            defs: defs.chain(lambdas).collect(),
            lambda_start: methods,
            record_base: ERRORS,
            records: vec![ERROR.to_vec()],
            signatures: (0..8).map(|i| Type::Variable(i, false)).collect(),
            constructors: tuples.collect(),
            ..Self::default()
        }
    }

    // The build script has already parsed and indexed the library clauses.
    pub(crate) fn library(entry: &'static standard::Entry, base: usize) -> Option<Self> {
        let source = entry.code().1;
        let tokens = faun_syntax::lex::lex(source).ok()?;
        let mut def = Def::new(0, tokens.len() - 1, entry.arity.into());
        def.patterns = u8::from(entry.matched) * MATCHED + u8::from(entry.cases) * CASES;
        let mut file = Self {
            base,
            source,
            tokens: tokens.into(),
            origin: Some(entry),
            defs: Vec::with_capacity(entry.lambdas().len() + 1),
            lambda_start: 1,
            ..Self::default()
        };
        file.defs.push(def);
        for &(start, end, n) in entry.lambdas() {
            file.defs
                .push(file.lambda(start.into(), end.into(), n.into()));
        }
        Some(file)
    }

    fn check_callbacks(
        &self,
        batch: &mut Batch<'a, '_>,
        same: bool,
        patterns: &[ast::PatternId],
        sig: Option<SignatureDecl>,
    ) -> Result<(), Diagnostic> {
        let slots = &mut batch.callbacks;
        let tree = batch.tree;
        if !same {
            slots.clear();
            slots.resize(patterns.len(), None);
            if let Some(sig) = sig {
                for (slot, &id) in slots.iter_mut().zip(&tree[sig.ty.parameters]) {
                    if let ast::Type::Function { arrow, .. } = tree[id] {
                        *slot = Some(arrow == ast::Arrow::Effect);
                    }
                }
            }
        }
        for (slot, &id) in slots.iter_mut().zip(patterns) {
            let pattern = tree[id];
            let effect = matches!(pattern, Pattern::Bind(n) if n.is_effect(self.source));
            if !matches!(pattern, Pattern::Wild(_)) && *slot.get_or_insert(effect) != effect {
                return Err(self.at(pattern.span(), "callback name and arrow disagree"));
            }
        }
        Ok(())
    }

    /// A local can be updated only by reading it. The field in
    /// `r.x` and the label in `{x: y}` do not read a local named `x`.
    pub(crate) fn reads(&self, tokens: &[Token]) -> impl Iterator<Item = &'a str> {
        tokens
            .iter()
            .enumerate()
            .filter(|&(i, t)| {
                matches!(t.kind, Ident | EffectIdent)
                    && (i == 0 || tokens[i - 1].kind != Dot)
                    && tokens.get(i + 1).is_none_or(|t| t.kind != Colon)
            })
            .map(|(_, t)| t.text(self.source))
    }

    pub(super) fn check_clause(&self, tree: &ast::Tree, clause: &Clause) -> Result<(), Diagnostic> {
        for id in tree.branches(clause.results).flat_map(ast::Branch::exprs) {
            self.check_body(tree, id)?;
        }
        Ok(())
    }

    fn check_body(&self, tree: &ast::Tree, id: ast::ExprId) -> Result<(), Diagnostic> {
        use ast::ExprKind::{Call, Member, Method, Name};
        if let Call(_, args)
        | Method {
            arguments: args, ..
        } = tree[id].kind
            && !tree.is_effect_call(id, self.source)
        {
            for &arg in &tree[args] {
                if let Name(name) | Member(_, name) = tree[tree.bare(arg)].kind
                    && name.is_effect(self.source)
                    && !self.library
                {
                    return Err(self.at(name.0, "a pure function cannot take an effect"));
                }
            }
        }
        self.receiver(tree, id)?;
        tree.try_for_each_child(id, |child| self.check_body(tree, child))
    }

    fn clause_span(
        &self,
        tree: &ast::Tree,
        cursor: &mut usize,
        clause: &Clause,
        sig: Option<SignatureDecl>,
    ) -> Result<(Option<usize>, Def), Diagnostic> {
        // Items are ordered. Each token is visited at most once.
        let mut effect = None;
        let mut passes = false;
        let mut token_at = |byte| {
            if self.library {
                // Nothing has checked the tokens between the definitions in use.
                *cursor += self.tokens[*cursor..].partition_point(|t| t.start < byte);
            }
            while self.tokens[*cursor].start < byte {
                let t = self.tokens[*cursor];
                if t.kind == EffectIdent && t.start >= clause.span.start {
                    effect.get_or_insert(*cursor);
                    passes |= matches!(self.tokens[*cursor + 1].kind, Comma | RParen);
                }
                *cursor += 1;
            }
            *cursor
        };
        let signature = sig.map(|s| token_at(s.span.start));
        let arity = u16::try_from(clause.patterns.len()).map_err(|_| "too many parameters")?;
        let d = Def::new(
            token_at(clause.span.start),
            token_at(clause.span.end),
            arity,
        );
        if let Some(i) = effect
            && !clause.name.is_effect(self.source)
            && !self.library
        {
            return Err(self.error(i, "effect in a pure function"));
        }
        if passes || sig.is_none() && !self.in_library() {
            self.check_clause(tree, clause)?;
        }
        Ok((signature, d))
    }

    fn clause<'m>(
        &mut self,
        batch: &mut Batch<'a, 'm>,
        cursor: &mut usize,
        clause: &'m Clause,
        sig: Option<SignatureDecl>,
        continues: bool,
    ) -> Result<bool, Diagnostic> {
        let source = self.source;
        let patterns = &batch.tree[clause.patterns];
        if sig.is_some_and(|s| s.ty.parameters.len() != patterns.len()) {
            let name = clause.name.text(source);
            return Err(self.at(clause.name.0, format!("mismatched signature for {name}")));
        }
        let (signature, mut d) = self.clause_span(batch.tree, cursor, clause, sig)?;
        let more = clause.results.otherwise.is_none()
            || patterns
                .iter()
                .any(|&p| !matches!(batch.tree[p], Pattern::Bind(_) | Pattern::Wild(_)));
        if clause.name.is_effect(source) {
            let name = clause.name.text(source);
            let same = self.defs.last().is_some_and(|f| {
                f.end() == d.start() && self.tokens[f.start()].text(source) == name
            });
            if same || more || sig.is_some() {
                self.check_callbacks(batch, same, patterns, sig)?;
            }
        }
        let matched = patterns.iter().any(|&p| tests(batch.tree[p], source));
        let cases = needs_cases(batch.tree, clause);
        d.patterns = u8::from(matched) * MATCHED + u8::from(cases) * CASES;
        if let Some(sig) = sig {
            // A signature outside the native subset only matters if called.
            self.sign(&mut d, batch, sig)?;
        }
        self.declare(d, signature, continues)
            .map_err(|message| self.error(d.start(), message))?;
        Ok(more)
    }

    // A type variable, or a second arrow for a callback, leaves a part to the
    // caller. The syntax of the signature says which part.
    fn needs_body(&self, head: &[Token]) -> bool {
        let mut arrows = 0;
        head.iter().any(|t| {
            arrows += u8::from(t.kind == Arrow);
            t.kind == Ident || arrows > 1 && !self.in_library()
        })
    }

    fn declare(
        &mut self,
        mut d: Def,
        signature: Option<usize>,
        continues: bool,
    ) -> Result<(), String> {
        let scan = d.end == 0;
        let name = self.tokens[d.start()].text(self.source);
        if name == "dbg" {
            return Err("reserved name dbg".into());
        }
        let first = signature.unwrap_or_else(|| d.start());
        if let Some(prev) = self.defs.last_mut() {
            if (scan || prev.end() == first) && self.tokens[prev.start()].text(self.source) == name
            {
                let more = continues || scan && (prev.matched() || prev.cases());
                if signature.is_some() || prev.arity() != d.arity() || !more {
                    return Err(format!("duplicate or incompatible clause for {name}"));
                }
                prev.extend(d);
                return Ok(());
            }
            if scan && prev.end != 0 {
                prev.end = narrow(first);
            }
        }
        if let Some(start) = signature {
            if start + 2 >= d.start() || self.tokens[start].text(self.source) != name {
                return Err(format!("signature does not match {name}"));
            }
            if scan {
                d.signature = self.simple_signature(start, d).unwrap_or(u32::MAX);
            }
        }
        if scan {
            if d.signature != u32::MAX || !self.needs_body(&self.tokens[first + 1..d.start()]) {
                d.end = narrow(self.tokens.len() - 1);
            }
        } else {
            let id = DefId::new(self.base + self.defs.len()).ok_or("too many definitions")?;
            if self.names.insert(name, id).is_some() {
                return Err(format!("duplicate definition of {name}"));
            }
        }
        self.defs.push(d);
        Ok(())
    }
}

/// Whether a pattern without nested ones can fail to match.
fn tests(pattern: Pattern, source: &str) -> bool {
    use crate::standard::ty::{CONS, ERROR, FALSE, NIL, OK, SUCC, TRUE, ZERO};
    match pattern {
        Pattern::As { .. } | Pattern::List { .. } | Pattern::Number { .. } => true,
        Pattern::Constructor { name, .. } => {
            matches!(
                name.text(source),
                TRUE | FALSE | OK | ERROR | SUCC | ZERO | CONS | NIL
            )
        }
        _ => false,
    }
}

#[test]
fn an_outline_gives_the_same_definitions_as_the_whole_module() {
    let base = (0, crate::check::RECORD);
    let path = Path::new("module.fn");
    for m in standard::LIBRARIES.iter().flat_map(|l| l.modules) {
        let mut whole = Index::new(path, m.source, m.tokens, base, &Prelude::default());
        whole.library = true;
        whole.read(m.tokens, None, vec![]).unwrap();
        let short = Index::module(m, None, base, &Prelude::default()).unwrap();
        let summary = |file: &Index<'_>| {
            let def = |d: &Def| (d.start, d.end, d.arity, d.patterns, d.signature);
            let defs: Vec<_> = file.defs.iter().map(def).collect();
            let methods: Vec<_> = file.methods.iter().map(|m| m.body.clone()).collect();
            format!("{defs:?} {methods:?} {}", file.signatures.len())
        };
        assert_eq!(summary(&short), summary(&whole), "{}", m.name);
    }
}
