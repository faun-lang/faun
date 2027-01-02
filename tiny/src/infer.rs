//! Infer a signature for each function that has none.
//!
//! The front end reads a function once for each set of argument types, and needs
//! to know early what a call returns. Inference projects each scheme into
//! numbered slots for the index. Written signatures constrain those same slots.
//!
//! The code generator also can't check a function before it has a caller, if its
//! signature has type variables or callbacks. This pass checks those.
//!
//! A function's type can depend on its caller, as in `f(x) -> x + 1`. Where every
//! caller agrees, the signature has the caller's types. A call can still decide a layout by
//! specializing the body when the scheme leaves it open.
//!
//! The pass reads the functions that need it, and those that use one whose type
//! depends on its callers. It parses no other bodies.
mod body;
mod members;
mod resources;
mod terms;
pub(super) use resources::resource;
mod written;

use crate::{index::Index, standard, wide};
use body::Body;
use faun_syntax::{
    ast::{self, Exposure, Item, MethodItem, Module, SignatureDecl, Tree},
    lex::{
        Kind::{self, Arrow, Eof, Ident, RParen, Wild},
        Token,
    },
};
use members::Constraint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::{cell::OnceCell, rc::Rc};
use terms::{GENERIC, Head, T, Term, Terms};
pub(crate) use written::Shape;
use written::{Declared, Projection, Scope};

/// A file and what it imports.
pub(super) struct File<'a> {
    index: &'a Index<'a>,
    /// The file with a name in place of each body.
    outline: Module,
    /// The places of its definitions in the index, in the order of the source.
    order: Vec<usize>,
    /// The clauses of each definition that the pass reads.
    bodies: Vec<OnceCell<Module>>,
    /// The names from other files, by their place in the list of files.
    imports: Vec<(usize, Exposure)>,
    /// The names from the library, and the module of each.
    library: Vec<(&'a str, Exposure)>,
}

impl<'a> File<'a> {
    pub(super) fn new(
        index: &'a Index<'a>,
        imports: Vec<(usize, Exposure)>,
        library: Vec<(&'a str, Exposure)>,
    ) -> Option<Self> {
        let defs = index.functions();
        let mut order: Vec<_> = (0..defs.len()).collect();
        order.sort_unstable_by_key(|&i| defs[i].start());
        let mut outline = Vec::new();
        let mut next = 0;
        for &i in &order {
            let (start, end) = (defs[i].start(), defs[i].end());
            outline.extend_from_slice(&index.tokens[next..=start + 1]);
            // `f(_) -> body` or `x = body`.
            let head = if defs[i].arity() > 0 {
                &[Wild, RParen, Arrow][..]
            } else {
                &[]
            };
            let last = index.tokens[end - 1];
            let part = |&kind: &Kind| Token { kind, ..last };
            outline.extend(head.iter().chain(&[Ident]).map(part));
            next = end;
        }
        outline.extend_from_slice(&index.tokens[next..]);
        Some(Self {
            index,
            outline: faun_syntax::parse_tokens(index.source, outline).ok()?.0,
            bodies: order.iter().map(|_| OnceCell::new()).collect(),
            order,
            imports,
            library,
        })
    }

    /// The tokens of the definition at a place in `order`.
    fn tokens(&self, at: usize) -> &'a [Token] {
        let def = self.index.functions()[self.order[at]];
        &self.index.tokens[def.start()..def.end()]
    }

    fn body(&self, at: usize) -> &Module {
        self.bodies[at].get_or_init(|| {
            let mut tokens = self.tokens(at).to_vec();
            tokens.extend(tokens.last().map(|t| Token {
                kind: Eof,
                start: t.end,
                ..*t
            }));
            faun_syntax::parse_part(self.index.source, &tokens).unwrap_or_default()
        })
    }
}

/// The binding of a literal in a specialized body.
#[derive(Clone, Copy)]
pub(crate) enum Number {
    Integer(crate::check::Ty),
    Parameter(usize),
}

/// What a call needs before it can specialize the body. The slots of each
/// requirement refer to the same variables as the parameters and the result.
pub(crate) struct Projected {
    pub(crate) parts: Vec<Shape>,
    pub(crate) open: bool,
    pub(crate) members: Vec<Member>,
}

pub(crate) struct Member {
    pub(crate) variable: usize,
    pub(crate) name: String,
    pub(crate) arity: usize,
    pub(crate) result: Shape,
}

/// The signatures that inference found.
#[derive(Default)]
pub(super) struct Signatures {
    /// A body can be checked even when its type cannot be written. Keep its
    /// verdict for the definitions the front end never reaches.
    pub(super) checked: FxHashMap<usize, Option<Error>>,
    /// The file and the place in its index of each definition, the signature, and
    /// whether something else limits what its type variables can be.
    pub(super) all: Vec<(usize, usize, Projected)>,
    /// The types that a file has no name for: the file, the file that declares the
    /// type, its name there and the name in the signatures.
    pub(super) types: Vec<(usize, usize, String, String)>,
    /// The file and the place of each literal that is an argument or an item, and its
    /// type.
    pub(super) numbers: Vec<(usize, u32, Number)>,
    /// The same for each `[]`, each value such as `Map.empty` and each pattern for a value
    /// of a set, as a signature.
    pub(super) empties: Vec<(usize, u32, Shape)>,
    /// The file and the place in its index of each definition that returns a number
    /// whose type each call decides.
    pub(super) varied: Vec<(usize, usize)>,
}

#[derive(Clone, Copy)]
enum Named {
    Type(u32),
    Alias(usize, ast::AliasDecl),
}

#[derive(Clone, Copy)]
enum Known<'a> {
    Def(usize),
    Library(&'a str, &'a str),
}

struct Scoped<'a> {
    file: &'a File<'a>,
    source: &'a str,
    /// The types and signatures in the file.
    tree: &'a Tree,
    types: FxHashMap<&'a str, Named>,
    /// The type and original name of each constructor. Two owners need a qualifier.
    constructors: FxHashMap<&'a str, Option<(u32, &'a str)>>,
    bounds: FxHashMap<&'a str, ast::ConstraintAliasDecl>,
    names: FxHashMap<&'a str, Known<'a>>,
    /// The aliases for sets of tags.
    sets: Vec<(&'a str, T)>,
    /// The aliases for records.
    records: Vec<(&'a str, T)>,
}

impl<'a> Scoped<'a> {
    fn constructor(&mut self, local: &'a str, maker: (u32, &'a str)) {
        let entry = self.constructors.entry(local).or_insert(Some(maker));
        if *entry != Some(maker) {
            *entry = None;
        }
    }

    fn new(file: &'a File<'a>) -> Self {
        Self {
            file,
            source: file.index.source,
            tree: &file.outline.tree,
            types: FxHashMap::default(),
            constructors: FxHashMap::default(),
            bounds: bounds(file),
            names: FxHashMap::default(),
            sets: Vec::new(),
            records: Vec::new(),
        }
    }
}

#[derive(Clone, Debug)]
struct Scheme<'a> {
    ty: T,
    constraints: Rc<[Constraint<'a>]>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    New,
    /// Its body is being read, at this level.
    Active(u32),
    /// Its body is read, and it is part of a recursion that isn't.
    Waiting(u32),
    Done,
}

/// The types that callers give one variable.
enum Choice {
    Unknown,
    One(T),
    Several,
}

struct Def<'a> {
    file: usize,
    /// Its place in the file's `order`.
    at: usize,
    name: &'a str,
    /// The type whose block it is in.
    owner: Option<u32>,
    signature: Option<SignatureDecl>,
    /// Whether its signature has no hole. `parse : Str -> _` has one.
    whole: bool,
    /// Whether it is a value, without parameters.
    value: bool,
    state: State,
    scheme: Scheme<'a>,
    /// What its types didn't settle by the end of the body.
    unsettled: Vec<(Constraint<'a>, u32)>,
    /// The first definition of the recursion that it is in.
    group: usize,
    failed: bool,
    /// The place and the type of each literal that is an argument or an item in it.
    literals: Vec<(u32, T)>,
    /// The same for each record, each `[]` and each value such as `Map.empty`.
    empties: Vec<(u32, T)>,
    error: Option<(ast::Span, String)>,
    /// Each variable and its type at a call. `None` if nothing calls this definition.
    uses: Option<Vec<(T, T)>>,
}

/// A use of a definition, which can need more uses once its types are known.
struct Origin {
    /// The type of the definition, and that of the use.
    of: T,
    ty: T,
    parent: u32,
    depth: u32,
}

struct Infer<'a> {
    terms: Terms<'a>,
    files: Vec<Scoped<'a>>,
    types: Vec<Declared<'a>>,
    library_types: FxHashMap<&'a str, Option<u32>>,
    library: FxHashMap<(&'a str, &'a str), Option<Scheme<'a>>>,
    /// The types of aliases that have no variables, by file and place.
    aliases: FxHashMap<(Option<usize>, u32), T>,
    defs: Vec<Def<'a>>,
    expectations: Vec<(usize, Option<u32>, ast::Clause)>,
    /// The literals and the empty values in them, and the file of each.
    expected: Vec<(usize, Literals, Literals)>,
    /// The definitions in the order in which their bodies ended.
    order: Vec<usize>,
    /// Whether the pass has read each body.
    seen: Vec<bool>,
    /// The groups of [`Def::group`] that something else uses.
    used: FxHashSet<usize>,
    bindings: FxHashMap<T, T>,
    waiting: Vec<usize>,
    /// The lowest level of an unfinished definition that the last body used.
    lowest: u32,
    nested: u32,
    rigid: u32,
    /// The uses of definitions, and the one whose constraints are being settled.
    origins: Vec<Origin>,
    origin: u32,
    body: Body<'a>,
    /// Conflicts that specializing a call can hide, such as two types of
    /// one generic method or two payloads of an error whose fields are erased.
    conflict: Option<Error>,
}

/// A file, a place in it and what is wrong there.
pub(super) type Error = (usize, ast::Span, String);

/// Places in a file and the types of what is there.
type Literals = Vec<(u32, T)>;

/// Check the definitions that the code generator didn't reach.
pub(super) fn check<'a>(
    files: &'a [File<'a>],
    unused: impl Fn(&Index<'_>, usize) -> bool,
) -> Result<(), Error> {
    let mut infer = Infer::new(files);
    for id in 0..infer.defs.len() {
        let (file, at) = infer.indexed(id);
        if unused(file, at) && !infer.seen[id] {
            infer.read(id, 1);
        }
    }
    infer.finish_all();
    for id in 0..infer.defs.len() {
        let (file, at) = infer.indexed(id);
        if unused(file, at) {
            infer.check(id)?;
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Needed,
    Files,
    All,
}

/// Infer the missing signatures, and check the functions that the code generator
/// can't check without a caller. With `Mode::All`, read every definition.
pub(super) fn signatures<'a>(files: &'a [File<'a>], mode: Mode) -> Result<Signatures, Error> {
    let mut infer = Infer::new(files);
    let all = matches!(mode, Mode::All);
    if matches!(mode, Mode::Files) {
        infer.resources()?;
    }
    for def in 0..infer.defs.len() {
        if infer.needs_caller(def) {
            infer.check(def)?;
        }
    }
    for def in 0..infer.defs.len() {
        if infer.lacks_signature(def) || all && !infer.seen[def] {
            infer.read(def, 1);
        }
    }
    infer.derivations()?;
    for (file, owner, clause) in std::mem::take(&mut infer.expectations) {
        infer.expectation(file, owner, clause)?;
    }
    infer.finish_all();
    if let Some(error) = infer.conflict {
        return Err(error);
    }
    Ok(infer.export(all))
}

/// Whether a record has another type than the declared one that the code generator took
/// from the names of its fields.
pub(super) fn differs<'a>(files: &'a [File<'a>], guesses: &[(usize, u32)]) -> bool {
    let mut infer = Infer::new(files);
    let of = |infer: &Infer<'_>, def: usize, &(base, at): &(usize, u32)| {
        let (index, i) = infer.indexed(def);
        let def = index.functions()[i];
        let span = index.tokens[def.start()].start..index.tokens[def.end() - 1].end;
        index.base == base && span.contains(&at)
    };
    for def in 0..infer.defs.len() {
        if !infer.seen[def] && guesses.iter().any(|g| of(&infer, def, g)) {
            infer.read(def, 1);
        }
    }
    infer.finish_all();
    guesses.iter().any(|guess| {
        let mut all = infer.defs.iter().enumerate();
        let def = all.find(|d| of(&infer, d.0, guess)).map(|d| d.1);
        let record = def.and_then(|d| Some((d.file, d.empties.iter().find(|e| e.0 == guess.1)?.1)));
        record.is_some_and(|(file, t)| infer.differs(file, t))
    })
}

/// The names for constraints, such as `Readable(a) = where a.read : Nat -> a`.
fn bounds<'a>(file: &File<'a>) -> FxHashMap<&'a str, ast::ConstraintAliasDecl> {
    let all = file.outline.items.iter().filter_map(|item| match *item {
        Item::Constraints(c) => Some((c.name.text(file.index.source), c)),
        _ => None,
    });
    all.collect()
}

fn has_hole(tree: &Tree, id: ast::TypeId) -> bool {
    use ast::Type;
    let any = |ids: ast::Run<ast::TypeId>| tree[ids].iter().any(|&id| has_hole(tree, id));
    match tree[id] {
        Type::Hole { .. } => true,
        Type::Named { arguments, .. } => any(arguments),
        Type::Function {
            parameters, result, ..
        } => any(parameters) || has_hole(tree, result),
        Type::Tuple { members, .. } => any(members),
        Type::Record { fields, .. } => tree[fields].iter().any(|f| has_hole(tree, f.ty)),
        Type::Variants { constructors, .. } => tree[constructors].iter().any(|c| any(c.fields)),
    }
}

fn known_parameters(tree: &Tree, sig: SignatureDecl) -> bool {
    !tree[sig.ty.parameters].iter().any(|&id| has_hole(tree, id))
}

impl<'a> Infer<'a> {
    fn new(files: &'a [File<'a>]) -> Self {
        let first = &files[0];
        let mut infer = Self {
            terms: Terms::new(),
            files: Vec::new(),
            types: Vec::new(),
            library_types: FxHashMap::default(),
            library: FxHashMap::default(),
            aliases: FxHashMap::default(),
            defs: Vec::new(),
            order: Vec::new(),
            expectations: Vec::new(),
            expected: Vec::new(),
            seen: Vec::new(),
            used: FxHashSet::default(),
            bindings: FxHashMap::default(),
            waiting: Vec::new(),
            lowest: u32::MAX,
            nested: 0,
            rigid: 0,
            origins: Vec::new(),
            origin: u32::MAX,
            body: Body::new(None, 0, first.index.source, &first.outline.tree),
            conflict: None,
        };
        for file in files {
            infer.scope(file);
        }
        infer.seen = vec![false; infer.defs.len()];
        infer
    }

    /// The index of a definition's file, and what that has for it.
    fn indexed(&self, def: usize) -> (&'a Index<'a>, usize) {
        let Def { file, at, .. } = self.defs[def];
        let file = self.files[file].file;
        (file.index, file.order[at])
    }

    fn needs_caller(&self, def: usize) -> bool {
        let (index, at) = self.indexed(def);
        index.functions()[at].needs_inference()
    }

    fn lacks_signature(&self, def: usize) -> bool {
        let (index, at) = self.indexed(def);
        let hole = self.defs[def].signature.is_some() && !self.defs[def].whole;
        !self.seen[def] && (hole || index.lacks(&index.functions()[at]))
    }

    /// The unread definitions that can decide the types of those in a part of `order`.
    fn callers(&self, of: std::ops::Range<usize>) -> Vec<usize> {
        let of = self.order[of].iter().copied();
        let of: FxHashSet<_> = of.filter(|&def| self.undecided(def)).collect();
        if of.is_empty() {
            return vec![];
        }
        // An operator or a bound can use a method without its name.
        let any = of.iter().any(|&def| self.defs[def].owner.is_some());
        let names = self.files.iter().map(|file| {
            let names = file.names.iter();
            let used = names.filter(|n| matches!(n.1, Known::Def(def) if of.contains(def)));
            used.map(|n| *n.0).collect::<FxHashSet<_>>()
        });
        let names: Vec<_> = names.collect();
        let uses = |&def: &usize| {
            let Def { file, at, .. } = self.defs[def];
            let (names, file) = (&names[file], &self.files[file]);
            let name = |t: &Token| names.contains(t.text(file.source));
            !self.seen[def] && (any || !names.is_empty() && file.file.tokens(at).iter().any(name))
        };
        (0..self.defs.len()).filter(uses).collect()
    }

    /// Whether the callers of a definition can decide a part of its type.
    fn undecided(&self, def: usize) -> bool {
        let Def {
            scheme, unsettled, ..
        } = &self.defs[def];
        let mut found = !unsettled.is_empty();
        self.terms.variables(scheme.ty, &mut |_, _, _| found = true);
        found && self.whole_signature(def).is_none()
    }

    /// Add what a file declares and imports. The files that it imports come first.
    fn scope(&mut self, file: &'a File<'a>) {
        let id = self.files.len();
        let (source, tree) = (file.index.source, &file.outline.tree);
        self.files.push(Scoped::new(file));
        self.import(id, file);
        let mut declared = Vec::new();
        for item in &file.outline.items {
            let (name, ty) = match *item {
                Item::Data(data) => {
                    let name = data.name.text(source);
                    let ty = self.declare(name, Some(id));
                    declared.push((ty, data));
                    (name, Named::Type(ty))
                }
                Item::Alias(alias) => (alias.name.text(source), Named::Alias(id, alias)),
                _ => continue,
            };
            self.files[id].types.insert(name, ty);
        }
        for (ty, data) in declared {
            self.define(ty, tree, source, data);
            for c in &self.types[wide(ty)].constructors {
                self.files[id].constructor(c.0, (ty, c.0));
            }
            self.define_all(id, Some(ty), tree[data.methods].iter().copied());
        }
        let items = file.outline.items.iter().filter_map(|item| match *item {
            Item::Signature(s) => Some(MethodItem::Signature(s)),
            Item::Clause(c) => Some(MethodItem::Clause(c)),
            Item::Expect(c) => Some(MethodItem::Expect(c)),
            _ => None,
        });
        self.define_all(id, None, items);
        self.name_sets(id);
    }

    fn import(&mut self, id: usize, file: &File<'a>) {
        let source = file.index.source;
        for &(from, item) in &file.imports {
            let [name, local] = [item.exported, item.local].map(|n| n.text(source));
            let theirs = &self.files[from];
            let ty = theirs.types.get(name).copied();
            let def = theirs.names.get(name).copied();
            let maker = theirs
                .constructors
                .get(name)
                .copied()
                .flatten()
                .map(|m| (local, m));
            let mut makers: Vec<_> = maker.into_iter().collect();
            if item.constructors
                && let Some(Named::Type(ty)) = ty
            {
                let all = self.declared(ty).constructors.iter();
                makers.extend(all.map(|c| (c.0, (ty, c.0))));
            }
            let ours = &mut self.files[id];
            ours.types.extend(ty.map(|t| (local, t)));
            ours.names.extend(def.map(|d| (local, d)));
            for (name, maker) in makers {
                ours.constructor(name, maker);
            }
        }
        self.import_library(id, file);
    }

    fn import_library(&mut self, id: usize, file: &File<'a>) {
        let source = file.index.source;
        for &(module, item) in &file.library {
            let [name, local] = [item.exported, item.local].map(|n| n.text(source));
            if !name.starts_with(char::is_uppercase) {
                let known = Known::Library(module, name);
                self.files[id].names.insert(local, known);
                continue;
            }
            let ty = self.library_type(name);
            let owner = ty.or_else(|| self.maker(module, name));
            let Some(owner) = owner else { continue };
            let ours = &mut self.files[id];
            ours.types.extend(ty.map(|t| (local, Named::Type(t))));
            let all = self.declared(owner).constructors.iter();
            let all = all.filter(|c| c.0 == name || item.constructors);
            let all: Vec<_> = all.map(|c| (c.0, (owner, c.0))).collect();
            for (name, maker) in all {
                self.files[id].constructor(name, maker);
            }
        }
    }

    /// The library type that a constructor such as `Once` belongs to.
    fn maker(&mut self, module: &str, name: &str) -> Option<u32> {
        let types = standard::DECLARATIONS.iter().filter(|d| d.0 == module);
        types.into_iter().find_map(|d| {
            let id = self.library_type(d.1)?;
            let mut all = self.declared(id).constructors.iter();
            all.any(|c| c.0 == name).then_some(id)
        })
    }

    fn define_all(
        &mut self,
        file: usize,
        owner: Option<u32>,
        items: impl Iterator<Item = MethodItem>,
    ) {
        let mut signed = None;
        for item in items {
            if let MethodItem::Signature(s) = item {
                if let Some(ty) = owner {
                    self.types[wide(ty)].signatures.push(s);
                }
                signed = Some(s);
            }
            if let MethodItem::Expect(c) = item {
                self.expectations.push((file, owner, c));
            }
            let MethodItem::Clause(clause) = item else {
                continue;
            };
            self.define_clause(file, owner, signed.take(), clause);
        }
    }

    fn define_clause(
        &mut self,
        file: usize,
        owner: Option<u32>,
        signed: Option<SignatureDecl>,
        clause: ast::Clause,
    ) {
        let (source, from) = (self.files[file].source, self.files[file].file);
        let start = |i: usize| from.index.tokens[from.index.functions()[i].start()].start;
        let place = |&i: &usize| start(i) < clause.span.start;
        let name = clause.name.text(source);
        let signature = signed.filter(|s| s.name.text(source) == name);
        let def = self.defs.len();
        self.defs.push(Def {
            file,
            at: from.order.partition_point(place),
            name,
            owner,
            signature,
            whole: signature.is_some_and(|s| {
                let tree = self.files[file].tree;
                known_parameters(tree, s) && !has_hole(tree, s.ty.result)
            }),
            value: clause.patterns.is_empty(),
            state: State::New,
            scheme: Scheme {
                ty: Terms::CLOSED,
                constraints: [].into(),
            },
            unsettled: Vec::new(),
            group: def,
            failed: false,
            literals: Vec::new(),
            empties: Vec::new(),
            error: None,
            uses: None,
        });
        match owner {
            Some(ty) => _ = self.types[wide(ty)].methods.insert(name, def),
            None => _ = self.files[file].names.insert(name, Known::Def(def)),
        }
    }

    /// Note the names of sets such as `Problem = [Late(Nat), Early]` and of records.
    fn name_sets(&mut self, file: usize) {
        let mut sets = Vec::new();
        for (&name, &ty) in &self.files[file].types {
            if let Named::Alias(from, alias) = ty
                && alias.params.is_empty()
                && let ast::Type::Variants { .. } | ast::Type::Record { .. } =
                    self.files[from].tree[alias.ty]
            {
                sets.push((name, from, alias));
            }
        }
        sets.sort_unstable_by_key(|s| s.0);
        for (name, from, alias) in sets {
            let mut scope = self.scope_of(from, GENERIC);
            if let Some(t) = self.written(&mut scope, alias.ty) {
                let record = matches!(self.terms.get(t), Term::Record(..));
                let of = &mut self.files[file];
                let named = if record {
                    &mut of.records
                } else {
                    &mut of.sets
                };
                named.push((name, t));
            }
        }
    }

    /// The signature of a definition, unless it leaves a part out.
    fn whole_signature(&self, def: usize) -> Option<SignatureDecl> {
        let def = &self.defs[def];
        def.signature.filter(|_| def.whole)
    }

    fn scope_of(&self, file: usize, level: u32) -> Scope<'a, 'a> {
        let of = &self.files[file];
        Scope {
            tree: of.tree,
            source: of.source,
            file: Some(file),
            names: Vec::new(),
            level,
            rigid: false,
            added: &[],
            taken: None,
            open: false,
        }
    }

    fn library_scheme(&mut self, owner: &'a str, name: &'a str) -> Option<Scheme<'a>> {
        let source = standard::signature(owner, name)?;
        let module = faun_syntax::parse(source).ok()?;
        let Some(Item::Signature(sig)) = module.items.first() else {
            return None;
        };
        let mut scope = Scope {
            tree: &module.tree,
            source,
            file: None,
            names: Vec::new(),
            level: GENERIC,
            rigid: false,
            added: standard::added_errors(name),
            taken: None,
            open: true,
        };
        self.signature(&mut scope, sig)
    }

    /// The type of one use of a definition. This reads its body if it has to.
    fn definition(&mut self, def: usize) -> T {
        if self.defs[def].state == State::New {
            if let Some(sig) = self.whole_signature(def) {
                let mut scope = self.scope_of(self.defs[def].file, GENERIC);
                scope.open = true;
                let Some(scheme) = self.signature(&mut scope, &sig) else {
                    return self.argument();
                };
                self.defs[def].scheme = scheme;
                self.defs[def].state = State::Done;
            } else {
                self.read(def, self.body.level + 1);
            }
        }
        match self.defs[def].state {
            State::Active(level) | State::Waiting(level) => {
                self.lowest = self.lowest.min(level);
                self.defs[def].scheme.ty
            }
            _ => {
                let scheme = self.defs[def].scheme.clone();
                let inferred = self.whole_signature(def).is_none();
                self.instantiate(&scheme, inferred.then_some(def))
            }
        }
    }

    fn check(&mut self, def: usize) -> Result<(), Error> {
        if !self.seen[def] {
            self.read(def, 1);
        }
        let def = &mut self.defs[def];
        let error = def.error.take();
        error.map_or(Ok(()), |(at, message)| Err((def.file, at, message)))
    }

    /// Expectations call the same definitions as other bodies, but have no callers.
    fn expectation(
        &mut self,
        file: usize,
        owner: Option<u32>,
        c: ast::Clause,
    ) -> Result<(), Error> {
        let Scoped { source, tree, .. } = self.files[file];
        self.body = Body::new(owner, file, source, tree);
        self.body.result = self.library(standard::ty::BOOL, &[]);
        self.clauses(&[c], &[]);
        self.solve_rest();
        self.check_numbers();
        self.settle_defaults();
        self.check_receivers(Terms::CLOSED);
        let literals = std::mem::take(&mut self.body.literals);
        let empties = std::mem::take(&mut self.body.empties);
        self.expected.push((file, literals, empties));
        self.body
            .error
            .take()
            .map_or(Ok(()), |(at, message)| Err((file, at, message)))
    }

    /// Infer the types in a body.
    fn read(&mut self, def: usize, level: u32) {
        self.seen[def] = true;
        let Def { file, at, .. } = self.defs[def];
        let module = self.files[file].file.body(at);
        let mut body = Body::new(
            self.defs[def].owner,
            file,
            self.files[file].source,
            &module.tree,
        );
        body.level = level;
        let outer = std::mem::replace(&mut self.body, body);
        let lowest = std::mem::replace(&mut self.lowest, u32::MAX);
        let clauses = module.items.iter().filter_map(|item| match *item {
            Item::Clause(c) => Some(c),
            _ => None,
        });
        let clauses: Vec<_> = clauses.collect();
        let count = clauses.first().map_or(0, |c| c.patterns.len());
        if let Some(ty) = self.head(def, count) {
            let parts = self.terms.args(ty).to_vec();
            let split = count > 0 && parts.len() == count + 1;
            self.body.result = if split { parts[count] } else { ty };
            self.clauses(&clauses, if split { &parts[..count] } else { &[] });
            self.solve_rest();
            self.check_numbers();
        }
        self.defs[def].literals = std::mem::take(&mut self.body.literals);
        self.defs[def].empties = std::mem::take(&mut self.body.empties);
        self.defs[def].failed = self.body.error.is_some();
        self.defs[def].error = self.body.error.take();
        self.defs[def].unsettled = std::mem::take(&mut self.body.constraints);
        self.order.push(def);
        if self.whole_signature(def).is_none() {
            self.close_group(def, level);
        }
        self.body = outer;
        self.lowest = lowest.min(self.lowest);
    }

    /// The type of the definition that a body can use, and that its clauses have.
    fn head(&mut self, def: usize, count: usize) -> Option<T> {
        let whole = self.whole_signature(def).is_some();
        let ty = if let Some(sig) = self.defs[def].signature {
            let mut scope = self.scope_of(self.defs[def].file, self.body.level);
            scope.rigid = whole;
            let scheme = self.signature(&mut scope, &sig)?;
            self.body.names = scope.names;
            self.body.bounds = scheme.constraints;
            self.body.signed = whole;
            if whole {
                return Some(scheme.ty);
            }
            scheme.ty
        } else if self.defs[def].name == "main!" && count == 1 {
            let host = self.library(standard::ty::HOST, &[]);
            let result = self.fresh();
            self.terms.apply(Head::Function, &[host, result])
        } else if count == 0 {
            self.fresh()
        } else {
            let mut all: Vec<_> = (0..count).map(|_| self.argument()).collect();
            all.push(self.fresh());
            self.terms.apply(Head::Function, &all)
        };
        self.defs[def].scheme.ty = ty;
        self.defs[def].state = State::Active(self.body.level);
        Some(ty)
    }

    /// Once every definition of a recursion is read, let each use have its own types.
    fn close_group(&mut self, def: usize, level: u32) {
        self.waiting.push(def);
        if self.lowest < level {
            self.defs[def].state = State::Waiting(self.lowest);
            return;
        }
        let recursive = self.lowest == level;
        self.lowest = u32::MAX;
        let first = self.waiting.iter().position(|&d| match self.defs[d].state {
            State::Active(at) | State::Waiting(at) => at >= level,
            _ => false,
        });
        let group = self.waiting.split_off(first.unwrap_or(0));
        let all = group.iter().flat_map(|&d| self.defs[d].unsettled.iter());
        let mut all: Vec<_> = all.map(|c| c.0).collect();
        self.merge_methods(&mut all, level, def);
        let all: Rc<[_]> = all.into();
        let failed = group.iter().any(|&d| self.defs[d].failed);
        for &d in &group {
            self.defs[d].group = group[0];
            let ty = self.defs[d].scheme.ty;
            let value = self.defs[d].value;
            let constraints = all.iter().flat_map(|c| c.types());
            if value {
                for t in constraints.chain([ty]) {
                    self.terms.share(t);
                }
            } else {
                for t in constraints {
                    self.terms.generalize(t, level, false);
                }
                let alone = recursive && group.len() == 1;
                self.generalize(d, level, alone);
            }
            let def = &mut self.defs[d];
            def.state = State::Done;
            def.failed = failed;
            if !value {
                def.scheme.constraints = Rc::clone(&all);
            }
        }
    }

    /// Generalize the arguments before the result. If no argument or requirement
    /// supplies a value of a recursive effect's result type, it can only loop or exit.
    fn generalize(&mut self, d: usize, level: u32, recursive: bool) {
        let ty = self.defs[d].scheme.ty;
        let mut parts = self.terms.args(ty).to_vec();
        let result = parts.pop().unwrap_or(ty);
        for t in parts {
            self.terms.generalize(t, level, false);
        }
        if recursive
            && self.defs[d].name.ends_with('!')
            && let Some((at, terms::Kind::Value)) = self.terms.variable(result)
            && (level..GENERIC).contains(&at)
        {
            let bottom = self.terms.nothing();
            self.terms.set(self.terms.find(result), Term::Link(bottom));
        }
        self.terms.generalize(result, level, true);
    }

    /// A known receiver supplies a fresh instance of its method at each call.
    /// For a receiver we generalize, the signature has one bound per method.
    /// Merging its arguments or results can identify more receivers.
    fn merge_methods(&mut self, all: &mut Vec<Constraint<'a>>, level: u32, def: usize) {
        loop {
            let mut kept = 0;
            for i in 0..all.len() {
                let c = all[i];
                if let Constraint::Member { owner, name, ty } = c
                    && let Some((at, kind)) = self.terms.variable(owner)
                    && at >= level
                    && !kind.numeric()
                    && let Some(other) = self.bound(&all[..kept], owner, name)
                {
                    if self.terms.unify(ty, other).is_none() {
                        let at = self.definition_span(def);
                        self.conflict.get_or_insert_with(|| {
                            (
                                self.body.file,
                                at,
                                format!("the calls to `{name}` need different types"),
                            )
                        });
                        return;
                    }
                    continue;
                }
                all[kept] = c;
                kept += 1;
            }
            if kept == all.len() {
                break;
            }
            all.truncate(kept);
        }
    }

    /// Read the callers that decide the types of what is read, and finish them all.
    fn finish_all(&mut self) {
        let mut first = 0;
        while first < self.order.len() {
            let new = first..self.order.len();
            first = new.end;
            for def in self.callers(new) {
                self.read(def, 1);
            }
        }
        let used = self.defs.iter().filter(|d| d.uses.is_some());
        self.used = used.map(|d| d.group).collect();
        for i in (0..self.order.len()).rev() {
            self.finish(self.order[i]);
        }
    }

    /// Whether a record isn't one that its file declares with the same names.
    fn differs(&self, file: usize, record: T) -> bool {
        let declared = self.files[file].records.iter().map(|r| r.1);
        let mut named = declared.filter(|&t| self.terms.has_row(t, record, |_, _, _| true));
        // Nothing needs a declared record here, so an open number would be a `Nat`.
        let mut open = false;
        self.terms
            .variables(record, &mut |_, _, kind| open |= kind.numeric());
        let fits = |t| !open && self.terms.has_row(t, record, Terms::fits);
        !named.next().is_some_and(fits) || !named.all(fits)
    }

    /// Give ambiguous methods their receiver type before defaulting arguments.
    /// In `(-2).min(1)`, it is the receiver that decides both numbers are signed.
    fn settle_defaults(&mut self) {
        for (c, _) in self.body.constraints.clone() {
            if let Constraint::Member { owner, .. } = c {
                self.default(owner);
            }
        }
        self.solve();
    }

    /// A pending method needs a receiver that a caller can choose, directly
    /// or through another requirement. In `[].sort().size()` nothing can
    /// supply the element type that `compare` needs.
    fn check_receivers(&mut self, ty: T) {
        if self.body.constraints.is_empty() || self.body.error.is_some() {
            return;
        }
        let mut visible = FxHashSet::default();
        self.terms.variables(ty, &mut |v, _, _| {
            visible.insert(v);
        });
        loop {
            let n = visible.len();
            let mut missing = None;
            for &(c, _) in &self.body.constraints {
                let [owner, t] = c.types();
                if let Constraint::Member { name, .. } = c
                    && self
                        .terms
                        .variable(owner)
                        .is_some_and(|(_, k)| !k.numeric())
                    && !visible.contains(&self.terms.find(owner))
                {
                    // Values that are only compared for equality or printed
                    // can belong to the empty set, as in `[] == []`.
                    if !matches!(name, "equals" | "inspect") {
                        missing = Some(name);
                    }
                    continue;
                }
                self.terms.variables(t, &mut |v, _, _| {
                    visible.insert(v);
                });
            }
            if visible.len() == n {
                if let Some(name) = missing {
                    let message = format!("the type that supplies `{name}` is unknown");
                    self.fail(message);
                }
                return;
            }
        }
    }

    fn definition_span(&self, def: usize) -> ast::Span {
        let (index, i) = self.indexed(def);
        let token = index.tokens[index.functions()[i].start()];
        ast::Span {
            start: token.start,
            end: token.end,
        }
    }

    /// Give a definition the types that all its callers agree on. They are finished.
    fn finish(&mut self, def: usize) {
        let file = self.defs[def].file;
        let Scoped { source, tree, .. } = self.files[file];
        self.body = Body::new(self.defs[def].owner, file, source, tree);
        self.body.at = self.definition_span(def);
        self.agree(def);
        self.body.constraints = std::mem::take(&mut self.defs[def].unsettled);
        self.solve();
        self.settle_defaults();
        let ty = self.defs[def].scheme.ty;
        self.default(ty);
        if !self.defs[def].failed {
            self.check_receivers(ty);
        }
        self.finish_errors(ty);
        let Def {
            literals, empties, ..
        } = &self.defs[def];
        for (_, t) in [&literals[..], empties].concat() {
            self.default(t);
        }
        if let Some(error) = self.body.error.take() {
            self.defs[def].error.get_or_insert(error);
            self.defs[def].failed = true;
        }
        self.defs[def].unsettled = std::mem::take(&mut self.body.constraints);
    }

    /// Solving a method can leave a fresh tail on the errors of the result.
    /// It can vary by call only if an argument or a requirement supplies it.
    fn finish_errors(&mut self, ty: T) {
        if !self.body.constraints.is_empty() {
            return;
        }
        let Term::Apply(Head::Function, parts) = self.terms.get(ty) else {
            return;
        };
        let Some((&result, parameters)) = self.terms[parts].split_last() else {
            return;
        };
        let Term::Apply(Head::Named(id), parts) = self.terms.get(result) else {
            return;
        };
        if self.is_result(id)
            && let &[_, error] = &self.terms[parts]
            && let Term::Tags(_, mut rest, _) = self.terms.get(error)
        {
            while let Term::Tags(_, more, _) = self.terms.get(rest) {
                rest = more;
            }
            let rest = self.terms.find(rest);
            if let Some((GENERIC, kind)) = self.terms.variable(rest) {
                let mut shared = false;
                for &t in parameters {
                    self.terms.variables(t, &mut |v, _, _| shared |= v == rest);
                }
                if !shared {
                    self.terms.set(rest, Term::Variable(0, kind));
                }
            }
        }
    }

    fn choices(&mut self, uses: Vec<(T, T)>) -> FxHashMap<T, Choice> {
        let mut found = FxHashMap::default();
        for (variable, t) in uses {
            // A caller's type parameter belongs to its own signature. Its
            // bounds cannot be looked up in the function being called.
            if matches!(self.terms.get(t), Term::Apply(Head::Rigid(_), _)) {
                found.insert(variable, Choice::Several);
                continue;
            }
            self.default(t);
            let choice = found.entry(variable).or_insert(Choice::Unknown);
            if self.terms.variable(t).is_none_or(|v| v.0 == GENERIC) {
                match *choice {
                    Choice::Unknown => *choice = Choice::One(t),
                    Choice::One(other) if !self.terms.same(other, t) => *choice = Choice::Several,
                    _ => {}
                }
            }
        }
        found
    }

    fn agree(&mut self, def: usize) {
        let uses = self.defs[def].uses.take();
        let main = self.defs[def].name == "main!";
        let unused = !main && !self.used.contains(&self.defs[def].group);
        // The uses of the others in a recursion decide.
        if uses.is_none() && !unused && !main {
            return;
        }
        let mut found = self.choices(uses.unwrap_or_default());
        let scheme = &self.defs[def].scheme;
        let constraints = scheme.constraints.iter().flat_map(|c| c.types());
        for t in constraints.chain([scheme.ty]) {
            self.terms.variables(t, &mut |v, level, kind| {
                if level == GENERIC && (!unused || kind.numeric()) {
                    found.entry(v).or_insert(Choice::Unknown);
                }
            });
        }
        for (variable, types) in found {
            // A variable of a recursion can stand for another one by now.
            let Some((GENERIC, kind)) = self.terms.variable(variable) else {
                continue;
            };
            match types {
                Choice::Unknown => self.terms.set(variable, Term::Variable(0, kind)),
                Choice::One(t) if self.terms.find(t) != self.terms.find(variable) => {
                    self.terms.set(variable, Term::Link(t));
                }
                _ => {}
            }
        }
    }

    /// The name of an integer type.
    fn integer(&self, t: T) -> Option<crate::check::Ty> {
        let Term::Apply(Head::Named(id), _) = self.terms.get(t) else {
            return None;
        };
        let name = self.types[wide(id)].name;
        match name {
            standard::ty::NAT => Some(crate::check::NAT),
            standard::ty::INT => Some(crate::check::INT),
            _ => members::word(name),
        }
    }

    /// Whether a function returns a number whose type its arguments don't decide, by
    /// itself or in a record or a list.
    fn varied(&self, t: T) -> bool {
        let Term::Apply(Head::Function, types) = self.terms.get(t) else {
            return false;
        };
        let Some((&result, args)) = self.terms[types].split_last() else {
            return false;
        };
        let mut numbers = Vec::new();
        self.terms.variables(result, &mut |v, level, kind| {
            if level == GENERIC && kind.numeric() {
                numbers.push(v);
            }
        });
        for &t in args {
            self.terms
                .variables(t, &mut |v, _, _| numbers.retain(|&n| n != v));
        }
        !numbers.is_empty()
    }

    /// The literals in a definition, each with an integer type or one of the variables
    /// in its signature.
    fn numbers(
        &self,
        file: usize,
        literals: &[(u32, T)],
        variables: &[T],
    ) -> Vec<(usize, u32, Number)> {
        let binding = |t| {
            if let Some(ty) = self.integer(t) {
                return Some(Number::Integer(ty));
            }
            variables
                .iter()
                .position(|&v| self.terms.find(t) == v)
                .map(Number::Parameter)
        };
        literals
            .iter()
            .filter_map(|&(at, t)| Some((file, at, binding(t)?)))
            .collect()
    }

    const fn projection(&self, file: usize, decided: bool) -> Projection<'_, 'a> {
        Projection {
            infer: self,
            file,
            variables: Vec::new(),
            decided,
            types: Vec::new(),
            holes: false,
            members: vec![],
            message: false,
        }
    }

    /// Export the types of the literals in a file and those of empty values such as `[]`.
    fn export_values(
        &self,
        file: usize,
        [literals, empties]: [&[(u32, T)]; 2],
        variables: &[T],
        all: &mut Signatures,
    ) {
        all.numbers.extend(self.numbers(file, literals, variables));
        for &(at, t) in empties {
            let mut projection = self.projection(file, true);
            let function = matches!(self.terms.get(t), Term::Apply(Head::Function, _));
            if !function
                && let Some(shape) = projection.project(t)
                && !projection.holes
            {
                all.empties.push((file, at, shape));
                all.types.extend(projection.types);
            }
        }
    }

    /// A written parameter can constrain part of a value even when another
    /// part is a hole. Keep those requirements when supplying the result.
    fn project(def: &Def<'a>, projection: &mut Projection<'_, 'a>) -> Option<Vec<Shape>> {
        let ty = def.scheme.ty;
        if def.signature.is_some() && !def.value {
            return projection.result(ty);
        }
        projection.whole(ty, def.name.ends_with('!'), &def.scheme.constraints)
    }

    /// The types of the literals and the empty values in expectations, when requested.
    fn export_expected(&self, numbers: bool) -> Signatures {
        let mut all = Signatures::default();
        for (file, literals, empties) in self.expected.iter().filter(|_| numbers) {
            self.export_values(*file, [literals, empties], &[], &mut all);
        }
        all
    }

    /// Export each scheme and, when requested, the types of its literals.
    fn export(&self, numbers: bool) -> Signatures {
        let mut all = self.export_expected(numbers);
        for &id in &self.order {
            let (def, (index, at)) = (&self.defs[id], self.indexed(id));
            let key = index.base + at;
            if def.failed {
                if let Some((span, reason)) = &def.error {
                    all.checked
                        .insert(key, Some((def.file, *span, reason.clone())));
                }
                continue;
            }
            // The code generator gives a number a type for each use.
            let number = def.value && self.integer(def.scheme.ty).is_some();
            let skip = def.name == "main!" || number || def.whole;
            let mut projection = self.projection(def.file, false);
            if !skip && let Some(parts) = Self::project(def, &mut projection) {
                let open = projection.holes || !def.unsettled.is_empty();
                let scheme = Projected {
                    parts,
                    open,
                    members: projection.members,
                };
                all.all.push((def.file, at, scheme));
                all.types.extend(projection.types);
            } else {
                projection.variables.clear();
                if def.signature.is_none() {
                    all.checked.insert(key, None);
                }
            }
            if self.varied(def.scheme.ty) {
                all.varied.push((def.file, at));
            }
            if numbers {
                let found = [&def.literals[..], &def.empties];
                self.export_values(def.file, found, &projection.variables, &mut all);
            }
        }
        all.types.sort_unstable();
        all.types.dedup();
        all
    }
}
