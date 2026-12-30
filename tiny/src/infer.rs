//! Infer a signature for each function that has none.
//!
//! The front end reads a function once for each set of argument types, and needs
//! to know early what a call returns. A signature says so. This pass writes the
//! missing ones, and the index reads them as if they were in the file. It runs
//! only if a file has such a function.
//!
//! The code generator also can't check a function before it has a caller, if its
//! signature has type variables or callbacks. [`check`] infers the types in those.
//!
//! A function's type can depend on its caller, as in `f(x) -> x + 1`. Where every
//! caller agrees, the signature has the caller's types. A function whose type has
//! no way to be written gets no signature.
mod body;
mod members;
mod terms;
mod written;

use crate::{standard, wide};
use body::Body;
use faun_syntax::ast::{self, Clause, Exposure, Item, MethodItem, Module, SignatureDecl, Tree};
use members::Constraint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;
use terms::{GENERIC, Head, T, Term, Terms};
use written::{Declared, Scope, Writer};

/// A file and what it imports.
pub(super) struct File<'a> {
    pub(super) source: &'a str,
    pub(super) module: &'a Module,
    /// The start of each function that can't be checked without a caller, because its
    /// signature has type variables or callbacks.
    pub(super) open: &'a FxHashSet<u32>,
    /// The names from other files, by their place in the list of files.
    pub(super) imports: Vec<(usize, Exposure)>,
    /// The names from the library, and the module of each.
    pub(super) library: Vec<(&'a str, Exposure)>,
}

/// The signatures that inference found.
#[derive(Default)]
pub(super) struct Signatures<'a> {
    /// The text of each one, by the file and the start of its first clause.
    pub(super) all: FxHashMap<(usize, u32), String>,
    /// The types that a file has no name for: the file, the file that declares the
    /// type, its name there and the name in the signatures.
    pub(super) types: Vec<(usize, usize, &'a str, String)>,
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
    source: &'a str,
    tree: &'a Tree,
    open: &'a FxHashSet<u32>,
    types: FxHashMap<&'a str, Named>,
    /// The type that each constructor makes, and its name there.
    constructors: FxHashMap<&'a str, (u32, &'a str)>,
    bounds: FxHashMap<&'a str, ast::ConstraintAliasDecl>,
    names: FxHashMap<&'a str, Known<'a>>,
    /// The aliases for sets of tags.
    sets: Vec<(&'a str, T)>,
}

impl<'a> Scoped<'a> {
    fn new(file: &File<'a>) -> Self {
        Self {
            source: file.source,
            tree: &file.module.tree,
            open: file.open,
            types: FxHashMap::default(),
            constructors: FxHashMap::default(),
            bounds: bounds(file),
            names: FxHashMap::default(),
            sets: Vec::new(),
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

struct Def<'a> {
    file: usize,
    name: &'a str,
    /// The type whose block it is in.
    owner: Option<u32>,
    signature: Option<SignatureDecl>,
    /// Whether its signature has no hole. `parse : Str -> _` has one.
    whole: bool,
    clauses: Vec<Clause>,
    state: State,
    scheme: Scheme<'a>,
    /// What its types didn't settle by the end of the body.
    unsettled: Vec<(Constraint<'a>, u32)>,
    failed: bool,
    error: Option<(ast::Span, String)>,
    /// The caller of each use, and the types in place of this one's variables.
    uses: Vec<(usize, FxHashMap<T, T>)>,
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
    /// The definitions in the order in which their bodies ended.
    order: Vec<usize>,
    waiting: Vec<usize>,
    /// The lowest level of an unfinished definition that the last body used.
    lowest: u32,
    nested: u32,
    rigid: u32,
    /// The uses of definitions, and the one whose constraints are being settled.
    origins: Vec<Origin>,
    origin: u32,
    body: Body<'a>,
}

/// A file, a place in it and what is wrong there.
pub(super) type Error = (usize, ast::Span, String);

/// Check each function that the code generator can't check without a caller.
pub(super) fn check(files: &[File<'_>]) -> Result<(), Error> {
    let mut infer = Infer::new(files);
    (0..infer.defs.len()).try_for_each(|def| {
        if infer.needs_caller(def) {
            infer.read(def, 1);
        }
        infer.error(def)
    })
}

/// Infer the missing signatures, and check the functions that have one.
pub(super) fn signatures<'a>(files: &[File<'a>]) -> Result<Signatures<'a>, Error> {
    let mut infer = Infer::new(files);
    for def in 0..infer.defs.len() {
        if infer.whole_signature(def).is_some() {
            infer.read(def, 1);
            if infer.needs_caller(def) {
                infer.error(def)?;
            }
        } else if infer.defs[def].name == "main!" {
            infer.definition(def);
        }
    }
    // A bound such as `a.read` can also reach the others.
    for def in 0..infer.defs.len() {
        if infer.defs[def].state == State::New && infer.whole_signature(def).is_none() {
            infer.read(def, 1);
        }
    }
    for i in (0..infer.order.len()).rev() {
        infer.finish(infer.order[i]);
    }
    Ok(infer.write())
}

/// The names for constraints, such as `Readable(a) = where a.read : Nat -> a`.
fn bounds<'a>(file: &File<'a>) -> FxHashMap<&'a str, ast::ConstraintAliasDecl> {
    let all = file.module.items.iter().filter_map(|item| match *item {
        Item::Constraints(c) => Some((c.name.text(file.source), c)),
        _ => None,
    });
    all.collect()
}

fn has_hole(signature: &str) -> bool {
    let mut words = signature.split(|c: char| c != '_' && !c.is_alphanumeric());
    words.any(|w| w == "_")
}

impl<'a> Infer<'a> {
    fn new(files: &[File<'a>]) -> Self {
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
            waiting: Vec::new(),
            lowest: u32::MAX,
            nested: 0,
            rigid: 0,
            origins: Vec::new(),
            origin: u32::MAX,
            body: Body::new(0, 0, first.source, &first.module.tree),
        };
        for file in files {
            infer.scope(file);
        }
        infer
    }

    fn needs_caller(&self, def: usize) -> bool {
        let def = &self.defs[def];
        let first = def.clauses.first();
        first.is_some_and(|c| self.files[def.file].open.contains(&c.span.start))
    }

    fn error(&self, def: usize) -> Result<(), Error> {
        let def = &self.defs[def];
        let error = def.error.clone();
        error.map_or(Ok(()), |(at, message)| Err((def.file, at, message)))
    }

    /// Add what a file declares and imports. The files that it imports come first.
    fn scope(&mut self, file: &File<'a>) {
        let id = self.files.len();
        let (source, tree) = (file.source, &file.module.tree);
        self.files.push(Scoped::new(file));
        self.import(id, file);
        let mut declared = Vec::new();
        for item in &file.module.items {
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
                self.files[id].constructors.insert(c.0, (ty, c.0));
            }
            self.define_all(id, Some(ty), tree[data.methods].iter().copied());
        }
        let items = file.module.items.iter().filter_map(|item| match *item {
            Item::Signature(s) => Some(MethodItem::Signature(s)),
            Item::Clause(c) => Some(MethodItem::Clause(c)),
            _ => None,
        });
        self.define_all(id, None, items);
        self.name_sets(id);
    }

    fn import(&mut self, id: usize, file: &File<'a>) {
        let source = file.source;
        for &(from, item) in &file.imports {
            let [name, local] = [item.exported, item.local].map(|n| n.text(source));
            let theirs = &self.files[from];
            let ty = theirs.types.get(name).copied();
            let def = theirs.names.get(name).copied();
            let maker = theirs.constructors.get(name).map(|&m| (local, m));
            let mut makers: Vec<_> = maker.into_iter().collect();
            if item.constructors
                && let Some(Named::Type(ty)) = ty
            {
                let all = self.types[wide(ty)].constructors.iter();
                makers.extend(all.map(|c| (c.0, (ty, c.0))));
            }
            let ours = &mut self.files[id];
            ours.types.extend(ty.map(|t| (local, t)));
            ours.names.extend(def.map(|d| (local, d)));
            ours.constructors.extend(makers);
        }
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
            for c in &self.types[wide(owner)].constructors {
                if c.0 == name || item.constructors {
                    ours.constructors.insert(c.0, (owner, c.0));
                }
            }
        }
    }

    /// The library type that a constructor such as `Once` belongs to.
    fn maker(&mut self, module: &str, name: &str) -> Option<u32> {
        let types = standard::DECLARATIONS.iter().filter(|d| d.0 == module);
        types.into_iter().find_map(|d| {
            let id = self.library_type(d.1)?;
            let mut all = self.types[wide(id)].constructors.iter();
            all.any(|c| c.0 == name).then_some(id)
        })
    }

    fn define_all(
        &mut self,
        file: usize,
        owner: Option<u32>,
        items: impl Iterator<Item = MethodItem>,
    ) {
        let source = self.files[file].source;
        for item in items {
            let (name, signature, clause) = match item {
                MethodItem::Signature(s) => (s.name, Some(s), None),
                MethodItem::Clause(c) => (c.name, None, Some(c)),
                _ => continue,
            };
            let name = name.text(source);
            let last = self.defs.last_mut();
            if let Some(last) =
                last.filter(|d| d.name == name && d.file == file && d.owner == owner)
            {
                last.clauses.extend(clause);
                continue;
            }
            let def = self.defs.len();
            self.defs.push(Def {
                file,
                name,
                owner,
                signature,
                whole: signature.is_some_and(|s| !has_hole(s.span.text(source))),
                clauses: clause.into_iter().collect(),
                state: State::New,
                scheme: Scheme {
                    ty: Terms::CLOSED,
                    constraints: [].into(),
                },
                unsettled: Vec::new(),
                failed: false,
                error: None,
                uses: Vec::new(),
            });
            match owner {
                Some(ty) => _ = self.types[wide(ty)].methods.insert(name, def),
                None => _ = self.files[file].names.insert(name, Known::Def(def)),
            }
        }
    }

    /// Note the names of sets such as `Problem = [Late(Nat), Early]`.
    fn name_sets(&mut self, file: usize) {
        let mut sets = Vec::new();
        for (&name, &ty) in &self.files[file].types {
            if let Named::Alias(from, alias) = ty
                && alias.params.is_empty()
                && matches!(self.files[from].tree[alias.ty], ast::Type::Variants { .. })
            {
                sets.push((name, from, alias));
            }
        }
        sets.sort_unstable_by_key(|s| s.0);
        for (name, from, alias) in sets {
            let mut scope = self.scope_of(from, GENERIC);
            if let Some(t) = self.written(&mut scope, alias.ty) {
                self.files[file].sets.push((name, t));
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
                    return self.fresh();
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
                let (ty, new) = self.instantiate(&scheme);
                if self.whole_signature(def).is_none() {
                    self.defs[def].uses.push((self.body.def, new));
                }
                ty
            }
        }
    }

    /// Infer the types in a body.
    fn read(&mut self, def: usize, level: u32) {
        let file = &self.files[self.defs[def].file];
        let mut body = Body::new(def, self.defs[def].file, file.source, file.tree);
        body.level = level;
        let outer = std::mem::replace(&mut self.body, body);
        let lowest = std::mem::replace(&mut self.lowest, u32::MAX);
        let clauses = self.defs[def].clauses.clone();
        let count = clauses.first().map_or(0, |c| c.patterns.len());
        if let Some(ty) = self.head(def, count) {
            let parts = self.terms.parts(ty);
            let split = count > 0 && parts.len() == count + 1;
            self.body.result = if split { parts[count] } else { ty };
            self.clauses(&clauses, if split { &parts[..count] } else { &[] });
            self.solve_rest();
            self.check_numbers();
        }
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
            self.terms.apply(Head::Function, [host, result])
        } else if count == 0 {
            self.fresh()
        } else {
            let all: Vec<_> = (0..=count).map(|_| self.fresh()).collect();
            self.terms.apply(Head::Function, all)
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
        self.lowest = u32::MAX;
        let first = self.waiting.iter().position(|&d| match self.defs[d].state {
            State::Active(at) | State::Waiting(at) => at >= level,
            _ => false,
        });
        let group = self.waiting.split_off(first.unwrap_or(0));
        let all = group.iter().flat_map(|&d| self.defs[d].unsettled.iter());
        let all: Rc<[_]> = all.map(|c| c.0).collect();
        let failed = group.iter().any(|&d| self.defs[d].failed);
        for d in group {
            let ty = self.defs[d].scheme.ty;
            let value = self.defs[d].clauses.iter().all(|c| c.patterns.is_empty());
            for t in all.iter().flat_map(|c| c.types()).chain([ty]) {
                if value {
                    self.terms.share(t);
                } else {
                    self.terms.generalize(t, level);
                }
            }
            let def = &mut self.defs[d];
            def.state = State::Done;
            def.failed = failed;
            if !value {
                def.scheme.constraints = Rc::clone(&all);
            }
        }
    }

    /// Give a definition the types that all its callers agree on. They are finished.
    fn finish(&mut self, def: usize) {
        let file = self.defs[def].file;
        let Scoped { source, tree, .. } = self.files[file];
        self.body = Body::new(def, file, source, tree);
        self.agree(def);
        self.body.constraints = std::mem::take(&mut self.defs[def].unsettled);
        self.solve();
        for (c, _) in self.body.constraints.clone() {
            c.types().into_iter().for_each(|t| self.default(t));
        }
        self.solve();
        self.default(self.defs[def].scheme.ty);
        self.defs[def].failed |= self.body.error.is_some();
    }

    fn agree(&mut self, def: usize) {
        let uses = std::mem::take(&mut self.defs[def].uses);
        if uses.is_empty() && self.defs[def].name != "main!" {
            return;
        }
        // No type for a variable that nothing decides, and more than one for a
        // variable that each caller decides.
        let mut found: FxHashMap<T, Vec<T>> = FxHashMap::default();
        for (_, new) in uses {
            for (variable, t) in new {
                self.default(t);
                let all = found.entry(variable).or_default();
                let decided = self.terms.variable(t).is_none_or(|v| v.0 == GENERIC);
                if decided && all.iter().all(|&other| !self.terms.same(other, t)) {
                    all.push(t);
                }
            }
        }
        let scheme = &self.defs[def].scheme;
        let constraints = scheme.constraints.iter().flat_map(|c| c.types());
        for t in constraints.chain([scheme.ty]) {
            self.terms.variables(t, &mut |v, level, _| {
                if level == GENERIC {
                    found.entry(v).or_default();
                }
            });
        }
        for (variable, types) in found {
            // A variable of a recursion can stand for another one by now.
            let Some((GENERIC, kind)) = self.terms.variable(variable) else {
                continue;
            };
            match types[..] {
                [] => self.terms.set(variable, Term::Variable(0, kind)),
                [t] if self.terms.find(t) != self.terms.find(variable) => {
                    self.terms.set(variable, Term::Link(t));
                }
                _ => {}
            }
        }
    }

    fn write(&self) -> Signatures<'a> {
        let mut all = Signatures::default();
        for &id in &self.order {
            let def = &self.defs[id];
            let Some(first) = def.clauses.first() else {
                continue;
            };
            let function = !def.name.ends_with('!');
            if def.failed || !function || self.whole_signature(id).is_some() {
                continue;
            }
            let mut writer = Writer {
                infer: self,
                file: def.file,
                variables: Vec::new(),
                decided: false,
                types: Vec::new(),
                text: format!("{} : ", def.name),
                message: false,
            };
            if writer.whole(def.scheme.ty).is_some() {
                all.all.insert((def.file, first.span.start), writer.text);
                for ty in writer.types {
                    if !all.types.contains(&ty) {
                        all.types.push(ty);
                    }
                }
            }
        }
        all
    }
}
