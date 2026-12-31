//! Read the types in signatures and declarations, and write inferred ones.
use super::terms::{GENERIC, Head, Kind, List, T, Term, Terms};
use super::{Constraint, Infer, Named, Scheme};
use crate::{
    ssa::narrow,
    standard::{self, ty},
    wide,
};
use faun_syntax::ast::{self, DataRepresentation, Item, SignatureDecl, Tree, TypeId};
use rustc_hash::FxHashMap;
use std::{borrow::Cow, fmt::Write};

pub(super) const ORDER: &str = "Order";

/// A type that a program or the library declares.
#[derive(Debug)]
pub(super) struct Declared<'a> {
    pub(super) name: &'a str,
    /// The file that declares it. `None` for the library's types.
    pub(super) file: Option<usize>,
    /// The declaration of a library type, until something reads its fields.
    text: Option<&'a str>,
    pub(super) parameters: Vec<T>,
    pub(super) constructors: Vec<(&'a str, Vec<T>)>,
    /// The fields that `value.name` can read.
    pub(super) record: Option<T>,
    pub(super) signatures: Vec<SignatureDecl>,
    pub(super) methods: FxHashMap<&'a str, usize>,
}

/// Where to look for the names in a type, and what its variables are.
pub(super) struct Scope<'a, 't> {
    pub(super) tree: &'t Tree,
    pub(super) source: &'a str,
    pub(super) file: Option<usize>,
    pub(super) names: Vec<(&'a str, T)>,
    pub(super) level: u32,
    /// Whether type variables stand for types that the body doesn't know.
    pub(super) rigid: bool,
    /// The errors of a library function besides those of the function it takes.
    pub(super) added: &'static [&'static str],
    /// The errors of the function that it takes.
    pub(super) taken: Option<T>,
    /// Whether the tags can join others, as in the result of a call.
    pub(super) open: bool,
}

impl<'a> Infer<'a> {
    fn type_variable(&mut self, scope: &mut Scope<'a, '_>, name: &'a str) -> T {
        if let Some(known) = scope.names.iter().find(|n| n.0 == name) {
            return known.1;
        }
        let t = if scope.rigid {
            self.rigid += 1;
            self.terms.apply(Head::Rigid(self.rigid), &[])
        } else {
            self.terms.add(Term::Variable(scope.level, Kind::Value))
        };
        scope.names.push((name, t));
        t
    }

    pub(super) fn written(&mut self, scope: &mut Scope<'a, '_>, id: TypeId) -> Option<T> {
        let tree = scope.tree;
        let list = |infer: &mut Self, scope: &mut Scope<'a, '_>, ids: &[TypeId]| {
            let types = ids.iter().map(|&id| infer.written(scope, id));
            types.collect::<Option<Vec<_>>>()
        };
        Some(match tree[id] {
            ast::Type::Named {
                name, arguments, ..
            } => {
                let args = list(self, scope, &tree[arguments])?;
                return self.named_type(scope, name.text(scope.source), &args);
            }
            ast::Type::Function {
                parameters, result, ..
            } => {
                let open = std::mem::replace(&mut scope.open, false);
                let mut all = list(self, scope, &tree[parameters])?;
                all.push(self.written(scope, result)?);
                scope.open = open;
                self.terms.apply(Head::Function, &all)
            }
            ast::Type::Tuple { members, .. } => {
                let members = list(self, scope, &tree[members])?;
                self.terms.apply(Head::Tuple, &members)
            }
            ast::Type::Hole { .. } => self.hole(scope),
            ast::Type::Record { fields, open, .. } => {
                let fields = tree[fields].iter().map(|f| {
                    let t = self.written(scope, f.ty)?;
                    Some((f.name.text(scope.source), t))
                });
                let fields = fields.collect::<Option<Vec<_>>>()?;
                let rest = self.rest(scope, open);
                self.terms.record(&fields, rest)
            }
            ast::Type::Variants {
                constructors, open, ..
            } => return self.written_tags(scope, constructors, open),
        })
    }

    /// The errors that a signature leaves out. A library function that takes another
    /// returns its errors, and some of its own.
    fn hole(&mut self, scope: &mut Scope<'a, '_>) -> T {
        if scope.added.is_empty() {
            return self.terms.add(Term::Variable(scope.level, Kind::Any));
        }
        let level = scope.level;
        let terms = &mut self.terms;
        let taken =
            *(scope.taken).get_or_insert_with(|| terms.add(Term::Variable(level, Kind::Any)));
        if !scope.open {
            return taken;
        }
        let none = self.terms.list(&[]);
        let added: Vec<_> = scope.added.iter().map(|&name| (name, none)).collect();
        self.terms.tags(&added, taken, false)
    }

    fn written_tags(
        &mut self,
        scope: &mut Scope<'a, '_>,
        tags: ast::Run<ast::ConstructorDecl>,
        open: bool,
    ) -> Option<T> {
        let tree = scope.tree;
        let tags = tree[tags].iter().map(|c| {
            let types = tree[c.fields].iter().map(|&t| self.written(scope, t));
            let types = types.collect::<Option<Vec<_>>>()?;
            Some((c.name.text(scope.source), self.terms.list(&types)))
        });
        let tags = tags.collect::<Option<Vec<_>>>()?;
        let open = open || scope.open && !tags.is_empty();
        let rest = self.rest(scope, open);
        let given = scope.open;
        Some(self.terms.tags(&tags, rest, given))
    }

    fn rest(&mut self, scope: &Scope<'_, '_>, open: bool) -> T {
        if !open {
            Terms::CLOSED
        } else if scope.level == GENERIC {
            self.terms.add(Term::Variable(GENERIC, Kind::Any))
        } else {
            self.terms.add(Term::Tail(scope.level))
        }
    }

    fn named_type(&mut self, scope: &mut Scope<'a, '_>, name: &'a str, args: &[T]) -> Option<T> {
        if name.starts_with(char::is_lowercase) {
            return Some(self.type_variable(scope, name));
        }
        let known = scope.file.and_then(|f| self.files[f].types.get(name));
        match known.copied() {
            Some(Named::Type(id)) => return Some(self.terms.apply(Head::Named(id), args)),
            Some(Named::Alias(file, alias)) => {
                let of = &self.files[file];
                let (tree, source) = (of.tree, of.source);
                return self.alias(scope, (Some(file), source, tree), alias, args);
            }
            None => {}
        }
        if let Some(id) = self.library_type(name) {
            return Some(self.terms.apply(Head::Named(id), args));
        }
        let source = standard::declaration(name)?;
        let module = faun_syntax::parse(source).ok()?;
        let Some(&Item::Alias(alias)) = module.items.first() else {
            return None;
        };
        self.alias(scope, (None, source, &module.tree), alias, args)
    }

    fn alias(
        &mut self,
        scope: &Scope<'a, '_>,
        (file, source, tree): (Option<usize>, &'a str, &Tree),
        alias: ast::AliasDecl,
        args: &[T],
    ) -> Option<T> {
        let place = (file, alias.span.start);
        let shared = file.is_some() && args.is_empty() && !scope.open;
        if shared && let Some(&known) = self.aliases.get(&place) {
            return Some(known);
        }
        // The index reports an alias that names itself.
        (self.nested < 50).then_some(())?;
        self.nested += 1;
        let names = tree[alias.params].iter().map(|p| p.text(source));
        let mut inner = Scope {
            tree,
            source,
            file,
            names: names.zip(args.iter().copied()).collect(),
            ..*scope
        };
        let t = self.written(&mut inner, alias.ty);
        self.nested -= 1;
        let fixed = t.filter(|&t| shared && self.terms.fixed(t));
        self.aliases.extend(fixed.map(|t| (place, t)));
        t
    }

    /// A type of the library, from the text of its declaration.
    pub(super) fn library_type(&mut self, name: &'a str) -> Option<u32> {
        if let Some(&known) = self.library_types.get(name) {
            return known;
        }
        // `Order : [Lt, Eq, Gt]`, but not `Bytes = List(U8)`.
        let text = standard::declaration(name)?;
        let nominal = text
            .find([':', '='])
            .is_some_and(|i| text[i..].starts_with(':'));
        let id = nominal.then(|| self.declare(name, None));
        self.library_types.insert(name, id);
        self.types[wide(id?)].text = Some(text);
        if [ty::BOOL, ty::STR, ty::LIST, ty::RESULT, ORDER].contains(&name) {
            self.terms.others.extend(id);
        }
        id
    }

    /// A type with its fields.
    pub(super) fn declared(&mut self, id: u32) -> &Declared<'a> {
        if let Some(source) = self.types[wide(id)].text.take()
            && let Ok(module) = faun_syntax::parse(source)
            && let Some(&Item::Data(data)) = module.items.first()
        {
            self.define(id, &module.tree, source, data);
        }
        &self.types[wide(id)]
    }

    /// Name a type. Its fields can refer to types that come later.
    pub(super) fn declare(&mut self, name: &'a str, file: Option<usize>) -> u32 {
        self.types.push(Declared {
            name,
            file,
            text: None,
            parameters: Vec::new(),
            constructors: Vec::new(),
            record: None,
            signatures: Vec::new(),
            methods: FxHashMap::default(),
        });
        narrow(self.types.len() - 1)
    }

    pub(super) fn define(&mut self, id: u32, tree: &Tree, source: &'a str, data: ast::DataDecl) {
        let mut scope = Scope {
            tree,
            source,
            file: self.types[wide(id)].file,
            names: Vec::new(),
            level: GENERIC,
            rigid: false,
            added: &[],
            taken: None,
            open: false,
        };
        let names = tree[data.params].iter().map(|p| p.text(source));
        let parameters = names.map(|n| self.type_variable(&mut scope, n)).collect();
        let mut constructors = Vec::new();
        let mut record = None;
        match data.representation {
            DataRepresentation::Sum(all) => {
                for c in &tree[all] {
                    let fields = tree[c.fields].iter();
                    let fields = fields.map(|&t| self.written(&mut scope, t));
                    if let Some(fields) = fields.collect() {
                        constructors.push((c.name.text(source), fields));
                    }
                }
            }
            DataRepresentation::Wrapper(t) => {
                if let Some(inner) = self.written(&mut scope, t) {
                    constructors.push((data.name.text(source), vec![inner]));
                    record = matches!(self.terms.get(inner), Term::Record(..)).then_some(inner);
                }
            }
        }
        let ty = &mut self.types[wide(id)];
        (ty.parameters, ty.constructors, ty.record) = (parameters, constructors, record);
    }

    /// The type of a definition, from its signature, and what a `where` asks of it.
    pub(super) fn signature(
        &mut self,
        scope: &mut Scope<'a, '_>,
        sig: &SignatureDecl,
    ) -> Option<Scheme<'a>> {
        let tree = scope.tree;
        let ty = self.signature_type(scope, sig.ty)?;
        let mut constraints = Vec::new();
        let parameters = scope.names.len();
        self.constraints(scope, &tree[sig.constraints], &mut constraints)?;
        if scope.rigid && !constraints.is_empty() {
            self.body.at = sig.span;
            self.assumptions(&constraints, &scope.names[..parameters]);
        }
        Some(Scheme {
            ty,
            constraints: constraints.into(),
        })
    }

    /// Add what a `where` asks, with each alias such as `Ordered(a)` expanded.
    fn constraints(
        &mut self,
        scope: &mut Scope<'a, '_>,
        from: &[ast::Constraint],
        all: &mut Vec<Constraint<'a>>,
    ) -> Option<()> {
        for &c in from {
            match c {
                ast::Constraint::Member {
                    variable,
                    member,
                    ty,
                    ..
                } => {
                    let owner = self.type_variable(scope, variable.text(scope.source));
                    let ty = self.signature_type(scope, ty)?;
                    let name = member.text(scope.source);
                    all.push(Constraint::Member { owner, name, ty });
                }
                ast::Constraint::Alias {
                    name, arguments, ..
                } => {
                    let types = scope.tree[arguments].iter();
                    let types = types.map(|&t| self.written(scope, t));
                    let types: Vec<_> = types.collect::<Option<_>>()?;
                    self.expand(scope, name.text(scope.source), &types, all)?;
                }
            }
        }
        Some(())
    }

    fn expand(
        &mut self,
        scope: &Scope<'a, '_>,
        name: &str,
        types: &[T],
        all: &mut Vec<Constraint<'a>>,
    ) -> Option<()> {
        (self.nested < 50).then_some(())?;
        let file = scope.file.map(|f| &self.files[f]);
        let known = file.and_then(|f| Some((f.source, f.tree, *f.bounds.get(name)?)));
        let module;
        let (source, tree, alias) = if let Some(known) = known {
            known
        } else {
            let source = standard::declaration(name)?;
            module = faun_syntax::parse(source).ok()?;
            let Some(&Item::Constraints(alias)) = module.items.first() else {
                return None;
            };
            (source, &module.tree, alias)
        };
        let names = tree[alias.parameters].iter().map(|p| p.text(source));
        let mut inner = Scope {
            tree,
            source,
            names: names.zip(types.iter().copied()).collect(),
            ..*scope
        };
        self.nested += 1;
        let found = self.constraints(&mut inner, &tree[alias.constraints], all);
        self.nested -= 1;
        found
    }

    /// Say that two types aren't the same.
    pub(super) fn mismatch(&self, a: T, b: T) -> String {
        let function = |t| matches!(self.terms.get(t), Term::Apply(Head::Function, _));
        let value = |t| matches!(self.terms.variable(t), Some((_, Kind::Value)));
        if value(a) && function(b) || value(b) && function(a) {
            return "a function cannot be used as a value".to_owned();
        }
        let number = |t| matches!(self.terms.variable(t), Some((_, kind)) if kind.numeric());
        let (a, b) = if number(b) { (b, a) } else { (a, b) };
        let text = |t| {
            let mut writer = Writer {
                infer: self,
                file: self.body.file,
                variables: Vec::new(),
                decided: true,
                types: Vec::new(),
                text: String::new(),
                message: true,
            };
            writer.write(t).map(|()| writer.text)
        };
        match (text(a), text(b)) {
            (_, Some(b)) if number(a) => format!("a number doesn't have the type `{b}`"),
            (Some(a), Some(b)) => format!("the types `{a}` and `{b}` don't match"),
            _ => "the types don't match".into(),
        }
    }

    fn signature_type(&mut self, scope: &mut Scope<'a, '_>, ty: ast::SignatureType) -> Option<T> {
        let open = std::mem::replace(&mut scope.open, false);
        let parameters = scope.tree[ty.parameters].iter();
        let parameters = parameters.map(|&t| self.written(scope, t));
        let mut all = parameters.collect::<Option<Vec<_>>>()?;
        scope.open = open;
        let result = self.written(scope, ty.result)?;
        if all.is_empty() {
            return Some(result);
        }
        all.push(result);
        Some(self.terms.apply(Head::Function, &all))
    }
}

/// Writes types as a file would, with the names that it has for them.
pub(super) struct Writer<'i, 'a> {
    pub(super) infer: &'i Infer<'a>,
    pub(super) file: usize,
    pub(super) variables: Vec<T>,
    /// Whether the body decides any other variable.
    pub(super) decided: bool,
    /// The types that the file has no name for.
    pub(super) types: Vec<(usize, usize, String, String)>,
    pub(super) text: String,
    /// Whether this is for a message, which has the names in the source.
    pub(super) message: bool,
}

impl<'a> Writer<'_, 'a> {
    /// Append a type, or stop if the file has no way to write it.
    pub(super) fn write(&mut self, t: T) -> Option<()> {
        let infer = self.infer;
        match infer.terms.get(t) {
            Term::Apply(Head::Named(id), args) => {
                let name = self.name(id)?;
                self.text.push_str(&name);
                if args.len() > 0 {
                    let errors = infer.types[wide(id)].name == ty::RESULT;
                    self.arguments(&infer.terms[args], errors)?;
                }
            }
            Term::Apply(Head::Tuple, members) => {
                // A tuple needs the layout of each member. If only the receiver
                // of a method decides it, specialize the body at each call.
                let unknown = |&item| {
                    infer.terms.variable(item).is_some()
                        && !self.variables.contains(&infer.terms.find(item))
                };
                if self.decided && !self.message && infer.terms[members].iter().any(unknown) {
                    return None;
                }
                self.arguments(&infer.terms[members], false)?;
            }
            Term::Apply(Head::Function, types) => {
                self.text.push('(');
                self.function(types)?;
                self.text.push(')');
            }
            Term::Record(..) => self.record(t)?,
            Term::Tags(..) => self.tags(t, false)?,
            Term::Variable(..) => self.variable(infer.terms.find(t)),
            Term::Apply(Head::Rigid(_), _) => {
                let mut names = infer.body.names.iter();
                let name = names.find(|n| infer.terms.same(n.1, t))?.0;
                self.text.push_str(name);
            }
            Term::Apply(..) | Term::Link(_) | Term::Tail(_) => return None,
        }
        Some(())
    }

    /// Whether a function takes records of several types, and one of them is declared.
    /// Without a signature, the code generator reads the function once for each type.
    fn splits(&self, t: T) -> bool {
        let terms = &self.infer.terms;
        let mut varied = false;
        terms.variables(t, &mut |_, _, _| varied = true);
        let mut declared = self.infer.files.iter().flat_map(|f| &f.records);
        varied && declared.any(|d| terms.has_row(d.1, t, |_, _, _| true))
    }

    fn record(&mut self, t: T) -> Option<()> {
        let (fields, rest) = self.infer.terms.row(t);
        if rest != Terms::CLOSED {
            self.text.push('_');
            return Some(());
        }
        if !self.message
            && let Some(name) = self.alias(t, |file| &file.records)
        {
            self.text.push_str(&name);
            return Some(());
        }
        if !self.message && !self.decided && self.splits(t) {
            return None;
        }
        self.text.push('{');
        for (i, (name, types)) in fields.iter().enumerate() {
            let comma = if i > 0 { ", " } else { "" };
            let _ = write!(self.text, "{comma}{name}: ");
            self.write(self.infer.terms.one(*types))?;
        }
        self.text.push('}');
        Some(())
    }

    fn variable(&mut self, t: T) {
        let known = self.variables.iter().position(|&v| v == t);
        if known.is_none() && self.decided {
            self.text.push('_');
            return;
        }
        let i = known.unwrap_or_else(|| {
            self.variables.push(t);
            self.variables.len() - 1
        });
        let _ = write!(self.text, "t{i}");
    }

    /// Append the type of a definition.
    pub(super) fn whole(&mut self, t: T, effect: bool) -> Option<()> {
        let Term::Apply(Head::Function, types) = self.infer.terms.get(t) else {
            self.decided = true;
            return self.write(t);
        };
        let infer = self.infer;
        let (&result, parameters) = infer.terms[types].split_last()?;
        self.parameters(parameters)?;
        if effect {
            // Inference doesn't tell which parameters are effects.
            let arrow = self.text.len() - " -> ".len();
            (!self.text[..arrow].contains(" -> ")).then_some(())?;
            self.text.replace_range(arrow.., " => ");
        }
        self.decided = true;
        self.write(result)?;
        (!self.text.ends_with("> _")).then_some(())
    }

    /// Append the result of a function after its written parameters, whose type variables
    /// the result can't have.
    pub(super) fn result(&mut self, t: T) -> Option<()> {
        let Term::Apply(Head::Function, types) = self.infer.terms.get(t) else {
            return None;
        };
        self.write(*self.infer.terms[types].last()?)?;
        (self.variables.is_empty() && !self.text.ends_with("> _")).then_some(())
    }

    fn function(&mut self, types: List) -> Option<()> {
        let infer = self.infer;
        let (&result, parameters) = infer.terms[types].split_last()?;
        self.parameters(parameters)?;
        self.write(result)
    }

    /// Append the types of parameters and an arrow.
    fn parameters(&mut self, parameters: &[T]) -> Option<()> {
        let pair = |t: T| matches!(self.infer.terms.get(t), Term::Apply(Head::Tuple, _));
        if let [one] = parameters
            && !pair(*one)
        {
            self.write(*one)?;
        } else {
            self.arguments(parameters, false)?;
        }
        self.text.push_str(" -> ");
        Some(())
    }

    fn arguments(&mut self, args: &[T], errors: bool) -> Option<()> {
        self.text.push('(');
        for (i, &arg) in args.iter().enumerate() {
            if i > 0 {
                self.text.push_str(", ");
            }
            // When only errors occur, a field such as [Error(Bad)] has no
            // success payload. Leave a signature free for its callers to decide.
            let last = errors && i == 1;
            let empty = last || errors && self.decided && !self.message;
            match self.infer.terms.get(arg) {
                Term::Variable(level, _) if empty && level != GENERIC => self.text.push_str("[]"),
                Term::Tags(..) if last => self.tags(arg, true)?,
                _ => self.write(arg)?,
            }
        }
        self.text.push(')');
        Some(())
    }

    fn tags(&mut self, t: T, errors: bool) -> Option<()> {
        let infer = self.infer;
        let (tags, rest) = infer.terms.row(t);
        (rest == Terms::CLOSED || infer.terms.variable(rest)?.0 != GENERIC).then_some(())?;
        if let Some(name) = self.set(t, errors) {
            self.text.push_str(&name);
            return Some(());
        }
        self.text.push('[');
        for (i, (name, types)) in tags.iter().enumerate() {
            let comma = if i > 0 { ", " } else { "" };
            let _ = write!(self.text, "{comma}{name}");
            if types.len() > 0 {
                self.arguments(&infer.terms[*types], false)?;
            }
        }
        self.text.push(']');
        Some(())
    }

    /// The name of a record or a set of tags that this file or one before it has a
    /// name for.
    fn alias(
        &mut self,
        t: T,
        named: impl for<'s> Fn(&'s super::Scoped<'a>) -> &'s [(&'a str, T)],
    ) -> Option<Cow<'a, str>> {
        let infer = self.infer;
        let same = |file: usize| {
            let mut all = named(&infer.files[file]).iter();
            all.find(|s| infer.terms.same_fields(s.1, t)).map(|s| s.0)
        };
        if let Some(name) = same(self.file) {
            return Some(name.into());
        }
        let (from, name) = (0..self.file).find_map(|i| Some((i, same(i)?)))?;
        Some(self.foreign(from, name))
    }

    /// The name of a set of tags. Sets of errors can share their tags, but other
    /// values have the type of the declared set.
    fn set(&mut self, t: T, errors: bool) -> Option<Cow<'a, str>> {
        let infer = self.infer;
        if let Some(name) = self.alias(t, |file| &file.sets) {
            return Some(name);
        }
        if errors || infer.terms.row(t).1 == Terms::CLOSED {
            return None;
        }
        let mut larger = infer.files[self.file].sets.iter();
        let first = larger.find(|s| infer.terms.contains(s.1, t))?;
        let other = larger.any(|s| infer.terms.contains(s.1, t));
        (!other).then_some(first.0.into())
    }

    fn name(&mut self, id: u32) -> Option<Cow<'a, str>> {
        let ty = &self.infer.types[wide(id)];
        if self.message {
            return Some(ty.name.into());
        }
        let types = &self.infer.files[self.file].types;
        let mut names = types.iter();
        if let Some(n) = names.find(|n| matches!(n.1, Named::Type(t) if *t == id)) {
            return Some((*n.0).into());
        }
        if let Some(from) = ty.file {
            return Some(self.foreign(from, ty.name));
        }
        let free = standard::prelude(ty.name) && !types.contains_key(ty.name);
        free.then_some(ty.name.into())
    }

    /// A name for a type of a file that this one doesn't import it from.
    fn foreign(&mut self, from: usize, name: &'a str) -> Cow<'a, str> {
        if self.message {
            return name.into();
        }
        let here = format!("{name}_{from}");
        self.types
            .push((self.file, from, name.to_owned(), here.clone()));
        here.into()
    }
}
