//! Parameter types and the result occupy consecutive slots in the file.
mod inferred;

use super::{Def, Diagnostic, ERRORS, FieldErrors, Index, SCHEMA, is_written};

use crate::check::{
    BOOL, F64, HOST, INT, NAT, PAIR, RESULT, TEXT, TUPLES, Ty, U8, U16, U32, U64, Word, tuple,
};
use crate::{ssa::narrow, standard::ty, wide};
use faun_syntax::{
    ast,
    ast::{Tree, TypeId},
    lex::Kind,
};

use crate::clauses::{named, open_result};

pub(super) const LIMIT: usize = 10_000;
const EFFECT: u16 = 1 << 15;

pub(crate) struct Bounds<'a> {
    pub(crate) names: Vec<&'a str>,
    pub(crate) members: Vec<Bound<'a>>,
    pub(crate) grows: bool,
    pub(crate) open: u16,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Bound<'a> {
    pub(crate) variable: usize,
    pub(crate) name: &'a str,
    pub(crate) arity: usize,
    /// What it returns, if a `where` clause says so.
    pub(crate) result: Option<Type>,
}

impl<'a> Bounds<'a> {
    fn add(&mut self, var: &str, (name, arity): (&'a str, usize), result: Option<Type>) {
        if let Some(variable) = self.names.iter().position(|&n| n == var) {
            let bound = Bound {
                variable,
                name,
                arity,
                result,
            };
            if !self.members.contains(&bound) {
                self.members.push(bound);
            }
        }
    }
}

pub(crate) struct Signature<'a> {
    pub(crate) args: &'a [Type],
    pub(crate) result: Type,
    types: &'a [Type],
    pub(crate) required: &'a [(&'a str, Type)],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Type {
    Data(u16),
    Record(u32, u16),    // required fields of an open record
    Variable(u16, bool), // a or List(a)
    /// A function with this many parameters, plus `EFFECT` if it has effects.
    Callback(u32, u16),
    /// `[]`, which no value has, such as the result of a function that ends the
    /// program.
    Never,
    /// A list of another type.
    List(u32),
    /// A generic type, followed by its arguments.
    Applied(u32, u16),
}

impl Signature<'_> {
    /// Whether a type with arguments is part of it.
    pub(crate) fn names_types(&self) -> bool {
        let mut all = self.args.iter().chain([&self.result]);
        all.any(|t| matches!(t, Type::Applied(..) | Type::List(_)))
    }

    /// Whether a type has the variable `name` in it.
    pub(crate) fn uses(&self, t: Type, name: u16) -> bool {
        match t {
            Type::Variable(v, _) => v == name,
            Type::List(at) => self.uses(self.inner(at), name),
            Type::Applied(at, n) => {
                let (_, args) = self.applied(at, n);
                args.iter().any(|&t| self.uses(t, name))
            }
            _ => false,
        }
    }

    pub(crate) fn applied(&self, start: u32, count: u16) -> (Ty, &[Type]) {
        applied(self.types, start, count)
    }

    pub(crate) fn inner(&self, at: u32) -> Type {
        self.types[wide(at)]
    }

    /// Whether a parameter is a function that can have effects.
    pub(crate) const fn takes_effect(&self, i: usize) -> bool {
        matches!(self.args[i], Type::Callback(_, n) if n & EFFECT != 0)
    }

    pub(crate) fn callback(&self, start: u32, n: u16) -> (&[Type], Type) {
        let types = &self.types[wide(start)..];
        let n = usize::from(n & !EFFECT);
        (&types[..n], types[n])
    }
}

fn applied(types: &[Type], start: u32, count: u16) -> (Ty, &[Type]) {
    let types = &types[wide(start)..][..=usize::from(count)];
    let Type::Data(ty) = types[0] else {
        unreachable!("the first is the generic type");
    };
    (ty.into(), &types[1..])
}

/// Whether a type is `[]`, the result of an effect that ends the program.
const fn ends(ty: &ast::Type) -> bool {
    matches!(ty, ast::Type::Variants { constructors, open: false, .. } if constructors.is_empty())
}

/// Note what a signature leaves to the caller, and whether a call returns.
fn mark(def: &mut Def, generic: bool, types: &[Type]) {
    let has = |of: fn(&Type) -> bool| types.iter().any(of);
    let record = has(|t| matches!(t, Type::Record(..)));
    let left = record || has(|t| matches!(t, Type::Callback(..)));
    let ends = types.ends_with(&[Type::Never]);
    def.patterns |= u8::from(left || generic) * super::NEEDS_CALLER;
    def.patterns |= u8::from(record) * super::OPEN + u8::from(ends) * super::ENDS;
}

/// Whether a type uses a type variable.
fn has_variable(source: &str, tree: &Tree, id: TypeId) -> bool {
    let any = |ids: &[TypeId]| ids.iter().any(|&id| has_variable(source, tree, id));
    match tree[id] {
        ast::Type::Named {
            name, arguments, ..
        } => name.text(source).starts_with(char::is_lowercase) || any(&tree[arguments]),
        ast::Type::Tuple { members, .. } => any(&tree[members]),
        ast::Type::Record { fields, .. } => {
            let mut fields = tree[fields].iter();
            fields.any(|f| has_variable(source, tree, f.ty))
        }
        _ => false,
    }
}

/// A caller chooses the rest of a row. Only a parameter may be a
/// function, and the arguments passed to that function reverse direction.
#[derive(Clone, Copy)]
pub(super) enum Position {
    Parameter,
    Argument,
    Input,
    Output,
}

#[derive(Clone, Copy)]
pub(super) enum Scope<'a> {
    Signature(bool),
    Declaration(&'a [ast::Name], Option<ast::Name>),
}

impl<'a> Index<'a> {
    pub(super) fn parameters_of<'s>(
        &self,
        params: &'s [ast::Name],
        alias: Option<ast::Name>,
    ) -> Result<Scope<'s>, Diagnostic> {
        for (i, &p) in params.iter().enumerate() {
            let name = p.text(self.source);
            if params[..i].iter().any(|q| q.text(self.source) == name) {
                return Err(self.at(p.0, format!("duplicate type parameter {name}")));
            }
        }
        Ok(Scope::Declaration(params, alias))
    }

    fn arity_of(&self, name: &str) -> Option<usize> {
        match name {
            ty::LIST => Some(1),
            ty::RESULT => Some(2),
            _ if let Some(t) = self.scalar(name) => Some(self.parameters(t)),
            _ if self.prelude.host == Some(name) => Some(0),
            _ if let Some(h) = self.heads.iter().find(|h| h.name == name) => Some(h.arity),
            _ if self.synonyms.iter().any(|h| h.0 == name)
                || self.errors.iter().any(|h| h.0 == name) =>
            {
                Some(0)
            }
            _ => self.templates.iter().find(|h| h.0 == name).map(|h| h.1),
        }
    }

    fn check_type_name(
        &self,
        name: ast::Name,
        count: usize,
        gives: bool,
        scope: Scope<'_>,
    ) -> Result<(), Diagnostic> {
        let word = name.text(self.source);
        if self.in_library() {
            return Ok(());
        }
        let arity = if word.starts_with(char::is_lowercase) {
            if let Scope::Declaration(params, _) = scope
                && !params.iter().any(|p| p.text(self.source) == word)
            {
                return Err(self.at(name.0, format!("undeclared type variable {word}")));
            }
            0
        } else {
            if let Scope::Declaration(_, Some(alias)) = scope
                && alias.text(self.source) == word
            {
                return Err(self.at(name.0, format!("recursive alias {word}")));
            }
            if self.constraints.iter().any(|a| a.0 == word) {
                return Err(self.at(name.0, "a set of bounds belongs in a where clause"));
            }
            if gives && self.heads.iter().any(|a| a.open && a.name == word) {
                return Err(self.at(name.0, "the caller cannot choose the rest of this type"));
            }
            self.arity_of(word)
                .ok_or_else(|| self.at(name.0, format!("unknown type {word}")))?
        };
        if count != arity {
            let noun = if arity == 1 { "argument" } else { "arguments" };
            return Err(self.at(name.0, format!("type {word} takes {arity} {noun}")));
        }
        Ok(())
    }

    pub(super) fn position(
        &self,
        tree: &Tree,
        id: TypeId,
        at: Position,
        scope: Scope<'_>,
    ) -> Result<(), Diagnostic> {
        use Position::{Argument, Input, Output, Parameter};
        use ast::Type as T;
        let gives = matches!(at, Output | Argument);
        let nested = if gives { Output } else { Input };
        let data = |&t| self.position(tree, t, nested, scope);
        match tree[id] {
            T::Function {
                parameters, result, ..
            } if matches!(at, Parameter | Argument) => {
                let arg = if gives { Parameter } else { Argument };
                for &p in &tree[parameters] {
                    self.position(tree, p, arg, scope)?;
                }
                data(&result)
            }
            T::Function { span, .. } => Err(self.at(span, "a function type must be a parameter")),
            T::Hole { span } if !matches!(scope, Scope::Signature(true)) => {
                Err(self.at(span, "no type hole is allowed here"))
            }
            T::Hole { .. } => Ok(()),
            T::Record { open: true, .. } | T::Variants { open: true, .. } if gives => Err(self.at(
                tree[id].span(),
                "the caller cannot choose the rest of this type",
            )),
            T::Named {
                name, arguments, ..
            } => {
                self.check_type_name(name, arguments.len(), gives, scope)?;
                tree[arguments].iter().try_for_each(data)
            }
            T::Tuple { members, .. } => tree[members].iter().try_for_each(data),
            T::Record { fields, .. } => tree[fields].iter().try_for_each(|f| data(&f.ty)),
            T::Variants { constructors, .. } => {
                self.unique_tags(&tree[constructors])?;
                tree[constructors]
                    .iter()
                    .flat_map(|c| &tree[c.fields])
                    .try_for_each(data)
            }
        }
    }

    fn unique_tags(&self, tags: &[ast::ConstructorDecl]) -> Result<(), Diagnostic> {
        for (i, c) in tags.iter().enumerate() {
            let name = c.name.text(self.source);
            if tags[..i]
                .iter()
                .any(|other| other.name.text(self.source) == name)
            {
                return Err(self.at(c.name.0, format!("duplicate tag `{name}`")));
            }
        }
        Ok(())
    }

    pub(super) fn positions(
        &self,
        tree: &Tree,
        ty: ast::SignatureType,
        result: Position,
        holes: bool,
    ) -> Result<(), Diagnostic> {
        use Position::{Argument, Output, Parameter};
        let arg = if matches!(result, Output) {
            Parameter
        } else {
            Argument
        };
        for &p in &tree[ty.parameters] {
            self.position(tree, p, arg, Scope::Signature(holes))?;
        }
        self.position(tree, ty.result, result, Scope::Signature(holes))
    }

    pub(super) fn check_bound(
        &self,
        tree: &Tree,
        bound: ast::Constraint,
    ) -> Result<(), Diagnostic> {
        let (name, args) = match bound {
            ast::Constraint::Member { ty, .. } => {
                return self.positions(tree, ty, Position::Input, false);
            }
            ast::Constraint::Alias {
                name, arguments, ..
            } => (name, &tree[arguments]),
        };
        for bound in self.alias_bounds(name.text(self.source)) {
            // A method can introduce a variable local to the alias.
            let Some(&id) = args.get(bound.variable) else {
                continue;
            };
            let argument = named(self.source, tree[id]);
            if !argument.is_some_and(|(n, a)| n.starts_with(char::is_lowercase) && a.is_empty()) {
                return Err(self.at(name.0, "a bound needs a type variable"));
            }
        }
        Ok(())
    }

    pub(crate) fn signature(&self, d: Def) -> Option<Signature<'_>> {
        let types = self.signatures.get(wide(d.signature.checked_sub(1)?)..)?;
        Some(Signature {
            args: &types[..d.arity()],
            result: types[d.arity()],
            types: &self.signatures,
            required: &self.required,
        })
    }

    /// The requirements of an inferred or written signature.
    pub(crate) fn bounds(&self, d: Def) -> Option<&Bounds<'a>> {
        let i = self.bounded.binary_search_by_key(&d.signature, |b| b.0);
        Some(&self.bounded[i.ok()?].1)
    }

    pub(crate) fn scalar(&self, name: &str) -> Option<Ty> {
        match name {
            ty::INT => Some(INT),
            ty::U8 => Some(U8),
            ty::STR => Some(TEXT),
            ty::NAT => Some(NAT),
            ty::U64 => Some(U64),
            ty::U16 => Some(U16),
            ty::U32 => Some(U32),
            ty::F64 => Some(F64),
            ty::BOOL => Some(BOOL),
            _ => {
                let alias = self.aliases.iter().find(|a| a.0 == name);
                let library = || self.prelude.types.iter().find(|t| t.0 == name);
                alias.map(|a| a.1).or_else(|| library().map(|t| t.1))
            }
        }
    }

    /// Whether a function has a result whose error is any type, because no argument
    /// decides it. It then always returns `Ok`.
    pub(crate) fn never_fails(&self, d: Def) -> bool {
        let Some(sig) = self.signature(d).filter(|_| d.needs_caller()) else {
            return false;
        };
        let errors = |t: Type| {
            self.parts(t).find_map(|part| match part {
                Type::Applied(at, 2) => match applied(&self.signatures, at, 2) {
                    (RESULT, &[_, Type::Variable(i, false)]) => Some(i),
                    _ => None,
                },
                _ => None,
            })
        };
        let Some(error) = errors(sig.result) else {
            return false;
        };
        let names = |t: Type| {
            let any = matches!(t, Type::Callback(..));
            any || self
                .parts(t)
                .any(|t| matches!(t, Type::Variable(i, _) if i == error))
        };
        !sig.args.iter().any(|&t| names(t)) && self.bounds(d).is_none_or(|b| b.members.is_empty())
    }

    /// How many parameters a type has.
    pub(super) fn parameters(&self, ty: Ty) -> usize {
        let own = self.generics.iter().find(|g| g.0 == ty).map(|g| g.1);
        let library = || self.prelude.types.iter().find(|t| t.1 == ty).map(|t| t.2);
        own.or_else(library).unwrap_or(0)
    }

    pub(super) fn apply(&mut self, template: Ty, args: &[Type]) -> Option<Type> {
        let start = narrow(self.signatures.len());
        self.signatures.push(Type::Data(template.try_into().ok()?));
        self.signatures.extend(args);
        Some(Type::Applied(start, args.len().try_into().ok()?))
    }

    pub(super) fn simple_signature(&mut self, start: usize, d: Def) -> Option<u32> {
        use Kind::{Arrow, Comma, LParen, RParen, TypeIdent};
        let [params @ .., arrow, result] = &self.tokens[start + 2..d.start()] else {
            return None;
        };
        (arrow.kind == Arrow).then_some(())?;
        let args = match params {
            [_] if d.arity == 1 => params,
            [l, args @ .., r] if d.arity > 1 && l.kind == LParen && r.kind == RParen => args,
            _ => return None,
        };
        (args.len() + 1 == 2 * d.arity()).then_some(())?;
        for sep in args.iter().skip(1).step_by(2) {
            (sep.kind == Comma).then_some(())?;
        }
        let index = u32::try_from(self.signatures.len() + 1).ok()?;
        for token in args.iter().step_by(2).chain([result]) {
            (token.kind == TypeIdent).then_some(())?;
            let ty = self.scalar(token.text(self.source))?;
            (self.parameters(ty) == 0).then_some(())?;
            self.signatures.push(Type::Data(ty.try_into().ok()?));
        }
        Some(index)
    }

    pub(super) fn list_type(&mut self, mut item: Type) -> Option<Type> {
        let result = match item {
            Type::Data(t) => crate::check::payload(t.into()).is_some(),
            Type::Applied(at, _) => {
                self.signatures[wide(at)] == Type::Data(RESULT.try_into().ok()?)
            }
            _ => false,
        };
        if result {
            // The same as `Front::stored` does.
            item = self.apply(tuple(1)?, &[item])?;
        }
        Some(match item {
            Type::Variable(i, false) => Type::Variable(i, true),
            Type::Data(t) => {
                let list = crate::check::list_of(t.into())?;
                Type::Data(list.try_into().ok()?)
            }
            inner => {
                self.signatures.push(inner);
                Type::List(narrow(self.signatures.len() - 1))
            }
        })
    }

    fn result_type(&mut self, value: Type) -> Option<Type> {
        if let Type::Data(t) = value
            && let Some(t) = crate::check::result(t.into())
        {
            return Some(Type::Data(t.try_into().ok()?));
        }
        self.apply(RESULT, &[value])
    }

    /// The type of a record such as `{key: k, value: v}`, whose fields use type
    /// variables, or of any other record with the same names.
    fn open_record(&mut self, tree: &Tree, id: TypeId, vars: &mut Vec<&'a str>) -> Option<Type> {
        let ast::Type::Record {
            fields,
            open: false,
            ..
        } = tree[id]
        else {
            return None;
        };
        let source = self.source;
        let fields = tree[fields].iter().map(|f| (f.name.text(source), f.ty));
        self.record_shape(
            fields,
            |id| has_variable(source, tree, id),
            |file, id| file.atom(tree, id, vars),
        )
    }

    fn record_shape<T>(
        &mut self,
        fields: impl ExactSizeIterator<Item = (&'a str, T)> + Clone,
        open: impl Fn(T) -> bool,
        mut field_type: impl FnMut(&mut Self, T) -> Option<Type>,
    ) -> Option<Type> {
        let known = self.constructors.iter().find(|c| {
            self.shapes.contains(&c.ty)
                && c.names.len() == fields.len()
                && fields.clone().all(|(name, _)| c.names.contains(&name))
        });
        if let Some(c) = known {
            let (ty, names, schemas) = (c.ty, c.names.clone(), c.fields.to_vec());
            let mut args = vec![None; self.parameters(ty)];
            for (name, field) in fields {
                let i = names.iter().position(|&n| n == name)?;
                let actual = field_type(self, field)?;
                let schema = if schemas[i] >= SCHEMA {
                    self.schema_type(schemas[i])
                } else {
                    Type::Data(schemas[i].try_into().ok()?)
                };
                self.bind((&self.signatures, schema), actual, &mut args)
                    .then_some(())?;
            }
            return self.apply(ty, &args.into_iter().collect::<Option<Vec<_>>>()?);
        }
        fields.clone().any(|(_, field)| open(field)).then_some(())?;
        let args = fields.clone().map(|(_, field)| field_type(self, field));
        let args = args.collect::<Option<Vec<_>>>()?;
        let ty = self.layout(vec![("", U64)], true)?;
        self.generics.push((ty, fields.len()));
        let schemas = (0..fields.len()).map(|i| {
            self.signatures
                .push(Type::Variable(i.try_into().ok()?, false));
            Some(SCHEMA | narrow(self.signatures.len() - 1))
        });
        let schemas = schemas.collect::<Option<_>>()?;
        self.add_shape(ty, fields.map(|f| f.0).collect(), schemas);
        self.apply(ty, &args)
    }

    pub(super) fn atom(
        &mut self,
        tree: &Tree,
        id: TypeId,
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        if let Some(t) = self.open_record(tree, id, vars) {
            return Some(t);
        }
        let noted = self.fields.len();
        if let Some(fields) = self.record_fields(tree, id) {
            if fields.is_empty() {
                return Some(Type::Data(TUPLES.try_into().ok()?));
            }
            let ty = self.layout(fields, false)?;
            self.own_fields(noted, ty);
            return Some(Type::Data(ty.try_into().ok()?));
        }
        let Some((name, arguments)) = named(self.source, tree[id]) else {
            return self.unnamed(tree, id, vars);
        };
        if let [item] = tree[arguments]
            && name == ty::LIST
        {
            return self.atom(tree, item, vars).and_then(|t| self.list_type(t));
        }
        if name == ty::RESULT {
            return self.result(tree, &tree[arguments], vars);
        }
        if !arguments.is_empty() {
            return self.generic(name, &tree[arguments], |file, &id| {
                file.atom(tree, id, vars)
            });
        }
        if name.starts_with(char::is_lowercase) {
            let i = vars.iter().position(|&v| v == name).unwrap_or_else(|| {
                vars.push(name);
                vars.len() - 1
            });
            return Some(Type::Variable(i.try_into().ok()?, false));
        }
        if let Some(t) = self.alias(name).or_else(|| self.standalone(tree, id)) {
            return Some(t);
        }
        self.read_ahead(name)?;
        self.alias(name).or_else(|| self.standalone(tree, id))
    }

    /// A tuple, a hole, a set or `{x: Nat, *}`, whose other fields each use decides.
    fn unnamed(&mut self, tree: &Tree, id: TypeId, vars: &mut Vec<&'a str>) -> Option<Type> {
        match tree[id] {
            ast::Type::Tuple { members, .. } => {
                self.application(tuple(members.len())?, &tree[members], |file, &id| {
                    file.atom(tree, id, vars)
                })
            }
            ast::Type::Hole { .. }
            | ast::Type::Record { open: true, .. }
            | ast::Type::Variants { open: true, .. } => {
                self.holes += usize::from(matches!(tree[id], ast::Type::Hole { .. }));
                vars.push("_");
                Some(Type::Variable((vars.len() - 1).try_into().ok()?, false))
            }
            ast::Type::Variants {
                constructors,
                open: false,
                ..
            } if constructors.is_empty() => Some(Type::Never),
            _ => {
                let set = self.declared_set(tree, id, vars);
                set.or_else(|| self.standalone(tree, id))
            }
        }
    }

    #[inline]
    fn alias(&self, name: &str) -> Option<Type> {
        if let Some(t) = self.synonyms.iter().find(|a| a.0 == name) {
            return Some(t.1);
        }
        if self.prelude.host == Some(name) {
            return Some(Type::Data(HOST.try_into().ok()?));
        }
        let ty = self.scalar(name)?;
        (self.parameters(ty) == 0).then_some(())?;
        Some(Type::Data(ty.try_into().ok()?))
    }

    /// The type of a set of errors that isn't in a result.
    fn standalone(&mut self, tree: &Tree, id: TypeId) -> Option<Type> {
        let set = self.error_set(tree, id)?;
        if let Some(t) = self.set_type(tree, id) {
            return Some(t);
        }
        Some(Type::Data(self.plain_set(set)?.try_into().ok()?))
    }

    fn result(&mut self, tree: &Tree, args: &[TypeId], vars: &mut Vec<&'a str>) -> Option<Type> {
        let (value, error) = self.outcome(tree, args)?;
        let value = self.atom(tree, value, vars)?;
        let Some(id) = error else {
            return self.result_type(value);
        };
        let error = self.atom(tree, id, vars)?;
        self.outcome_type(value, error)
    }

    /// The type of a result. Each use decides whether an error whose type is a
    /// variable only has a name.
    fn outcome_type(&mut self, value: Type, error: Type) -> Option<Type> {
        if matches!(error, Type::Variable(_, false)) {
            return self.apply(RESULT, &[value, error]);
        }
        let halves = [self.result_type(value)?, self.result_type(error)?];
        self.apply(PAIR, &halves)
    }

    /// A written type and an inferred one use the same substitutions and layouts.
    fn generic<'t, T>(
        &mut self,
        name: &str,
        args: &'t [T],
        mut read: impl FnMut(&mut Self, &'t T) -> Option<Type>,
    ) -> Option<Type> {
        if let Some(&(_, count, t)) = self.templates.iter().find(|a| a.0 == name) {
            (args.len() == count).then_some(())?;
            let args = args
                .iter()
                .map(|t| read(self, t))
                .collect::<Option<Vec<_>>>()?;
            return self.substitute(t, &args);
        }
        let ty = self.scalar(name)?;
        (args.len() == self.parameters(ty)).then_some(())?;
        self.application(ty, args, read)
    }

    fn application<'t, T>(
        &mut self,
        ty: Ty,
        args: &'t [T],
        read: impl FnMut(&mut Self, &'t T) -> Option<Type>,
    ) -> Option<Type> {
        let start = narrow(self.signatures.len());
        self.signatures.push(Type::Data(ty.try_into().ok()?));
        self.atoms(args, None, read)?;
        Some(Type::Applied(start, args.len().try_into().ok()?))
    }

    /// A type with these arguments in place of its variables.
    pub(super) fn substitute(&mut self, t: Type, args: &[Type]) -> Option<Type> {
        match t {
            Type::Variable(i, false) => args.get(usize::from(i)).copied(),
            Type::Variable(i, true) => self.list_type(*args.get(usize::from(i))?),
            Type::List(at) => {
                let item = self.signatures[wide(at)];
                let inner = self.substitute(item, args)?;
                if inner == item {
                    Some(t)
                } else {
                    self.list_type(inner)
                }
            }
            Type::Applied(start, n) => self.substitute_applied(start, n, args),
            _ => Some(t),
        }
    }

    fn substitute_applied(&mut self, start: u32, n: u16, args: &[Type]) -> Option<Type> {
        let mut at = start;
        for i in 1..=usize::from(n) {
            let param = self.signatures[wide(start) + i];
            let value = self.substitute(param, args)?;
            if param == value {
                continue;
            }
            // Only the first changed argument needs a new application.
            if at == start {
                at = narrow(self.signatures.len());
                self.signatures
                    .extend_from_within(wide(start)..=wide(start) + usize::from(n));
            }
            self.signatures[wide(at) + i] = value;
        }
        let first = wide(at);
        if at != start && self.signatures[first] == Type::Data(RESULT.try_into().ok()?) {
            let value = self.signatures[first + 1];
            return match n {
                1 => self.result_type(value),
                _ => self.outcome_type(value, self.signatures[first + 2]),
            };
        }
        Some(Type::Applied(at, n))
    }

    fn atoms<'t, T>(
        &mut self,
        args: &'t [T],
        result: Option<&'t T>,
        mut read: impl FnMut(&mut Self, &'t T) -> Option<Type>,
    ) -> Option<u32> {
        let at = self.signatures.len();
        self.signatures.resize(
            at + args.len() + usize::from(result.is_some()),
            Type::Data(0),
        );
        for (i, arg) in args.iter().chain(result).enumerate() {
            self.signatures[at + i] = read(self, arg)?;
        }
        at.try_into().ok()
    }

    /// Copy a type and those inside it, for a file that imports it.
    pub(super) fn copy(&self, t: Type, to: &mut Vec<Type>) -> Type {
        let at = narrow(to.len());
        let (start, count, ty) = match t {
            Type::List(i) => (i, 1, Type::List(at)),
            Type::Applied(i, n) => (i, usize::from(n) + 1, Type::Applied(at, n)),
            _ => return t,
        };
        to.extend_from_slice(&self.signatures[wide(start)..][..count]);
        for i in wide(at)..to.len() {
            to[i] = self.copy(to[i], to);
        }
        ty
    }

    /// The type of a constructor's field.
    pub(super) fn schema(
        &mut self,
        tree: &Tree,
        id: TypeId,
        params: ast::Run<ast::Name>,
    ) -> Option<Ty> {
        let mut vars: Vec<_> = tree[params].iter().map(|p| p.text(self.source)).collect();
        let declared = vars.len();
        let t = self.atom(tree, id, &mut vars)?;
        (vars.len() == declared).then_some(())?;
        Some(self.field_type(t))
    }

    fn field_type(&mut self, t: Type) -> Ty {
        if let Type::Data(t) = t {
            return t.into();
        }
        self.signatures.push(t);
        SCHEMA | narrow(self.signatures.len() - 1)
    }

    /// Whether two fields have the same type, such as `Map(Str, Nat)`.
    pub(super) fn same_schema(&self, a: Ty, b: Ty) -> bool {
        a >= SCHEMA
            && b >= SCHEMA
            && self.same_type((&self.signatures, self.schema_type(a)), self.schema_type(b))
    }

    /// Whether a type, whose parts are in `types`, is like one of this file.
    pub(super) fn same_type(&self, (types, a): (&[Type], Type), b: Type) -> bool {
        let same =
            |a: u32, b: u32| self.same_type((types, types[wide(a)]), self.signatures[wide(b)]);
        match (a, b) {
            (Type::Applied(a, n), Type::Applied(b, m)) => {
                n == m && (0..=u32::from(n)).all(|i| same(a + i, b + i))
            }
            (Type::List(a), Type::List(b)) => same(a, b),
            _ => a == b,
        }
    }

    /// Whether type `a`, which is in `types`, is `b` for some arguments of its
    /// variables, and what those are.
    pub(super) fn bind(
        &self,
        (types, a): (&[Type], Type),
        b: Type,
        args: &mut [Option<Type>],
    ) -> bool {
        let data = |t: Ty| Some(Type::Data(t.try_into().ok()?));
        let item = |t: u16| crate::check::item(t.into()).and_then(data);
        let mut inner =
            |a: u32, b: u32| self.bind((types, types[wide(a)]), self.signatures[wide(b)], args);
        match (a, b) {
            (Type::Applied(a, n), Type::Applied(b, m)) => {
                n == m && (0..=u32::from(n)).all(|i| inner(a + i, b + i))
            }
            (Type::List(a), Type::List(b)) => inner(a, b),
            (Type::List(a), Type::Data(t)) => {
                item(t).is_some_and(|t| self.bind((types, types[wide(a)]), t, args))
            }
            (Type::Applied(a, 1), Type::Data(t)) if applied(types, a, 1).0 == RESULT => {
                crate::check::payload(t.into())
                    .and_then(data)
                    .is_some_and(|t| self.bind((types, types[wide(a + 1)]), t, args))
            }
            (Type::Variable(i, listed), _) => {
                let item = match b {
                    _ if !listed => b,
                    Type::List(b) => self.signatures[wide(b)],
                    Type::Data(t) if let Some(t) = item(t) => t,
                    Type::Variable(b, true) => Type::Variable(b, false),
                    _ => return false,
                };
                let Some(arg) = args.get_mut(usize::from(i)) else {
                    return false;
                };
                arg.is_none_or(|a| self.same_type((&self.signatures, a), item)) && {
                    *arg = Some(item);
                    true
                }
            }
            _ => a == b,
        }
    }

    pub(crate) fn schema_type(&self, t: Ty) -> Type {
        self.signatures[wide(t & !SCHEMA)]
    }

    /// What a list needs to know about a field of the type `owner` to hold it beside
    /// others. A value that can be in itself keeps a pointer, because a function
    /// that follows one usually needs the whole value.
    pub(crate) fn word(&self, field: Ty, owner: Ty) -> Option<Word> {
        let argument = |n: u16| u8::try_from(n).ok();
        let t = if field < SCHEMA {
            Type::Data(field.try_into().ok()?)
        } else {
            self.schema_type(field)
        };
        match t {
            Type::Data(t) => Word::of(t.into()).filter(|_| Ty::from(t) != owner),
            Type::Variable(i, false) => Some(Word::Argument(argument(i)?)),
            Type::Applied(start, n) => match applied(&self.signatures, start, n) {
                (t, _) if t == owner => None,
                (RESULT, &[Type::Data(t)]) => Word::outcome(t.into()),
                (RESULT, &[Type::Variable(i, false)]) => Some(Word::Outcome(argument(i)?)),
                (RESULT, &[_, _]) => None,
                _ => Some(Word::Record(field)),
            },
            Type::Record(..) => Some(Word::Record(field)),
            Type::Variable(..) | Type::List(_) => Some(Word::Pointer),
            Type::Callback(..) | Type::Never => None,
        }
    }

    /// The type of a field, or what it is a result of.
    pub(crate) fn held(&self, field: Ty) -> Option<Ty> {
        let mut t = if field < SCHEMA {
            return Some(field);
        } else {
            self.schema_type(field)
        };
        while let Type::Applied(start, n) = t {
            match applied(&self.signatures, start, n) {
                (RESULT, args) => t = args[0],
                (t, _) => return Some(t),
            }
        }
        match t {
            Type::Data(t) => Some(t.into()),
            _ => None,
        }
    }

    /// The types that signatures and constructors refer to.
    pub(crate) fn all_types(&self) -> Signature<'_> {
        Signature {
            args: &[],
            result: Type::Data(0),
            types: &self.signatures,
            required: &self.required,
        }
    }

    /// The types of the value and the error in a result. The error is missing if
    /// it only has a name. The result is then the value or a negative number.
    /// Otherwise it is a tuple of two such results, one of which is -1.
    fn outcome(&mut self, tree: &Tree, args: &[TypeId]) -> Option<(TypeId, Option<TypeId>)> {
        let &[value, errors] = args else {
            return None;
        };
        let set = self.error_set(tree, errors);
        let names =
            set.is_some_and(|set| self.set_type(tree, errors).is_none() && !self.stored_set(set));
        self.error_values |= !names;
        Some((value, (!names).then_some(errors)))
    }

    /// A field like `C([Early, Late])` holds a tag as a value. A result
    /// can carry that field directly, even when neither tag takes arguments.
    fn stored_set(&self, set: u32) -> bool {
        self.union
            && self.fields.iter().any(|f| {
                let tags = &self.error_sets[wide(f.set)];
                let errors = &self.error_sets[wide(set)];
                f.value && !tags.is_empty() && tags.iter().all(|tag| errors.contains(tag))
            })
    }

    /// The type of a set of errors, or of an alias of one, if some have fields.
    fn set_type(&mut self, tree: &Tree, id: TypeId) -> Option<Type> {
        match named(self.source, tree[id]) {
            Some((name, _)) => self.alias(name),
            None => Some(Type::Data(self.union(tree, id)?.try_into().ok()?)),
        }
    }

    fn error_set(&mut self, tree: &Tree, id: TypeId) -> Option<u32> {
        self.fallible = true;
        let name = named(self.source, tree[id]).map(|n| n.0);
        let known = self.errors.iter().find(|e| name == Some(e.0));
        known.map(|e| e.1).or_else(|| self.add_errors(tree, id))
    }

    /// The errors of a result, or of the only one directly in a tuple or list.
    fn errors_in(&mut self, tree: &Tree, id: TypeId, nested: bool) -> Option<u32> {
        let (name, args) = match tree[id] {
            ast::Type::Tuple { members, .. } => {
                // A parameter or an alias can also be a result.
                let hidden = |name: &str| {
                    name.starts_with(char::is_lowercase)
                        || self.templates.iter().any(|t| t.0 == name)
                        || self.synonyms.iter().any(|t| t.0 == name)
                };
                let result = |t: &&_| {
                    named(self.source, tree[**t]).is_some_and(|n| n.0 == ty::RESULT || hidden(n.0))
                };
                let mut results = tree[members].iter().filter(result);
                let (&first, None) = (results.next()?, results.next()) else {
                    return None;
                };
                return self.errors_in(tree, first, true);
            }
            ast::Type::Variants { .. } if !nested => return self.error_set(tree, id),
            ast::Type::Named {
                name, arguments, ..
            } => (name, &tree[arguments]),
            _ => return None,
        };
        match args {
            [] if !nested && !self.errors.is_empty() => self.error_set(tree, id),
            &[_, errors] if name.text(self.source) == ty::RESULT => self.error_set(tree, errors),
            &[item] if !nested && name.text(self.source) == ty::LIST => self
                .error_set(tree, item)
                .or_else(|| self.errors_in(tree, item, true)),
            _ => None,
        }
    }

    /// Take the names of a set of errors, such as `[Missing, Malformed(Nat)]`.
    pub(super) fn add_errors(&mut self, tree: &Tree, id: TypeId) -> Option<u32> {
        let ast::Type::Variants {
            constructors,
            open: false,
            ..
        } = tree[id]
        else {
            return None;
        };
        let mut set = Vec::with_capacity(constructors.len());
        for error in &tree[constructors] {
            let fields = &tree[error.fields];
            let name = self.error_name(tree, error.name.text(self.source), fields);
            set.push((name, fields.len()));
        }
        Some(self.store_set(set))
    }

    fn store_set(&mut self, set: Vec<(&'a str, usize)>) -> u32 {
        if self.error_sets.last() != Some(&set) {
            self.error_sets.push(set);
        }
        narrow(self.error_sets.len() - 1)
    }

    /// What an error with these fields is called, which can differ from what the source
    /// writes if another error has the same name.
    pub(super) fn error_name(&mut self, tree: &Tree, name: &'a str, fields: &[TypeId]) -> &'a str {
        self.choose_error(name, fields.is_empty(), |file| {
            fields
                .iter()
                .map(|&t| file.schema(tree, t, ast::Run::default()))
                .collect()
        })
    }

    fn choose_error(
        &mut self,
        label: &'a str,
        empty: bool,
        fields: impl FnOnce(&mut Self) -> Option<Vec<Ty>>,
    ) -> &'a str {
        let name = super::written_name(label);
        let own = self.constructors.iter().filter(|c| c.ty == ERRORS);
        let own = own.map(|c| (c.name, c.fields.len()));
        let earlier = self.prelude.tags.all.iter().map(|t| (t.0, t.1.len()));
        let mut same = own.chain(earlier).filter(|t| is_written(t.0, name));
        if empty && let Some((known, _)) = same.clone().find(|t| t.1 == 0) {
            return known;
        }
        let (unseen, plain) = (same.next().is_none(), self.is_plain(name));
        if if empty {
            unseen || plain
        } else {
            unseen && !plain
        } {
            return name;
        }
        fields(self).map_or(name, |fields| self.shared_error(label, fields))
    }

    /// Note the errors of a field that is a `Result` or a set of them.
    pub(super) fn field_errors(&mut self, tree: &Tree, id: TypeId, (name, i): (&'a str, u32)) {
        let (tags, value) = match named(self.source, tree[id]).map(|(n, a)| (n, &tree[a])) {
            Some((ty::RESULT, &[_, errors])) => (errors, false),
            Some((name, [])) if self.errors.iter().any(|e| e.0 == name) => (id, true),
            None => (id, true),
            _ => return,
        };
        let set = self.error_set(tree, tags);
        self.fields.extend(set.map(|set| FieldErrors {
            owner: 0,
            place: (name, i),
            value,
            set,
        }));
    }

    /// The layout records errors directly in a result. A set deeper in the
    /// type still needs inference to check the methods of its payloads.
    fn signature_errors(&mut self, tree: &Tree, id: TypeId, at: usize, def: &mut Def) {
        def.patterns |= u8::from(self.fallible) * super::NESTED_SET;
        if !self.fallible && self.errors.is_empty() {
            return;
        }
        let set = self.errors_in(tree, id, false);
        self.outcomes.extend(set.map(|set| (narrow(at), set)));
        if let ast::Type::Named { arguments, .. } = tree[id]
            && let &[value, _] = &tree[arguments]
            && match named(self.source, tree[value]) {
                Some((name, _)) => self.errors.iter().any(|e| e.0 == name),
                None => matches!(tree[value], ast::Type::Variants { .. }),
            }
        {
            let set = self.error_set(tree, value);
            self.values.extend(set.map(|set| (narrow(at), set)));
        }
    }

    // Count a shared part once for each use. Stop before building the expanded type.
    pub(super) fn parts(&self, t: Type) -> impl Iterator<Item = Type> {
        let mut pending = Vec::new();
        let mut root = Some(t);
        std::iter::from_fn(move || {
            let t = root.take().or_else(|| pending.pop())?;
            match t {
                Type::Applied(at, n) => {
                    pending.extend_from_slice(applied(&self.signatures, at, n).1);
                }
                Type::List(at) => pending.push(self.signatures[wide(at)]),
                _ => (),
            }
            Some(t)
        })
        .take(LIMIT + 1)
    }

    pub(super) fn grows(&self, ty: Ty, first: usize) -> bool {
        let fields = self.constructors[first..]
            .iter()
            .flat_map(|c| c.fields.iter());
        fields.filter(|&&t| t & SCHEMA != 0).any(|&field| {
            self.parts(self.schema_type(field)).any(|part| {
                let Type::Applied(at, n) = part else {
                    return false;
                };
                let (owner, args) = applied(&self.signatures, at, n);
                owner == ty
                    && args.iter().enumerate().any(|(i, &arg)| {
                        !matches!(arg, Type::Variable(_, false))
                            && self
                                .parts(arg)
                                .any(|t| matches!(t, Type::Variable(j, _) if usize::from(j) == i))
                    })
            })
        })
    }

    pub(super) fn constraint_alias(
        &mut self,
        tree: &Tree,
        a: ast::ConstraintAliasDecl,
    ) -> Result<(), Diagnostic> {
        // Applications on different variables expand independently. Two aliases
        // on the same variable can share bounds. Count the larger one.
        let mut costs = rustc_hash::FxHashMap::default();
        for &c in &tree[a.constraints] {
            self.check_bound(tree, c)?;
            if let ast::Constraint::Alias { name, .. } = c
                && name.text(self.source) == a.name.text(self.source)
            {
                return Err(self.at(name.0, "recursive set of bounds"));
            }
            if let ast::Constraint::Alias {
                name, arguments, ..
            } = c
                && let [arg] = tree[arguments]
                && let Some((var, _)) = named(self.source, tree[arg])
                && var.starts_with(char::is_lowercase)
                && let Some((_, _, count)) = self
                    .constraints
                    .iter()
                    .find(|c| c.0 == name.text(self.source))
            {
                let prev = costs.entry(var).or_insert(0);
                *prev = (*prev).max(*count);
            }
        }
        let count = 1 + costs.values().sum::<usize>();
        if count > LIMIT {
            return Err(self.at(a.span, "set of bounds expands to more than 10000 others"));
        }
        let names = tree[a.parameters]
            .iter()
            .map(|n| n.text(self.source))
            .collect();
        let alias = self.requirements(tree, &tree[a.constraints], names, None);
        self.constraints
            .push((a.name.text(self.source), alias.members, count));
        Ok(())
    }

    fn alias_bounds(&self, name: &str) -> &[Bound<'a>] {
        if let Some((_, b, _)) = self.constraints.iter().find(|a| a.0 == name) {
            return b;
        }
        crate::standard::BOUNDS
            .iter()
            .find(|a| a.0 == name)
            .map_or(&[], |a| a.1)
    }

    /// Expand local aliases as the index reads the signature.
    fn requirements(
        &mut self,
        tree: &Tree,
        constraints: &[ast::Constraint],
        names: Vec<&'a str>,
        sig: Option<ast::SignatureDecl>,
    ) -> Bounds<'a> {
        use ast::Constraint::{Alias, Member};
        let mut found = Bounds {
            names,
            members: Vec::new(),
            grows: false,
            open: 0,
        };
        for &bound in constraints {
            match bound {
                Member {
                    variable,
                    member,
                    ty,
                    ..
                } => {
                    self.require_method(tree, &mut found, sig, variable, member, ty);
                }
                Alias {
                    name, arguments, ..
                } => {
                    let bounds = self.alias_bounds(name.text(self.source)).to_vec();
                    let args = &tree[arguments];
                    let types = args.iter().map(|&t| self.atom(tree, t, &mut found.names));
                    let types = types.collect::<Option<Vec<_>>>().unwrap_or_default();
                    for b in bounds {
                        if let Some(&id) = args.get(b.variable)
                            && let Some((var, _)) = named(self.source, tree[id])
                        {
                            let result = b.result.and_then(|t| self.substitute(t, &types));
                            found.add(var, (b.name, b.arity), result);
                        }
                    }
                }
            }
        }
        found
    }

    fn require_method(
        &mut self,
        tree: &Tree,
        found: &mut Bounds<'a>,
        sig: Option<ast::SignatureDecl>,
        variable: ast::Name,
        member: ast::Name,
        ty: ast::SignatureType,
    ) {
        let var = variable.text(self.source);
        let fixed = found.names.len();
        // The result can name another variable.
        let result = self.atom(tree, ty.result, &mut found.names);
        let name = member.text(self.source);
        found.add(var, (name, ty.parameters.len()), result);
        let Some(sig) = sig else { return };
        if found.names.len() > fixed {
            found.open = open_result(tree, self.source, ty).unwrap_or_default();
        }
        // A self-bound can wrap its own receiver in the same type at each step.
        let args = &tree[sig.ty.parameters];
        if sig.name.text(self.source) == name
            && let Some(&first) = args.first()
            && let Some((owner, _)) = named(self.source, tree[first])
        {
            let same = |t| named(self.source, tree[t]).is_some_and(|v| v.0 == var);
            found.grows = args.iter().zip(&tree[ty.parameters]).any(|(&old, &new)| {
                same(old)
                    && named(self.source, tree[new]).is_some_and(|(ty, args)| {
                        ty == owner && tree[args].iter().copied().any(same)
                    })
            });
        }
    }

    fn callback_type(
        &mut self,
        tree: &Tree,
        params: &[TypeId],
        (result, arrow): (TypeId, ast::Arrow),
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        let at = self.atoms(params, Some(&result), |file, &id| file.atom(tree, id, vars))?;
        let count = u16::try_from(params.len()).ok()?;
        Some(Type::Callback(
            at,
            count | (u16::from(arrow == ast::Arrow::Effect) * EFFECT),
        ))
    }

    fn required_fields(
        &mut self,
        tree: &Tree,
        fields: &[ast::TypeField],
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        let first = narrow(self.required.len());
        for field in fields {
            let ty = self.atom(tree, field.ty, vars)?;
            self.required.push((field.name.text(self.source), ty));
        }
        Some(Type::Record(first, fields.len().try_into().ok()?))
    }

    pub(super) fn types(
        &mut self,
        batch: &mut super::Batch<'a, '_>,
        sig: ast::SignatureDecl,
        def: &mut Def,
    ) -> Option<u32> {
        let (start, tree) = (self.signatures.len(), batch.tree);
        let args = &tree[sig.ty.parameters];
        self.signatures
            .resize(start + args.len() + 1, Type::Data(0));
        let (vars, mut given) = (&mut batch.vars, 0);
        vars.clear();
        for (i, &id) in args.iter().chain([&sig.ty.result]).enumerate() {
            let returns = i == args.len();
            let id = super::named_function(tree, &batch.functions, self.source, id);
            self.fallible = false;
            self.signatures[start + i] = match tree[id] {
                ast::Type::Record {
                    fields, open: true, ..
                } if !returns => self.required_fields(tree, &tree[fields], vars)?,
                ref t if returns && ends(t) => Type::Never,
                ast::Type::Function {
                    parameters,
                    result,
                    arrow,
                    ..
                } if !returns => {
                    self.callback_type(tree, &tree[parameters], (result, arrow), vars)?
                }
                _ => self.atom(tree, id, vars)?,
            };
            self.signature_errors(tree, id, start + i, def);
            given = if returns { given } else { vars.len() };
        }
        let types = &self.signatures[start..=start + args.len()];
        let open = vars.len() > given || vars.contains(&"_");
        def.patterns |= u8::from(open) * super::OPEN;
        mark(def, !vars.is_empty(), types);
        let start = (start + 1).try_into().ok()?;
        if !sig.constraints.is_empty() {
            self.add_bounds(start, batch, sig);
            def.patterns |= super::OPEN;
        }
        Some(start)
    }

    fn add_bounds(
        &mut self,
        start: u32,
        batch: &mut super::Batch<'a, '_>,
        sig: ast::SignatureDecl,
    ) {
        let constraints = &batch.tree[sig.constraints];
        let direct = (constraints.len() == 1).then_some(sig);
        let bounds = self.requirements(
            batch.tree,
            constraints,
            std::mem::take(&mut batch.vars),
            direct,
        );
        self.bounded.push((start, bounds));
    }
}
