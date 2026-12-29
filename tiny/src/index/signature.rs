//! Parameter types and the result occupy consecutive slots in the file.
use super::{Def, Diagnostic, Index, SCHEMA};

use crate::check::{
    BOOL, END_LIST, F64, INT, NAT, RECORD, RESULT, TEXT, TUPLES, Ty, U8, U16, U32, U64, tuple,
};
use crate::{ssa::narrow, standard::ty, wide};
use faun_syntax::{
    ast,
    ast::{Tree, TypeId},
    lex::Kind,
};

use crate::clauses::{named, open_result};

pub(super) const LIMIT: usize = 10_000;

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
    pub(crate) result: Type,
}

impl<'a> Bounds<'a> {
    fn add(&mut self, var: &str, name: &'a str, arity: usize, result: Type) {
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
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Type {
    Data(u16),
    Record, // a record parameter with more fields
    Pair(u16, u16),
    Tuple(u16, u16),
    TryPair(u16, u16),
    Variable(u16, bool), // a or List(a)
    Callback(u32, u16),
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

    pub(crate) fn applied(&self, start: u32, count: u16) -> (Ty, &[Type]) {
        applied(self.types, start, count)
    }

    pub(crate) fn inner(&self, at: u32) -> Type {
        self.types[wide(at)]
    }

    pub(crate) fn traversal(&self, op: crate::standard::Op) -> Option<bool> {
        use crate::standard::Op::{Fold, KeepIf, Map};
        use Type::{Callback, Data, Variable as V};
        let (&Callback(start, n), inputs) = self.args.split_last()? else {
            return Some(false);
        };
        let (params, output) = self.callback(start, n);
        let a = V(0, false);
        let b = V(1, false);
        let list = V(0, true);
        // A more specific signature still needs ordinary call constraints.
        if inputs[0] != list {
            return Some(false);
        }
        match op {
            Map if output == b => (params == [a] && self.result == V(1, true)).then_some(true),
            KeepIf => {
                (params == [a] && output == Data(BOOL.try_into().ok()?) && self.result == list)
                    .then_some(true)
            }
            Fold if inputs[1] == b => {
                (params == [b, a] && output == b && self.result == b).then_some(true)
            }
            _ => Some(false),
        }
    }

    pub(crate) fn callback(&self, start: u32, n: u16) -> (&[Type], Type) {
        let types = &self.types[wide(start)..];
        (&types[..usize::from(n)], types[usize::from(n)])
    }
}

fn applied(types: &[Type], start: u32, count: u16) -> (Ty, &[Type]) {
    let types = &types[wide(start)..][..=usize::from(count)];
    let Type::Data(ty) = types[0] else {
        unreachable!("the first is the generic type");
    };
    (ty.into(), &types[1..])
}

impl<'a> Index<'a> {
    pub(crate) fn signature(&self, d: Def) -> Option<Signature<'_>> {
        let types = self.signatures.get(wide(d.signature.checked_sub(1)?)..)?;
        Some(Signature {
            args: &types[..d.arity()],
            result: types[d.arity()],
            types: &self.signatures,
        })
    }

    /// The type variables of a signature with a `where` clause.
    pub(crate) fn bounded(&self, d: Def) -> Option<&[&'a str]> {
        Some(&self.bounds(d)?.names)
    }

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
            self.signatures.push(Type::Data(ty.try_into().ok()?));
        }
        Some(index)
    }

    pub(super) fn concrete(&mut self, tree: &Tree, id: TypeId) -> Option<u16> {
        match self.atom(tree, id, &mut Vec::new())? {
            Type::Data(t) => Some(t),
            _ => None,
        }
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
                let list = crate::front::loops::list_of(t.into())?;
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

    pub(super) fn atom(
        &mut self,
        tree: &Tree,
        id: TypeId,
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        if let Some(fields) = self.record_fields(tree, id) {
            if fields.is_empty() {
                return Some(Type::Data(TUPLES.try_into().ok()?));
            }
            return Some(Type::Data(self.layout(fields, false)?.try_into().ok()?));
        }
        if let ast::Type::Tuple { members, .. } = tree[id] {
            return self.application(tree, tuple(members.len())?, &tree[members], vars);
        }
        // Each use of a function decides the other fields of `{x: Nat, *}`.
        if let ast::Type::Hole { .. } | ast::Type::Record { open: true, .. } = tree[id] {
            vars.push("_");
            return Some(Type::Variable((vars.len() - 1).try_into().ok()?, false));
        }
        let Some((name, arguments)) = named(self.source, tree[id]) else {
            return self.standalone(tree, id);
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
            return self.generic(tree, name, &tree[arguments], vars);
        }
        if name.starts_with(char::is_lowercase) {
            let i = vars.iter().position(|&v| v == name).unwrap_or_else(|| {
                vars.push(name);
                vars.len() - 1
            });
            return Some(Type::Variable(i.try_into().ok()?, false));
        }
        self.alias(name).or_else(|| self.standalone(tree, id))
    }

    #[inline]
    fn alias(&self, name: &str) -> Option<Type> {
        if let Some(t) = self.synonyms.iter().find(|a| a.0 == name) {
            return Some(t.1);
        }
        let ty = self.scalar(name)?;
        (self.parameters(ty) == 0).then_some(())?;
        Some(Type::Data(ty.try_into().ok()?))
    }

    /// The type of a set of errors that isn't in a result.
    fn standalone(&mut self, tree: &Tree, id: TypeId) -> Option<Type> {
        self.error_set(tree, id)?;
        self.set_type(tree, id)
    }

    fn result(&mut self, tree: &Tree, args: &[TypeId], vars: &mut Vec<&'a str>) -> Option<Type> {
        let (value, error) = self.outcome(tree, args)?;
        let value = self.atom(tree, value, vars)?;
        let value = self.result_type(value)?;
        let Some(error) = error else {
            return Some(value);
        };
        let error = self.atom(tree, error, vars)?;
        let error = self.result_type(error)?;
        self.apply(tuple(2)?, &[value, error])
    }

    fn generic(
        &mut self,
        tree: &Tree,
        name: &str,
        args: &[TypeId],
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        if let Some(&(_, count, t)) = self.templates.iter().find(|a| a.0 == name) {
            (args.len() == count).then_some(())?;
            let args = args
                .iter()
                .map(|&id| self.atom(tree, id, vars))
                .collect::<Option<Vec<_>>>()?;
            return self.substitute(t, &args);
        }
        let ty = self.scalar(name)?;
        (args.len() == self.parameters(ty)).then_some(())?;
        self.application(tree, ty, args, vars)
    }

    fn application(
        &mut self,
        tree: &Tree,
        ty: Ty,
        args: &[TypeId],
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        let start = narrow(self.signatures.len());
        self.signatures.push(Type::Data(ty.try_into().ok()?));
        self.atoms(tree, args, None, vars)?;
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
            Type::Applied(start, n) => {
                let mut at = start;
                for i in 1..=usize::from(n) {
                    let param = self.signatures[wide(start) + i];
                    let value = self.substitute(param, args)?;
                    if param == value {
                        continue;
                    }
                    // Only the first changed argument needs a new application.
                    if at == start {
                        if self.signatures[wide(start)] == Type::Data(RESULT.try_into().ok()?) {
                            return self.result_type(value);
                        }
                        at = narrow(self.signatures.len());
                        self.signatures
                            .extend_from_within(wide(start)..=wide(start) + usize::from(n));
                    }
                    self.signatures[wide(at) + i] = value;
                }
                Some(Type::Applied(at, n))
            }
            _ => Some(t),
        }
    }

    fn atoms(
        &mut self,
        tree: &Tree,
        args: &[TypeId],
        result: Option<TypeId>,
        vars: &mut Vec<&'a str>,
    ) -> Option<u32> {
        let at = self.signatures.len();
        self.signatures.resize(
            at + args.len() + usize::from(result.is_some()),
            Type::Data(0),
        );
        for (i, &id) in args.iter().chain(&result).enumerate() {
            self.signatures[at + i] = self.atom(tree, id, vars)?;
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
        if let Type::Data(t) = t {
            return Some(t.into());
        }
        self.signatures.push(t);
        Some(SCHEMA | narrow(self.signatures.len() - 1))
    }

    pub(crate) fn schema_type(&self, t: Ty) -> Type {
        self.signatures[wide(t & !SCHEMA)]
    }

    /// The types that signatures and constructors refer to.
    pub(crate) fn all_types(&self) -> Signature<'_> {
        Signature {
            args: &[],
            result: Type::Data(0),
            types: &self.signatures,
        }
    }

    /// The types of the value and the error in a result. The error is missing if
    /// it only has a name. The result is then the value or a negative number.
    /// Otherwise it is a tuple of two such results, one of which is -1.
    fn outcome(&mut self, tree: &Tree, args: &[TypeId]) -> Option<(TypeId, Option<TypeId>)> {
        let &[value, errors] = args else {
            return None;
        };
        let name = named(self.source, tree[errors]).map(|n| n.0);
        // A function with a type variable only takes errors that are names.
        let set = self.error_set(tree, errors);
        let names = name.is_some_and(|n| n.starts_with(char::is_lowercase))
            || set.is_some() && self.set_type(tree, errors).is_none();
        self.error_values |= !names;
        Some((value, (!names).then_some(errors)))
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
            &[item] if !nested && name.text(self.source) == ty::LIST => {
                self.errors_in(tree, item, true)
            }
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
        let tags = tree[constructors].iter();
        let set = tags.map(|error| (error.name.text(self.source), error.fields.len()));
        let set = set.collect();
        if self.error_sets.last() != Some(&set) {
            self.error_sets.push(set);
        }
        Some(narrow(self.error_sets.len() - 1))
    }

    // A result with an error value needs no cell. Neither does the result of a
    // function if its value is a pair that starts with a pointer.
    fn try_pair(&mut self, tree: &Tree, id: TypeId, returns: bool) -> Option<Type> {
        let (name, args) = named(self.source, tree[id])?;
        (name == ty::RESULT).then_some(())?;
        let (value, error) = self.outcome(tree, &tree[args])?;
        if error.is_some() {
            let Type::Applied(at, 2) = self.atom(tree, id, &mut vec![])? else {
                return None;
            };
            let (_, types) = applied(&self.signatures, at, 2);
            let &[Type::Data(a), Type::Data(b)] = types else {
                return None;
            };
            return Some(Type::Pair(a, b));
        }
        returns.then_some(())?;
        let ast::Type::Tuple { members, .. } = tree[value] else {
            return None;
        };
        let Type::Pair(a, b) = self.tuple(tree, &tree[members], false)? else {
            return None;
        };
        matches!(Ty::from(a), RECORD..=END_LIST).then_some(Type::TryPair(a, b))
    }

    fn tuple(&mut self, tree: &Tree, fields: &[TypeId], result: bool) -> Option<Type> {
        let &[a, b, ref rest @ ..] = fields else {
            return None;
        };
        let a = self.concrete(tree, a)?;
        let b = self.concrete(tree, b)?;
        if rest.is_empty() {
            return Some(Type::Pair(a, b));
        }
        // Wider tuples use a homogeneous array for the return value.
        (result && a == b).then_some(())?;
        for &field in rest {
            (self.concrete(tree, field)? == a).then_some(())?;
        }
        Some(Type::Tuple(a, fields.len().try_into().ok()?))
    }

    fn record_errors(&mut self, tree: &Tree, id: TypeId, at: usize) {
        let set = self.errors_in(tree, id, false);
        self.outcomes.extend(set.map(|set| (narrow(at), set)));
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
        if self.in_library() {
            return found;
        }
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
                    for b in self.alias_bounds(name.text(self.source)) {
                        if let Some(&id) = tree[arguments].get(b.variable)
                            && let Some((var, _)) = named(self.source, tree[id])
                        {
                            let result = match b.result {
                                t @ Type::Data(_) => t,
                                _ => Type::Data(0),
                            };
                            found.add(var, b.name, b.arity, result);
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
        let result = self
            .atom(tree, ty.result, &mut found.names)
            .unwrap_or(Type::Data(0));
        let name = member.text(self.source);
        found.add(var, name, ty.parameters.len(), result);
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
        result: TypeId,
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        let at = self.atoms(tree, params, Some(result), vars)?;
        Some(Type::Callback(at, params.len().try_into().ok()?))
    }

    fn parameters_for<'b>(
        &self,
        tree: &'b Tree,
        sig: ast::SignatureDecl,
        def: &mut Def,
    ) -> Option<&'b [TypeId]> {
        let mut args = &tree[sig.ty.parameters];
        // A terminal effect takes the host by name and returns the exit code.
        if sig.ty.arrow() == ast::Arrow::Effect {
            let (&host, rest) = args.split_first()?;
            let (name, params) = named(self.source, tree[host])?;
            (params.is_empty() && self.prelude.host == Some(name)).then_some(())?;
            let ast::Type::Variants {
                constructors,
                open: false,
                ..
            } = tree[sig.ty.result]
            else {
                return None;
            };
            (constructors.is_empty() && sig.constraints.is_empty()).then_some(())?;
            args = rest;
            def.arity = args.len().try_into().ok()?;
        }
        Some(args)
    }

    pub(super) fn types(
        &mut self,
        batch: &mut super::Batch<'a, '_>,
        sig: ast::SignatureDecl,
        def: &mut Def,
    ) -> Option<u32> {
        let start = self.signatures.len();
        let tree = batch.tree;
        let args = self.parameters_for(tree, sig, def)?;
        let terminal = sig.ty.arrow() == ast::Arrow::Effect;
        self.signatures
            .resize(start + args.len() + 1, Type::Data(0));
        let vars = &mut batch.vars;
        vars.clear();
        for (i, &id) in args.iter().chain([&sig.ty.result]).enumerate() {
            let returns = i == args.len();
            self.fallible = !self.errors.is_empty();
            self.signatures[start + i] = match tree[id] {
                ast::Type::Record { open: true, .. } if !returns => Type::Record,
                _ if returns && terminal => Type::Data(U8.try_into().ok()?),
                ast::Type::Named { .. } if let Some(t) = self.try_pair(tree, id, returns) => t,
                ast::Type::Tuple { members, .. }
                    if let Some(t) = self.tuple(tree, &tree[members], returns) =>
                {
                    t
                }
                ast::Type::Function {
                    parameters,
                    result,
                    arrow: ast::Arrow::Pure,
                    ..
                } if !returns => self.callback_type(tree, &tree[parameters], result, vars)?,
                _ => self.atom(tree, id, vars)?,
            };
            if self.fallible {
                self.record_errors(tree, id, start + i);
            }
        }
        (!terminal || vars.is_empty()).then_some(())?;
        self.mark_signature(def, vars, terminal);
        let start = (start + 1).try_into().ok()?;
        if !sig.constraints.is_empty() {
            self.add_bounds(start, batch, sig);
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

    fn mark_signature(&self, def: &mut Def, vars: &[&str], terminal: bool) {
        // A hole alone tells us nothing about the operations its caller allows.
        def.patterns |= u8::from(!vars.is_empty()) * super::GENERIC;
        let known = vars.is_empty() || vars.iter().any(|&n| n != "_");
        def.patterns |= u8::from(known && !terminal && !self.in_library()) * super::CHECK;
    }
}
