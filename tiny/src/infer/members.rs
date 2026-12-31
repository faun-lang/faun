//! Names, fields and methods, and what must wait until a type is known.
use super::terms::{GENERIC, Head, Kind, T, Term};
use super::written::ORDER;
use super::{Declared, Infer, Known, Named, Origin, Scheme};
use crate::{
    check::{Ty, U8, U16, U32, U64},
    index::literal::number,
    standard::{self, ty},
    wide,
};
use faun_syntax::ast::{ExprId, ExprKind, Run};
use rustc_hash::FxHashMap;

/// Something to check once a type is known.
#[derive(Clone, Copy, Debug)]
pub(super) enum Constraint<'a> {
    /// The type `owner` has a function or a value `name` of type `ty`.
    Member { owner: T, name: &'a str, ty: T },
    /// `of.name` has type `ty`.
    Field { of: T, name: &'a str, ty: T },
    /// `result` is a record with the fields of `base`, which can have a name.
    Copy { base: T, result: T },
    /// `Malformed` as an argument is a tag, or a function that makes one.
    Tag { name: &'a str, ty: T },
}

impl Constraint<'_> {
    pub(super) const fn types(self) -> [T; 2] {
        match self {
            Self::Member {
                owner: a, ty: b, ..
            }
            | Self::Field { of: a, ty: b, .. }
            | Self::Copy { base: a, result: b } => [a, b],
            Self::Tag { ty, .. } => [ty, ty],
        }
    }

    fn map(self, mut f: impl FnMut(T) -> T) -> Self {
        match self {
            Self::Member { owner, name, ty } => Self::Member {
                owner: f(owner),
                name,
                ty: f(ty),
            },
            Self::Field { of, name, ty } => Self::Field {
                of: f(of),
                name,
                ty: f(ty),
            },
            Self::Copy { base, result } => Self::Copy {
                base: f(base),
                result: f(result),
            },
            Self::Tag { name, ty } => Self::Tag { name, ty: f(ty) },
        }
    }
}

/// How many uses of definitions can need each other before inference gives up.
const DEEPEST: u32 = 40;

pub(super) fn word(name: &str) -> Option<Ty> {
    Some(match name {
        ty::U8 => U8,
        ty::U16 => U16,
        ty::U32 => U32,
        ty::U64 => U64,
        _ => return None,
    })
}

pub(super) const INTEGERS: [&str; 6] = [ty::NAT, ty::INT, ty::U8, ty::U16, ty::U32, ty::U64];

impl<'a> Infer<'a> {
    /// Check that each number fits its type, such as `U8`.
    pub(super) fn check_numbers(&mut self) {
        for (id, t) in std::mem::take(&mut self.body.numbers) {
            if let Term::Apply(Head::Named(ty), _) = self.terms.get(t)
                && let Some(word) = word(self.types[wide(ty)].name)
                && let Err(message) = number(self.body.source, self.body.tree, id, word)
            {
                self.body.at = self.body.tree[id].span;
                self.fail(message);
            }
        }
    }

    /// The type of a name in an expression.
    pub(super) fn name(&mut self, name: &'a str) -> T {
        let local = self.body.locals.iter().rev().find(|l| l.0 == name);
        if let Some(local) = local {
            return local.1;
        }
        if name.starts_with(char::is_uppercase) {
            return if let Some((ty, fields)) = self.constructor(None, name) {
                self.made(ty, fields)
            } else {
                self.tag(name, &[])
            };
        }
        let owner = self.body.owner;
        let own = owner.and_then(|o| self.types[wide(o)].methods.get(name));
        let known = own.map(|&d| Known::Def(d));
        let outer = self.files[self.body.file].names.get(name).copied();
        match crate::index::bare(name, known, outer) {
            Ok(Some(Known::Def(def))) => self.definition(def),
            Ok(Some(Known::Library(owner, name))) => {
                let t = self.library_function(owner, name);
                t.unwrap_or_else(|| self.argument())
            }
            other => {
                self.fail(
                    other
                        .err()
                        .unwrap_or_else(|| format!("unknown name {name}")),
                );
                self.fresh()
            }
        }
    }

    /// The type of a constructor as a value or a function.
    fn made(&mut self, ty: T, mut fields: Vec<T>) -> T {
        if fields.is_empty() {
            return ty;
        }
        fields.push(ty);
        self.terms.apply(Head::Function, &fields)
    }

    /// The type that a constructor makes, and its fields.
    pub(super) fn constructor(
        &mut self,
        of: Option<&'a str>,
        name: &'a str,
    ) -> Option<(T, Vec<T>)> {
        let (id, name) = if let Some(of) = of {
            (self.type_named(of)?, name)
        } else {
            let owner = self.body.owner;
            let own = |t: &u32| {
                self.types[wide(*t)]
                    .constructors
                    .iter()
                    .any(|c| c.0 == name)
            };
            let known = owner.filter(own);
            let file = &self.files[self.body.file];
            let known = known.map(|id| (id, name));
            match known
                .map(Some)
                .or_else(|| file.constructors.get(name).copied())
            {
                Some(Some(made)) => made,
                Some(None) => {
                    self.fail(format!("{name} is in more than one type"));
                    return None;
                }
                None if matches!(file.types.get(name), Some(Named::Type(_))) => {
                    self.fail(format!("{name} is a type"));
                    return None;
                }
                None => (self.global_constructor(name)?, name),
            }
        };
        let ty = self.declared(id);
        let fields = ty.constructors.iter().find(|c| c.0 == name)?.1.clone();
        let parameters = ty.parameters.clone();
        let mut new = FxHashMap::default();
        let level = self.body.level;
        let mut copy = |t: &T| self.terms.copy(*t, level, &mut new);
        let args: Vec<_> = parameters.iter().map(&mut copy).collect();
        let fields = fields.iter().map(copy).collect();
        Some((self.terms.apply(Head::Named(id), &args), fields))
    }

    /// `Ok`, `True`, `Lt` and the others that every file can use.
    fn global_constructor(&mut self, name: &str) -> Option<u32> {
        self.library_type(match name {
            ty::OK | ty::ERROR => ty::RESULT,
            ty::TRUE | ty::FALSE => ty::BOOL,
            "Lt" | "Eq" | "Gt" => ORDER,
            _ if standard::PRELUDE.contains(&name) && standard::declaration(name).is_some() => {
                self.fail(format!("{name} is a type"));
                return None;
            }
            _ => return None,
        })
    }

    fn type_named(&mut self, name: &'a str) -> Option<u32> {
        let file = &self.files[self.body.file];
        match file.types.get(name) {
            Some(&Named::Type(id)) => Some(id),
            Some(Named::Alias(..)) => None,
            None => self.library_type(name),
        }
    }

    pub(super) fn method_of(&mut self, owner: T, name: &'a str, args: &[T]) -> T {
        let result = self.fresh();
        let all: Vec<_> = args.iter().copied().chain([result]).collect();
        let ty = self.terms.apply(Head::Function, &all);
        self.require(Constraint::Member { owner, name, ty });
        result
    }

    /// `value.field`, `Type.function` or `a.zero`.
    pub(super) fn member(&mut self, value: ExprId, name: &'a str) -> T {
        if let ExprKind::Name(of) = self.body.tree[value].kind {
            let of = of.text(self.body.source);
            if let Some(t) = self.of_type(of, name) {
                return t;
            }
        }
        let of = self.expr(value);
        let ty = self.fresh();
        self.require(Constraint::Field { of, name, ty });
        ty
    }

    pub(super) fn method(&mut self, of: ExprId, name: &'a str, args: Run<ExprId>) -> T {
        let tree = self.body.tree;
        if let ExprKind::Name(of) = tree[of].kind {
            let of = of.text(self.body.source);
            if let Some(function) = self.of_type(of, name) {
                let args = self.arguments(args);
                return self.applied(function, &args);
            }
        }
        let receiver = self.value(tree.bare(of));
        let mut all = vec![receiver];
        all.extend(self.arguments(args));
        self.method_of(receiver, name, &all)
    }

    /// A member of a type, by the name of the type or of a variable for one.
    fn of_type(&mut self, of: &'a str, name: &'a str) -> Option<T> {
        if !of.starts_with(char::is_uppercase) {
            if self.body.locals.iter().any(|l| l.0 == of) {
                return None;
            }
            let owner = self.body.names.iter().find(|n| n.0 == of)?.1;
            // A bound whose first parameter is the owner is called on a value.
            if let Some(ty) = self.bound(&self.body.bounds, owner, name) {
                if self.terms.method(owner, ty).is_some() {
                    self.fail(format!("call `{name}` on a value of type `{of}`"));
                }
                return Some(ty);
            }
            let ty = self.argument();
            self.require(Constraint::Member { owner, name, ty });
            return Some(ty);
        }
        if name.starts_with(char::is_uppercase) {
            let (ty, fields) = self.constructor(Some(of), name)?;
            return Some(self.made(ty, fields));
        }
        let id = self.type_named(of)?;
        if let Some(member) = self.type_member(id, name) {
            return Some(member);
        }
        let owner = &self.types[wide(id)];
        let packed = owner.file.is_none() && standard::lookup(owner.name, name).is_some();
        if !packed {
            self.fail(format!("the type has no member {name}"));
        }
        Some(self.argument())
    }

    /// A qualified call such as `Key.equals(x, y)` needs the same two
    /// operands as the comparison that supplies equality.
    fn type_member(&mut self, id: u32, name: &'a str) -> Option<T> {
        if let Some(member) = self.explicit_member(id, name) {
            return Some(member);
        }
        (name == "equals").then_some(())?;
        let compare = self.explicit_member(id, "compare")?;
        let owner = *self.terms.args(compare).first()?;
        self.derived(owner, name)
    }

    fn explicit_member(&mut self, id: u32, name: &'a str) -> Option<T> {
        let ty = &self.types[wide(id)];
        if ty.file.is_none() {
            return self.library_function(ty.name, name);
        }
        if let Some(&def) = ty.methods.get(name) {
            return Some(self.definition(def));
        }
        let file = ty.file?;
        let mut scope = self.scope_of(file, GENERIC);
        let sig = *ty
            .signatures
            .iter()
            .find(|sig| sig.name.text(scope.source) == name)?;
        let scheme = self.signature(&mut scope, &sig)?;
        Some(self.instantiate(&scheme, None))
    }

    fn library_function(&mut self, owner: &'a str, name: &'a str) -> Option<T> {
        let scheme = self.library_of(owner, name)?;
        Some(self.instantiate(&scheme, None))
    }

    fn library_of(&mut self, owner: &'a str, name: &'a str) -> Option<Scheme<'a>> {
        if !self.library.contains_key(&(owner, name)) {
            let scheme = self.library_scheme(owner, name);
            self.library.insert((owner, name), scheme);
        }
        self.library[&(owner, name)].clone()
    }

    /// A type for one use of a definition. Only an inferred signature needs the
    /// types that its callers put in place of each variable.
    pub(super) fn instantiate(&mut self, scheme: &Scheme<'a>, inferred: Option<usize>) -> T {
        let mut new = std::mem::take(&mut self.bindings);
        let ty = self.terms.copy(scheme.ty, self.body.level, &mut new);
        if !scheme.constraints.is_empty() {
            self.constrain(scheme, ty, &mut new);
        }
        if let Some(def) = inferred {
            self.defs[def]
                .uses
                .get_or_insert_default()
                .extend(new.drain());
        }
        new.clear();
        self.bindings = new;
        ty
    }

    fn constrain(&mut self, scheme: &Scheme<'a>, ty: T, new: &mut FxHashMap<T, T>) {
        let level = self.body.level;
        let parent = self.origin;
        let depth = self.origins.get(wide(parent)).map_or(0, |o| o.depth + 1);
        if depth > DEEPEST {
            self.fail("the types grow without end");
            return;
        }
        self.origin = crate::ssa::narrow(self.origins.len());
        self.origins.push(Origin {
            of: scheme.ty,
            ty,
            parent,
            depth,
        });
        for c in &*scheme.constraints {
            let c = c.map(|t| self.terms.copy(t, level, new));
            self.require(c);
        }
        self.origin = parent;
    }

    pub(super) fn require(&mut self, constraint: Constraint<'a>) {
        if !self.settle(constraint) {
            self.body.constraints.push((constraint, self.origin));
        }
    }

    /// Settle what the types allow by now.
    pub(super) fn solve(&mut self) {
        loop {
            let waiting = std::mem::take(&mut self.body.constraints);
            let mut progress = false;
            for (constraint, origin) in waiting {
                self.origin = origin;
                if self.settle(constraint) {
                    // Resolving one method can introduce another requirement.
                    progress = true;
                } else {
                    self.body.constraints.push((constraint, origin));
                }
            }
            self.origin = u32::MAX;
            if !progress {
                return;
            }
        }
    }

    /// Whether a constraint needs no more attention.
    fn settle(&mut self, constraint: Constraint<'a>) -> bool {
        match constraint {
            Constraint::Member { owner, name, ty } => self.settle_member(owner, name, ty),
            Constraint::Field { of, name, ty } => {
                let Some(record) = self.record_of(of) else {
                    if matches!(self.terms.get(of), Term::Apply(Head::Rigid(_), _)) {
                        self.fail("a type variable has no fields");
                        return true;
                    }
                    return false;
                };
                let (fields, rest) = self.terms.row(record);
                if let Some(field) = fields.iter().find(|f| f.0 == name) {
                    self.equate(ty, self.terms.one(field.1));
                } else if self.terms.variable(rest).is_some() {
                    let end = self.fresh();
                    let row = self.terms.record(&[(name, ty)], end);
                    self.equate(rest, row);
                } else {
                    self.fail(format!("unknown field {name}"));
                }
                true
            }
            Constraint::Tag { name, ty } => self.settle_tag(name, ty, false),
            Constraint::Copy { base, result } => {
                if let Some(record) = self.record_of(base) {
                    self.equate(result, record);
                    return true;
                }
                false
            }
        }
    }

    /// Whether a tag has fields, once its context says so or can't any more.
    fn settle_tag(&mut self, name: &'a str, ty: T, last: bool) -> bool {
        let made = match self.terms.get(ty) {
            Term::Apply(Head::Function, types) => {
                let mut types = self.terms[types].to_vec();
                types.pop();
                let tag = self.tag(name, &types);
                self.made(tag, types)
            }
            Term::Variable(..) if !last => return false,
            _ => self.tag(name, &[]),
        };
        self.equate(ty, made);
        true
    }

    /// Settle what a body needs before its type can be copied.
    pub(super) fn solve_rest(&mut self) {
        self.solve();
        let mut waiting = std::mem::take(&mut self.body.constraints);
        waiting.retain(|(c, _)| match *c {
            Constraint::Tag { name, ty } => !self.settle_tag(name, ty, true),
            Constraint::Field { of, name, .. } => {
                self.assume_record(of, name);
                true
            }
            _ => true,
        });
        waiting.append(&mut self.body.constraints);
        self.body.constraints = waiting;
        self.solve();
    }

    /// Reading a field of an unknown value takes the type whose block it is in, or
    /// a record.
    fn assume_record(&mut self, of: T, name: &str) {
        if self.terms.variable(of).is_none() {
            return;
        }
        let record = self.body.owner.and_then(|id| {
            let ty = &self.types[wide(id)];
            let has = self.terms.row(ty.record?).0.iter().any(|f| f.0 == name);
            let count = ty.parameters.len();
            has.then(|| {
                let args: Vec<_> = (0..count).map(|_| self.fresh()).collect();
                self.terms.apply(Head::Named(id), &args)
            })
        });
        let record = record.unwrap_or_else(|| {
            let rest = self.fresh();
            self.terms.record(&[], rest)
        });
        self.equate(of, record);
    }

    /// The fields of a record, or of a type that wraps one.
    fn record_of(&mut self, t: T) -> Option<T> {
        match self.terms.get(t) {
            Term::Record(..) => Some(t),
            Term::Apply(Head::Named(id), args) => {
                let ty = self.declared(id);
                let (record, parameters) = (ty.record?, ty.parameters.clone());
                let args = self.terms[args].iter().copied();
                let mut new = parameters.into_iter().zip(args).collect();
                Some(self.terms.copy(record, self.body.level, &mut new))
            }
            _ => None,
        }
    }

    pub(super) fn bound(&self, bounds: &[Constraint<'a>], owner: T, name: &str) -> Option<T> {
        bounds.iter().find_map(|b| match *b {
            Constraint::Member {
                owner: other,
                name: n,
                ty,
            } if n == name && self.terms.same(other, owner) => Some(ty),
            _ => None,
        })
    }

    fn settle_member(&mut self, owner: T, name: &'a str, of: T) -> bool {
        let found = match self.terms.get(owner) {
            Term::Tags(..) if name == "compare" => {
                self.fail("a set of tags has no compare method");
                return true;
            }
            Term::Record(..) | Term::Tags(..)
                if matches!(name, "equals" | "hash_into" | "compare")
                    && self.terms.tail(self.terms.row(owner).1) =>
            {
                self.fail(format!("an open row has no `{name}` method"));
                return true;
            }
            Term::Variable(_, kind) if !kind.numeric() => return false,
            Term::Variable(..) => match self.numeral_member(owner, name, of) {
                None => return false,
                found => found,
            },
            Term::Apply(Head::Named(id), _) => {
                let same = self.recursive(id, name, owner);
                same.or_else(|| self.type_member(id, name))
            }
            Term::Apply(Head::Rigid(_), _) => {
                let Some(ty) = self.bound(&self.body.bounds, owner, name) else {
                    self.fail("the operation needs a constraint on the type variable");
                    return true;
                };
                Some(ty)
            }
            _ => None,
        };
        let found = found.or_else(|| self.implicit(owner, name));
        if let Some(found) = found {
            self.equate(of, found);
        } else {
            self.fail(format!("the type has no member {name}"));
        }
        true
    }

    /// A compiler-written method has the same obligations as a body that
    /// applies the method to each field. Check it with rigid parameters too.
    pub(super) fn derivations(&mut self) -> Result<(), super::Error> {
        for id in 0..self.types.len() {
            let Some(file) = self.types[id].file else {
                continue;
            };
            for i in 0..self.types[id].signatures.len() {
                let sig = self.types[id].signatures[i];
                let mut scope = self.scope_of(file, 1);
                let name = sig.name.text(scope.source);
                if self.types[id].methods.contains_key(name) {
                    continue;
                }
                self.body = super::Body::new(None, file, scope.source, scope.tree);
                scope.rigid = true;
                self.body.at = sig.span;
                let Some(scheme) = self.signature(&mut scope, &sig) else {
                    continue;
                };
                self.body.bounds = scheme.constraints;
                let args = self.terms.args(scheme.ty);
                let Some(&receiver) = args.first() else {
                    continue;
                };
                let value = self.terms.args(receiver).iter().copied();
                let ty = &self.types[id];
                let mut bindings = ty.parameters.iter().copied().zip(value).collect();
                let fields = ty.constructors.iter().flat_map(|c| c.1.iter().copied());
                let fields: Vec<_> = fields
                    .map(|t| self.terms.copy(t, 1, &mut bindings))
                    .collect();
                self.derived_fields(scheme.ty, name, fields, ty.constructors.len() > 1);
                self.solve();
                if let Some((at, message)) = self.body.error.take() {
                    return Err((file, at, message));
                }
            }
        }
        Ok(())
    }

    fn derived_fields(&mut self, method: T, name: &'a str, fields: Vec<T>, tagged: bool) {
        let hash = name == "hash_into";
        if hash && tagged {
            let Some(&h) = self.terms.args(method).get(1) else {
                return;
            };
            let word = self.library(ty::U64, &[]);
            let out = self.method_of(h, "write_u64", &[h, word]);
            self.equate(h, out);
        }
        for field in fields {
            if let Some(ty) = self.derived(field, name) {
                if hash {
                    let hasher = self.terms.args(method)[1];
                    self.equate(hasher, self.terms.args(ty)[1]);
                }
                self.require(Constraint::Member {
                    owner: field,
                    name,
                    ty,
                });
            }
        }
    }

    /// Derived operations exist structurally for tuples and rows. A named
    /// type must supply them, with compare also supplying equals.
    fn implicit(&mut self, owner: T, name: &'a str) -> Option<T> {
        match self.terms.get(owner) {
            Term::Apply(Head::Named(id), _) => {
                let t = &self.types[wide(id)];
                if t.file.is_none() {
                    if let Some(t) = self.derived(owner, name) {
                        return Some(t);
                    }
                    let ty = self.types[wide(id)].name;
                    if standard::lookup(ty, name).is_some() {
                        return Some(self.fresh());
                    }
                }
                None
            }
            Term::Record(..) | Term::Tags(..) | Term::Apply(Head::Tuple, _) => {
                let method = self.derived(owner, name)?;
                let parts = match self.terms.get(owner) {
                    Term::Apply(_, items) => self.terms[items].to_vec(),
                    _ => self
                        .terms
                        .row(owner)
                        .0
                        .iter()
                        .flat_map(|&(_, items)| self.terms[items].iter().copied())
                        .collect(),
                };
                self.derived_fields(
                    method,
                    name,
                    parts,
                    matches!(self.terms.get(owner), Term::Tags(..)),
                );
                Some(method)
            }
            _ => None,
        }
    }

    /// A signature supplies its own assumptions. Two declarations of a
    /// member, including ones from aliases, must agree.
    pub(super) fn assumptions(&mut self, bounds: &[Constraint<'a>], parameters: &[(&str, T)]) {
        for (i, b) in bounds.iter().enumerate() {
            let Constraint::Member { owner, name, ty } = *b else {
                continue;
            };
            if !parameters.iter().any(|&(_, t)| self.terms.same(t, owner)) {
                self.fail("a bound needs a variable from the signature");
            }
            if let Some(other) = self.bound(&bounds[..i], owner, name) {
                self.equate(ty, other);
            }
        }
    }

    /// A method of a numeral, if only one integer type has a method that fits.
    fn numeral_member(&mut self, owner: T, name: &'a str, of: T) -> Option<T> {
        // Arithmetic keeps the receiver's type. An exponent is always natural.
        if matches!(name, "add" | "sub" | "mul" | "div" | "mod" | "pow") {
            let other = if name == "pow" {
                self.library(ty::NAT, &[])
            } else {
                owner
            };
            return Some(self.terms.apply(Head::Function, &[owner, other, owner]));
        }
        let mut found = None;
        let mut known = false;
        for number in INTEGERS {
            if standard::lookup(number, name).is_none() {
                continue;
            }
            known = true;
            if let Some(scheme) = self.library_of(number, name)
                && self.terms.fits(scheme.ty, of)
                && found.replace(scheme).is_some()
            {
                return None;
            }
        }
        // A type of the program can have the operators of a number.
        let own = |t: &Declared<'_>| t.methods.contains_key(name);
        if !known && !self.types.iter().any(own) && self.derived(owner, name).is_none() {
            self.fail(format!("an integer has no method `{name}`"));
        }
        found.map(|scheme| self.instantiate(&scheme, None))
    }

    /// The type of the use of a method that led to this use of it. A recursive
    /// method has one type for each type of its callers.
    fn recursive(&self, id: u32, name: &str, owner: T) -> Option<T> {
        let def = *self.types[wide(id)].methods.get(name)?;
        let of = self.defs[def].scheme.ty;
        let mut origin = self.origins.get(wide(self.origin));
        while let Some(o) = origin {
            let receiver = self.terms.args(o.ty).first().copied();
            if o.of == of && receiver.is_some_and(|t| self.terms.same(t, owner)) {
                return Some(o.ty);
            }
            origin = self.origins.get(wide(o.parent));
        }
        None
    }

    /// The members that records, tuples and tags have.
    fn derived(&mut self, t: T, name: &str) -> Option<T> {
        let (args, result) = match name {
            "equals" => (vec![t, t], self.library(ty::BOOL, &[])),
            "compare" => (vec![t, t], self.library(ORDER, &[])),
            "inspect" => (vec![t], self.library(ty::STR, &[])),
            "hash_into" => {
                let hasher = self.fresh();
                (vec![t, hasher], hasher)
            }
            _ => return None,
        };
        let all: Vec<_> = args.into_iter().chain([result]).collect();
        Some(self.terms.apply(Head::Function, &all))
    }

    /// Give what is left of a finished body the types that nothing else decides.
    pub(super) fn default(&mut self, t: T) {
        let mut found = Vec::new();
        self.terms.variables(t, &mut |v, level, kind| {
            if level != GENERIC && kind.numeric() {
                found.push((v, kind));
            }
        });
        for (v, kind) in found {
            let name = if kind == Kind::Negative {
                ty::INT
            } else {
                ty::NAT
            };
            let number = self.library(name, &[]);
            let _ = self.terms.unify(v, number);
        }
    }
}
