//! Parameter types and the result occupy consecutive slots in the file.
use super::{Def, Index, SCHEMA};
use crate::check::{BOOL, DATA, END_LIST, F64, INT, NAT, RECORD, TEXT, Ty, U8, U16, U32, U64};
use crate::{ssa::narrow, standard::ty, wide};
use faun_syntax::{
    ast,
    ast::{Tree, TypeId},
    lex::Kind,
};

pub(crate) fn named(source: &str, ty: ast::Type) -> Option<(&str, ast::Run<TypeId>)> {
    match ty {
        ast::Type::Named {
            name, arguments, ..
        } => Some((name.text(source), arguments)),
        _ => None,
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
            _ if self.data.is_some_and(|d| d.name == name) => Some(DATA),
            _ => self.aliases.iter().find(|a| a.0 == name).map(|a| a.1),
        }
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

    fn atom(&mut self, tree: &Tree, id: TypeId, vars: &mut Vec<&'a str>) -> Option<Type> {
        if let Some(fields) = self.record_fields(tree, id) {
            return Some(Type::Data(self.layout(fields, false)?.try_into().ok()?));
        }
        let (name, arguments) = named(self.source, tree[id])?;
        if let [item] = tree[arguments]
            && name == ty::LIST
        {
            return match self.atom(tree, item, vars)? {
                Type::Variable(i, false) => Some(Type::Variable(i, true)),
                Type::Data(t) => {
                    let list = crate::front::loops::list_of(t.into())?;
                    Some(Type::Data(list.try_into().ok()?))
                }
                inner => {
                    self.signatures.push(inner);
                    Some(Type::List(narrow(self.signatures.len() - 1)))
                }
            };
        }
        if !arguments.is_empty() {
            let ty = self.scalar(name)?;
            let parameters = self.generics.iter().find(|g| g.0 == ty)?.1;
            (arguments.len() == parameters).then_some(())?;
            let mut args = vec![Type::Data(ty.try_into().ok()?)];
            for &id in &tree[arguments] {
                args.push(self.atom(tree, id, vars)?);
            }
            let start = narrow(self.signatures.len());
            self.signatures.extend(args);
            return Some(Type::Applied(start, parameters.try_into().ok()?));
        }
        if name.starts_with(char::is_lowercase) {
            let i = vars.iter().position(|&v| v == name).unwrap_or_else(|| {
                vars.push(name);
                vars.len() - 1
            });
            return Some(Type::Variable(i.try_into().ok()?, false));
        }
        let ty = self.scalar(name)?;
        Some(Type::Data(ty.try_into().ok()?))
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

    // All Result signatures share one nullary error constructor.
    fn fallible(&mut self, tree: &Tree, args: &[TypeId], returns: bool) -> Option<Type> {
        let &[value, errors] = args else {
            return None;
        };
        let ast::Type::Variants {
            constructors,
            open: false,
            ..
        } = tree[errors]
        else {
            return None;
        };
        let [error] = tree[constructors] else {
            return None;
        };
        let tag = error.name.text(self.source);
        (error.fields.is_empty() && *self.error_tag.get_or_insert(tag) == tag).then_some(())?;
        if let ast::Type::Tuple { members, .. } = tree[value] {
            let Type::Pair(a, b) = self.tuple(tree, &tree[members], false)? else {
                return None;
            };
            (returns && matches!(Ty::from(a), RECORD..=END_LIST)).then_some(Type::TryPair(a, b))
        } else {
            let t = self.concrete(tree, value)?;
            Some(Type::Data(
                crate::check::result(Ty::from(t))?.try_into().ok()?,
            ))
        }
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

    pub(super) fn types(&mut self, tree: &Tree, sig: ast::SignatureDecl) -> Option<u32> {
        // Each instance checks the operations that a constraint allows.
        (sig.ty.arrow() == ast::Arrow::Pure).then_some(())?;
        let start = self.signatures.len();
        let args = &tree[sig.ty.parameters];
        self.signatures
            .resize(start + args.len() + 1, Type::Data(0));
        let mut vars = Vec::new();
        for (i, &id) in args.iter().chain([&sig.ty.result]).enumerate() {
            let returns = i == args.len();
            self.signatures[start + i] = match tree[id] {
                ast::Type::Named {
                    name, arguments, ..
                } if name.text(self.source) == ty::RESULT => {
                    self.fallible(tree, &tree[arguments], returns)?
                }
                ast::Type::Tuple { members, .. } => self.tuple(tree, &tree[members], returns)?,
                ast::Type::Function {
                    parameters,
                    result,
                    arrow: ast::Arrow::Pure,
                    ..
                } if !returns => {
                    let offset = self.signatures.len().try_into().ok()?;
                    for &param in tree[parameters].iter().chain([&result]) {
                        let t = self.atom(tree, param, &mut vars)?;
                        self.signatures.push(t);
                    }
                    Type::Callback(offset, parameters.len().try_into().ok()?)
                }
                _ => self.atom(tree, id, &mut vars)?,
            };
        }
        (start + 1).try_into().ok()
    }
}
