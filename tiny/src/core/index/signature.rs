//! Parameter types and the result occupy consecutive slots in the file.
use super::{Def, Index};
use crate::check::{BOOL, DATA, F64, FLAGS, INT, NAT, Ty, U64, WORDS};
use crate::{standard::ty, wide};
use faun_syntax::{ast, lex::Kind};

pub(crate) struct Signature<'a> {
    pub(crate) args: &'a [Type],
    pub(crate) result: Type,
    types: &'a [Type],
}

#[derive(Clone, Copy)]
pub(crate) enum Type {
    Data(u8),
    Pair(u8, u8),
    TryPair(u8, u8),
    Variable(u16, bool), // a or List(a)
    Callback(u32, u16),
}

impl Signature<'_> {
    pub(crate) fn callback(&self, start: u32, n: u16) -> (&[Type], Type) {
        let types = &self.types[wide(start)..];
        (&types[..usize::from(n)], types[usize::from(n)])
    }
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
            ty::INT | ty::U8 => Some(INT),
            ty::STR => Some(crate::check::TEXT),
            ty::NAT => Some(NAT),
            ty::U64 => Some(U64),
            ty::U16 => Some(crate::check::U16),
            ty::U32 => Some(crate::check::U32),
            ty::F64 => Some(F64),
            ty::BOOL => Some(BOOL),
            _ if self.data.is_some_and(|d| d.name == name) => Some(DATA),
            _ => self.aliases.iter().find(|a| a.0 == name).map(|a| a.1),
        }
    }

    pub(super) fn simple_signature(&mut self, start: usize, d: Def) -> Option<u32> {
        let [a, arrow, b] = self.tokens[start + 2..d.start()] else {
            return None;
        };
        (arrow.kind == Kind::Arrow
            && d.arity() == 1
            && a.kind == Kind::TypeIdent
            && b.kind == Kind::TypeIdent)
            .then_some(())?;
        let index = u32::try_from(self.signatures.len() + 1).ok()?;
        let types = [a, b].map(|t| {
            self.scalar(t.text(self.source))
                .and_then(|x| u8::try_from(x).ok())
                .map(Type::Data)
        });
        self.signatures.extend([types[0]?, types[1]?]);
        Some(index)
    }

    pub(super) fn atom(
        &self,
        tree: &ast::Tree,
        id: ast::TypeId,
        vars: &mut Vec<&'a str>,
    ) -> Option<Type> {
        let ast::Type::Named {
            name, arguments, ..
        } = tree[id]
        else {
            return None;
        };
        let (name, list) = match tree[arguments] {
            [] => (name.text(self.source), false),
            [item] if name.text(self.source) == ty::LIST => {
                if let ast::Type::Named {
                    name, arguments, ..
                } = tree[item]
                    && arguments.is_empty()
                    && name.text(self.source).starts_with(char::is_lowercase)
                {
                    (name.text(self.source), true)
                } else {
                    let Type::Data(t) = self.atom(tree, item, vars)? else {
                        return None;
                    };
                    let list = if Ty::from(t) == BOOL {
                        FLAGS
                    } else {
                        crate::front::loops::list_of(t.into())?
                    };
                    return Some(Type::Data(list.try_into().ok()?));
                }
            }
            _ => return None,
        };
        if name.starts_with(char::is_lowercase) {
            let i = vars.iter().position(|&v| v == name).unwrap_or_else(|| {
                vars.push(name);
                vars.len() - 1
            });
            return Some(Type::Variable(i.try_into().ok()?, list));
        }
        let ty = self.scalar(name)?;
        Some(Type::Data(ty.try_into().ok()?))
    }

    pub(super) fn types(&mut self, tree: &ast::Tree, sig: ast::SignatureDecl) -> Option<u32> {
        (sig.constraints.is_empty() && sig.ty.arrow() == ast::Arrow::Pure).then_some(())?;
        let start = self.signatures.len();
        let args = &tree[sig.ty.parameters];
        self.signatures
            .resize(start + args.len() + 1, Type::Data(0));
        let mut vars = Vec::new();
        for (i, &id) in args.iter().chain([&sig.ty.result]).enumerate() {
            let (id, fallible) = if let ast::Type::Named {
                name, arguments, ..
            } = tree[id]
                && name.text(self.source) == ty::RESULT
            {
                let [value, errors] = tree[arguments] else {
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
                (error.fields.is_empty() && *self.error_tag.get_or_insert(tag) == tag)
                    .then_some(())?;
                (value, true)
            } else {
                (id, false)
            };
            let t = match tree[id] {
                ast::Type::Tuple { members, .. } => {
                    let [a, b] = tree[members] else { return None };
                    let (Type::Data(a), Type::Data(b)) = (
                        self.atom(tree, a, &mut vars)?,
                        self.atom(tree, b, &mut vars)?,
                    ) else {
                        return None;
                    };
                    if fallible {
                        (i == args.len()
                            && matches!(
                                Ty::from(a),
                                crate::check::RECORD..=crate::check::END_LIST
                            ))
                        .then_some(())?;
                        Type::TryPair(a, b)
                    } else {
                        Type::Pair(a, b)
                    }
                }
                _ if fallible => {
                    let Type::Data(t) = self.atom(tree, id, &mut vars)? else {
                        return None;
                    };
                    Type::Data(
                        match Ty::from(t) {
                            NAT => crate::check::TRY_NAT,
                            WORDS => crate::check::TRY_WORDS,
                            _ => return None,
                        }
                        .try_into()
                        .ok()?,
                    )
                }
                ast::Type::Function {
                    parameters,
                    result,
                    arrow: ast::Arrow::Pure,
                    ..
                } if i < args.len() => {
                    let offset = self.signatures.len().try_into().ok()?;
                    for &param in tree[parameters].iter().chain([&result]) {
                        let t = self.atom(tree, param, &mut vars)?;
                        self.signatures.push(t);
                    }
                    Type::Callback(offset, parameters.len().try_into().ok()?)
                }
                _ => self.atom(tree, id, &mut vars)?,
            };
            self.signatures[start + i] = t;
        }
        (start + 1).try_into().ok()
    }
}
