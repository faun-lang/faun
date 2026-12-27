//! Resolve concrete parameter types once, even when many callbacks specialize a clause.
use super::{Def, Index, Item};
use crate::check::Ty;
use crate::check::{BOOL, DATA, DOUBLES, F64, FLAGS, INT, LONGS, U64, WORDS};
use crate::standard::ty;
use faun_syntax::{ast, lex::Kind};

pub(crate) struct Signature {
    pub(crate) args: Vec<Type>,
    pub(crate) result: Type,
}

pub(crate) enum Type {
    Data(Ty),
    Pair(Ty, Ty),
    Variable(Box<str>, bool), // a or List(a)
    Callback(Vec<Self>, Box<Self>),
}

impl Index<'_> {
    pub(crate) fn signature(&self, d: Def) -> Option<&Signature> {
        let (start, cell) = self
            .signatures
            .get(usize::try_from(d.signature).ok()?.checked_sub(1)?)?;
        cell.get_or_init(|| self.read(*start, d)).as_ref()
    }

    pub(super) fn scalar(&self, name: &str) -> Option<Ty> {
        match name {
            ty::INT | ty::NAT | ty::U8 => Some(INT),
            ty::U64 => Some(U64),
            ty::F64 => Some(F64),
            ty::BOOL => Some(BOOL),
            _ if self.natural.as_ref().is_some_and(|n| n.name == name) => {
                Some(crate::check::NATURAL)
            }
            _ if self.record == Some(name) => Some(crate::check::RECORD),
            _ if self.data?.name == name => Some(DATA),
            _ => None,
        }
    }

    fn read(&self, start: usize, d: Def) -> Option<Signature> {
        if let [a, arrow, b] = self.tokens[start + 2..d.start()]
            && arrow.kind == Kind::Arrow
            && d.arity() == 1
            && a.kind == Kind::TypeIdent
            && b.kind == Kind::TypeIdent
        {
            return Some(Signature {
                args: vec![Type::Data(self.scalar(a.text(self.source))?)],
                result: Type::Data(self.scalar(b.text(self.source))?),
            });
        }
        let text = self.text(start, d.start());
        let ast = faun_syntax::parse(text).ok()?;
        let [Item::Signature(sig)] = ast.items[..] else {
            return None;
        };
        (sig.ty.parameters.len() == d.arity()).then_some(())?;
        self.types(text, &ast.tree, sig)
    }

    pub(super) fn types(
        &self,
        text: &str,
        tree: &ast::Tree,
        sig: ast::SignatureDecl,
    ) -> Option<Signature> {
        (sig.constraints.is_empty() && sig.ty.arrow() == ast::Arrow::Pure).then_some(())?;
        let atom = |id: ast::TypeId| {
            let ast::Type::Named {
                name, arguments, ..
            } = tree[id]
            else {
                return None;
            };
            if let [item] = tree[arguments]
                && name.text(text) == ty::LIST
                && let ast::Type::Named {
                    name, arguments, ..
                } = tree[item]
                && arguments.is_empty()
            {
                let name = name.text(text);
                if name.starts_with(char::is_lowercase) {
                    return Some(Type::Variable(name.into(), true));
                }
                return Some(Type::Data(match self.scalar(name)? {
                    BOOL => FLAGS,
                    INT => WORDS,
                    U64 => LONGS,
                    F64 => DOUBLES,
                    _ => return None,
                }));
            }
            arguments.is_empty().then_some(())?;
            let name = name.text(text);
            if name.starts_with(char::is_lowercase) {
                return Some(Type::Variable(name.into(), false));
            }
            self.scalar(name).map(Type::Data)
        };
        let value = |id| match tree[id] {
            ast::Type::Tuple { members, .. } => {
                let [a, b] = tree[members] else { return None };
                let (Type::Data(a), Type::Data(b)) = (atom(a)?, atom(b)?) else {
                    return None;
                };
                Some(Type::Pair(a, b))
            }
            _ => atom(id),
        };
        let mut args = Vec::with_capacity(sig.ty.parameters.len());
        for &id in &tree[sig.ty.parameters] {
            let arg = match tree[id] {
                ast::Type::Function {
                    parameters,
                    result,
                    arrow: ast::Arrow::Pure,
                    ..
                } => {
                    let inputs = tree[parameters].iter().copied().map(atom);
                    Type::Callback(inputs.collect::<Option<_>>()?, Box::new(atom(result)?))
                }
                _ => value(id)?,
            };
            args.push(arg);
        }
        Some(Signature {
            args,
            result: value(sig.ty.result)?,
        })
    }
}
