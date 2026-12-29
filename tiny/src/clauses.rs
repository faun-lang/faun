//! A simple parameter only binds names. Other patterns use the clause matcher.
use faun_syntax::ast::{self, Clause, Pattern, SignatureType, Tree, Type, TypeId};

pub(crate) fn needs_cases(tree: &Tree, clause: &Clause) -> bool {
    let binding = |p| matches!(tree[p], Pattern::Bind(_) | Pattern::Wild(_));
    tree[clause.patterns].iter().any(|&p| match tree[p] {
        Pattern::Tuple { members, .. } => tree[members].iter().any(|&p| !binding(p)),
        Pattern::Record { fields, .. } => tree[fields].iter().any(|f| !binding(f.pattern)),
        _ => !binding(p),
    })
}

pub(crate) fn named(source: &str, ty: Type) -> Option<(&str, ast::Run<TypeId>)> {
    match ty {
        Type::Named {
            name, arguments, ..
        } => Some((name.text(source), arguments)),
        _ => None,
    }
}

/// If the result is a free variable, mark its places in the arguments.
/// Each place takes two bits. 2 and 3 surround a callback. Longer
/// signatures stay unchecked.
pub(crate) fn open_result(tree: &Tree, source: &str, ty: SignatureType) -> Option<u16> {
    let (var, _) = named(source, tree[ty.result])?;
    let same = |&t: &TypeId| {
        let (name, args) = named(source, tree[t])?;
        args.is_empty().then_some(u16::from(name == var))
    };
    let (&owner, args) = tree[ty.parameters].split_first()?;
    let (receiver, params) = named(source, tree[owner])?;
    if !var.starts_with(char::is_lowercase)
        || receiver == var
        || tree[params].iter().any(|t| same(t) != Some(0))
    {
        return None;
    }
    let mut bits = 1u16;
    for t in args {
        if let Type::Function {
            parameters, result, ..
        } = tree[*t]
        {
            bits = bits.checked_mul(4)? | 2;
            for arg in &tree[parameters] {
                bits = bits.checked_mul(4)? | same(arg)?;
            }
            bits = bits.checked_mul(4)? | same(&result)?;
            bits = bits.checked_mul(4)? | 3;
        } else {
            bits = bits.checked_mul(4)? | same(t)?;
        }
    }
    Some(bits)
}
