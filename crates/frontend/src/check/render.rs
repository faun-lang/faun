//! Print types in errors as a reader writes them.

use super::ty::{Ty, View};
use super::unify::IMPLIED;
use crate::Symbols;

pub(super) fn show(ty: impl Into<Ty>, symbols: &Symbols) -> String {
    render(ty.into(), symbols, None)
}

/// When two types display alike, number their rigid tails to show the
/// difference.
pub(super) fn format_type_pair(
    expected: impl Into<Ty>,
    found: impl Into<Ty>,
    symbols: &Symbols,
) -> (String, String) {
    let (expected, found) = (expected.into(), found.into());
    let (shown_expected, shown_found) = (show(expected, symbols), show(found, symbols));
    if shown_expected != shown_found {
        return (shown_expected, shown_found);
    }
    let mut rests = Vec::new();
    rigid_rests(expected, &mut rests);
    rigid_rests(found, &mut rests);
    (
        render(expected, symbols, Some(&rests)),
        render(found, symbols, Some(&rests)),
    )
}

pub(super) fn rests_tags(ty: impl Into<Ty>) -> bool {
    fn first(ty: Ty) -> Option<bool> {
        match ty.view() {
            View::Variants(_, Some(tail)) if matches!(tail.view(), View::Rigid(_)) => Some(true),
            View::Record(_, Some(tail)) if matches!(tail.view(), View::Rigid(_)) => Some(false),
            _ => ty.parts().into_iter().find_map(first),
        }
    }
    first(ty.into()).unwrap_or(false)
}

fn rigid_rests(ty: Ty, rests: &mut Vec<u32>) {
    let tail = match ty.view() {
        View::Variants(_, tail) | View::Record(_, tail) => tail,
        _ => None,
    };
    if let Some(View::Rigid(rest)) = tail.map(Ty::view)
        && !rests.contains(&rest)
    {
        rests.push(rest);
    }
    for part in ty.parts() {
        rigid_rests(part, rests);
    }
}

/// Print numbered tails when requested and omit implicit tails by default.
fn render(ty: Ty, symbols: &Symbols, rests: Option<&[u32]>) -> String {
    let show = |ty: Ty, symbols: &Symbols| render(ty, symbols, rests);
    let rest = |tail: Option<Ty>| match (tail.map(Ty::view), rests) {
        (Some(View::Var(_)), _) => Some("*".to_owned()),
        (Some(View::Rigid(rest)), None) => (rest & IMPLIED == 0).then(|| "*".to_owned()),
        (Some(View::Rigid(rest)), Some(rests)) => {
            let at = rests.iter().position(|listed| *listed == rest)?;
            Some(if rests.len() == 1 {
                "*".to_owned()
            } else {
                format!("*{}", at + 1)
            })
        }
        _ => None,
    };
    match ty.view() {
        // A flexible variable has no source-level identity.
        View::Var(_) => "_".to_owned(),
        View::Rigid(variable) => format!("'a{variable}"),
        View::Named(name, []) => symbols.spelling(name).to_owned(),
        View::Named(name, arguments) => format!(
            "{}({})",
            symbols.spelling(name),
            arguments
                .iter()
                .map(|ty| show(*ty, symbols))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        // Keep parentheses around a lone tuple or function parameter to avoid
        // changing how it parses.
        View::Function(parameters, result) => match parameters {
            [one] if !matches!(one.view(), View::Tuple(_) | View::Function(..)) => {
                format!("{} -> {}", show(*one, symbols), show(result, symbols))
            }
            _ => format!(
                "({}) -> {}",
                parameters
                    .iter()
                    .map(|ty| show(*ty, symbols))
                    .collect::<Vec<_>>()
                    .join(", "),
                show(result, symbols)
            ),
        },
        View::Variants(tags, tail) => {
            let mut tags: Vec<_> = tags.iter().map(|(name, fields)| (*name, fields)).collect();
            symbols.sort_named(&mut tags);
            let mut shown: Vec<_> = tags
                .into_iter()
                .map(|(name, fields)| {
                    if fields.is_empty() {
                        symbols.spelling(name).to_owned()
                    } else {
                        let fields: Vec<_> = fields.iter().map(|ty| show(*ty, symbols)).collect();
                        format!("{}({})", symbols.spelling(name), fields.join(", "))
                    }
                })
                .collect();
            // Reveal an implicit tail only when disambiguating two types.
            shown.extend(rest(tail));
            format!("[{}]", shown.join(", "))
        }
        View::Record(fields, tail) => {
            let mut fields: Vec<_> = fields.iter().map(|(name, ty)| (*name, ty)).collect();
            symbols.sort_named(&mut fields);
            let mut shown: Vec<_> = fields
                .into_iter()
                .map(|(name, ty)| format!("{}: {}", symbols.text(name), show(*ty, symbols)))
                .collect();
            shown.extend(rest(tail));
            format!("{{{}}}", shown.join(", "))
        }
        View::Tuple(members) => format!(
            "({})",
            members
                .iter()
                .map(|ty| show(*ty, symbols))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}
