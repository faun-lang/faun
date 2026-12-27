//! Computes a `Nat` from a program's values. The program exits with a status
//! made from it, so that it can report its results without printing them.

use super::Generator;
use crate::program::{Arm, Binding, Expr, Kind, Line, Pattern, Ty, constructor_name};

/// The number of nested lists and trees that a digest looks into.
const DEEPEST: usize = 2;

impl Generator {
    pub(super) fn digest_of(&mut self, variables: &[(String, Ty)]) -> Expr {
        let parts: Vec<Expr> = variables
            .iter()
            .map(|(name, ty)| self.digest(&Expr::var(name, ty.clone()), DEEPEST))
            .collect();
        summed(parts)
    }

    /// A digest of `value`, which is a variable.
    fn digest(&mut self, value: &Expr, depth: usize) -> Expr {
        let nat = |template, value: &Expr| Expr::apply(Ty::Nat, template, vec![value.clone()]);
        match &value.ty {
            Ty::Nat => nat("({0} % 65521)", value),
            Ty::Int => nat("({0}.abs() % 65521)", value),
            Ty::Word(_) | Ty::Bool => nat("({0}.to_nat() % 65521)", value),
            Ty::Float(_) => nat("({0}.to_bits().to_nat() % 65521)", value),
            Ty::Str => nat("{0}.size()", value),
            Ty::Fault | Ty::Open => Expr::number(Ty::Nat, 0),
            Ty::List(_) | Ty::Map(..) | Ty::Set(..) if depth == 0 => nat("{0}.size()", value),
            Ty::List(element) => self.digest_list(value, element, depth),
            Ty::Tuple(parts) | Ty::Record(parts) => self.digest_parts(value, parts, depth),
            Ty::Map(..) | Ty::Set(..) => {
                let entries = value.ty.entries();
                let Ty::List(element) = &entries else {
                    unreachable!("entries are a list")
                };
                let list = Expr::apply(entries.clone(), "{0}.to_list()", vec![value.clone()]);
                self.digest_list(&list, element, depth)
            }
            Ty::Result(inner) => self.digest_result(value, inner, depth),
            Ty::Named(declared) => self.digest_tree(value, *declared, depth),
        }
    }

    fn digest_list(&mut self, list: &Expr, element: &Ty, depth: usize) -> Expr {
        let (carried, each) = (self.name("a"), self.name("x"));
        let digest = self.digest(&Expr::var(&each, element.clone()), depth - 1);
        let next = Expr::apply(
            Ty::Nat,
            "((({0} * 31) + {1}) % 65521)",
            vec![Expr::var(&carried, Ty::Nat), digest],
        );
        let parameters = vec![Pattern::Bind(carried), Pattern::Bind(each)];
        let step = Expr::new(Ty::Nat, Kind::Lambda(parameters, Box::new(next)));
        let start = Expr::number(Ty::Nat, 1);
        Expr::apply(
            Ty::Nat,
            "{0}.fold({1}, {2})",
            vec![list.clone(), start, step],
        )
    }

    fn digest_parts(&mut self, value: &Expr, parts: &[Ty], depth: usize) -> Expr {
        let names: Vec<String> = parts.iter().map(|_| self.name("d")).collect();
        let digests = names
            .iter()
            .zip(parts)
            .map(|(name, part)| self.digest(&Expr::var(name, part.clone()), depth))
            .collect();
        let names = names.into_iter().map(Pattern::Bind).collect();
        let pattern = match value.ty {
            Ty::Tuple(_) => Pattern::Tuple(names),
            _ => Pattern::Record(names),
        };
        let taken = Binding {
            pattern,
            value: value.clone(),
        };
        Expr::new(
            Ty::Nat,
            Kind::Block(vec![Line::Bind(taken)], Box::new(summed(digests))),
        )
    }

    fn digest_result(&mut self, value: &Expr, inner: &Ty, depth: usize) -> Expr {
        let kept = self.name("d");
        let digest = self.digest(&Expr::var(&kept, inner.clone()), depth);
        let arms = vec![
            Arm {
                pattern: Pattern::Construct("Ok".to_owned(), vec![Pattern::Bind(kept)]),
                guard: None,
                body: Expr::apply(Ty::Nat, "({0} + 1)", vec![digest]),
            },
            Arm {
                pattern: Pattern::Wildcard,
                guard: None,
                body: Expr::number(Ty::Nat, 0),
            },
        ];
        Expr::new(Ty::Nat, Kind::Match(Box::new(value.clone()), arms))
    }

    /// A digest of `tree`'s variant and its fields. Fields of the tree's own
    /// type are left out.
    fn digest_tree(&mut self, tree: &Expr, declared: usize, depth: usize) -> Expr {
        let variants = self.types[declared].variants.clone();
        let arms = variants
            .iter()
            .enumerate()
            .map(|(variant, fields)| {
                let tag = Expr::number(Ty::Nat, u128::try_from(variant).expect("a few") * 7);
                let mut digests = vec![tag];
                let patterns = fields
                    .iter()
                    .map(|field| {
                        if *field == tree.ty || depth == 0 {
                            return Pattern::Wildcard;
                        }
                        let name = self.name("d");
                        digests.push(self.digest(&Expr::var(&name, field.clone()), depth - 1));
                        Pattern::Bind(name)
                    })
                    .collect();
                Arm {
                    pattern: Pattern::Construct(constructor_name(declared, variant), patterns),
                    guard: None,
                    body: summed(digests),
                }
            })
            .collect();
        Expr::new(Ty::Nat, Kind::Match(Box::new(tree.clone()), arms))
    }
}

fn summed(parts: Vec<Expr>) -> Expr {
    parts
        .into_iter()
        .reduce(|sum, part| Expr::apply(Ty::Nat, "(({0} + {1}) % 65521)", vec![sum, part]))
        .unwrap_or_else(|| Expr::number(Ty::Nat, 0))
}
