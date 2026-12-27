//! Helpers for any type, which callers use at several.

use super::{Generator, Parameter, Scope};
use crate::program::{Clause, Expr, Helper, Kind, Pattern, Ty, WITNESS};

impl Generator {
    /// A helper whose first parameter is of the open type: its body reads the
    /// others once, or walks a list of that type.
    pub(super) fn generic(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        self.palette.open = true;
        let result = match self.rng.below(4) {
            0 => Ty::Open,
            1 => Ty::list(Ty::Open),
            _ => self.types().any(1),
        };
        let mut parameters = vec![Ty::Open, Ty::list(Ty::Open)];
        let clauses = if self.rng.chance(50) {
            parameters.push(result.clone());
            self.generic_walk(&name, &result)
        } else {
            parameters.extend((0..self.rng.below(3)).map(|_| self.types().any(1)));
            let names: Vec<String> = std::iter::once(WITNESS.to_owned())
                .chain(parameters[1..].iter().map(|_| self.name("p")))
                .collect();
            let scope = names
                .iter()
                .zip(&parameters)
                .fold(Scope::returning(&result), |scope, (name, ty)| {
                    scope.with_typed(name, ty)
                });
            let body = self.body(&result, &scope, 3);
            vec![Clause {
                patterns: names.into_iter().map(Pattern::Bind).collect(),
                guard: None,
                body,
            }]
        };
        self.palette.open = false;
        let callers = parameters.iter().cloned().map(Parameter::Value).collect();
        let helper = Helper {
            name,
            parameters,
            result,
            clauses,
        };
        (helper, callers)
    }

    fn generic_walk(&mut self, name: &str, result: &Ty) -> Vec<Clause> {
        let whole = || Pattern::Bind(WITNESS.to_owned());
        let list = Ty::list(Ty::Open);
        let (first, rest, carried) = (self.name("e"), self.name("t"), self.name("a"));
        let end = self.name("a");
        let scope = Scope::default().with(WITNESS, &Ty::Open);
        let scope = self.enter_loop(&scope).with(&first, &Ty::Open);
        let next = self.step(result, &carried, &scope, 3);
        let kept = if self.rng.chance(50) { WITNESS } else { &first };
        let again = vec![Expr::var(kept, Ty::Open), Expr::var(&rest, list), next];
        let front = Pattern::front(Pattern::Bind(first.clone()), Pattern::Bind(rest));
        vec![
            Clause {
                patterns: vec![whole(), Pattern::EMPTY, Pattern::Bind(end.clone())],
                guard: None,
                body: Expr::var(&end, result.clone()),
            },
            Clause {
                patterns: vec![whole(), front, Pattern::Bind(carried)],
                guard: None,
                body: Expr::new(result.clone(), Kind::Call(name.to_owned(), again)),
            },
        ]
    }
}
