//! Helpers that carry many values: a few that call each other in tail
//! position, as the states of a machine do, and a walk down bytes that reads
//! a word at a time.

use super::loops::block;
use super::{Generator, Parameter, Scope};
use crate::program::{Clause, Expr, Helper, Kind, ListPattern, Pattern, Ty, Word};

const BYTE: Ty = Ty::Word(Word::U8);

/// What every state of one machine carries.
struct Machine {
    names: Vec<String>,
    /// What it walks: a count or a list.
    source: Ty,
    carried: Vec<Ty>,
    result: Ty,
}

impl Generator {
    /// Two to four states, each walking on down one count or list and calling
    /// one state or another with every value it carries stepped or moved.
    pub(super) fn states(&mut self, name: &str) -> (Helper, Vec<Helper>, Vec<Parameter>) {
        let is_counted = self.rng.chance(40);
        let source = if is_counted {
            Ty::Nat
        } else {
            Ty::list(self.types().element())
        };
        let wide = 2 + self.rng.below(8);
        let carried = (0..wide)
            .map(|_| match self.rng.below(10) {
                0..=5 => self.types().number(),
                _ => self.types().any(1),
            })
            .collect();
        let others = 1 + self.rng.below(3);
        let machine = Machine {
            names: std::iter::once(name.to_owned())
                .chain((1..=others).map(|at| format!("{name}s{at}")))
                .collect(),
            source,
            carried,
            result: self.outcome(),
        };
        let mut helpers: Vec<Helper> = machine
            .names
            .iter()
            .map(|name| self.state(name, &machine))
            .collect();
        let first = helpers.remove(0);
        let parameters = &first.parameters;
        let mut callers: Vec<_> = parameters.iter().cloned().map(Parameter::Value).collect();
        if is_counted {
            callers[0] = Parameter::Fuel;
        }
        (first, helpers, callers)
    }

    fn state(&mut self, name: &str, machine: &Machine) -> Helper {
        Helper {
            name: name.to_owned(),
            parameters: std::iter::once(machine.source.clone())
                .chain(machine.carried.iter().cloned())
                .collect(),
            result: machine.result.clone(),
            clauses: vec![self.last_state(machine), self.next_state(machine)],
        }
    }

    /// What a state returns where nothing is left.
    fn last_state(&mut self, machine: &Machine) -> Clause {
        let ends = if machine.source == Ty::Nat {
            Pattern::Number(0)
        } else {
            Pattern::EMPTY
        };
        let names = self.carried_names(machine);
        let every = Self::carrying(&Scope::returning(&machine.result), &names, machine, |_| {
            true
        });
        Clause {
            patterns: patterns(ends, &names),
            guard: None,
            body: self.body(&machine.result, &every, 2),
        }
    }

    fn next_state(&mut self, machine: &Machine) -> Clause {
        let names = self.carried_names(machine);
        let left = self.name("k");
        let scope = self.enter_loop(&Scope::default());
        let (on, scope) = if let Ty::List(element) = &machine.source {
            let first = self.name("e");
            let scope = scope.with(&first, element);
            let rest = Pattern::Bind(left.clone());
            (Pattern::front(Pattern::Bind(first), rest), scope)
        } else {
            let rest = vec![Pattern::Bind(left.clone())];
            let succ = Pattern::Construct("Succ".to_owned(), rest);
            (succ, scope.with_small(&left))
        };
        // A value that can grow is stepped by itself alone.
        let scope = Self::carrying(&scope, &names, machine, Ty::is_flat);
        let body = self.leaving(&machine.result, &scope, |generator, scope| {
            let test = generator.expr(&Ty::Bool, scope, 2);
            let [yes, no] = [(); 2].map(|()| generator.moved_on(&left, &names, machine, scope));
            let kind = Kind::If(Box::new(test), Box::new(yes), Box::new(no));
            Expr::new(machine.result.clone(), kind)
        });
        Clause {
            patterns: patterns(on, &names),
            guard: None,
            body,
        }
    }

    fn carried_names(&mut self, machine: &Machine) -> Vec<String> {
        machine.carried.iter().map(|_| self.name("a")).collect()
    }

    /// `scope` with the carried values that are `seen`.
    fn carrying(
        scope: &Scope,
        names: &[String],
        machine: &Machine,
        seen: fn(&Ty) -> bool,
    ) -> Scope {
        names
            .iter()
            .zip(&machine.carried)
            .filter(|(_, ty)| seen(ty))
            .fold(scope.clone(), |scope, (name, ty)| {
                scope.with_typed(name, ty)
            })
    }

    /// A call of any state on what is `left`.
    fn moved_on(&mut self, left: &str, names: &[String], machine: &Machine, scope: &Scope) -> Expr {
        // Values of one type may change places.
        let mut from: Vec<usize> = (0..names.len()).collect();
        if self.rng.chance(40) {
            let (one, other) = (self.rng.below(names.len()), self.rng.below(names.len()));
            if machine.carried[one] == machine.carried[other] {
                from.swap(one, other);
            }
        }
        let mut operands = vec![Expr::var(left, machine.source.clone())];
        for (at, ty) in from.into_iter().zip(&machine.carried) {
            operands.push(if self.rng.chance(35) {
                Expr::var(&names[at], ty.clone())
            } else {
                self.step(ty, &names[at], scope, 2)
            });
        }
        let next = self.rng.pick(&machine.names).clone();
        Expr::new(machine.result.clone(), Kind::Call(next, operands))
    }

    /// Down a list of bytes, a word's at a time, and what is left at the end
    /// a byte at a time or not at all.
    pub(super) fn walk_by_bytes(&mut self, name: String) -> (Helper, Vec<Parameter>) {
        let word = *self.rng.pick(&[Word::U16, Word::U32, Word::U64]);
        let result = self.types().any(1);
        let mut clauses = vec![self.words_front(&name, word, &result)];
        if self.rng.chance(50) {
            clauses.push(self.words_front(&name, Word::U8, &result));
        }
        let end = self.name("a");
        clauses.push(Clause {
            patterns: vec![Pattern::Wildcard, Pattern::Bind(end.clone())],
            guard: None,
            body: Expr::var(&end, result.clone()),
        });
        let parameters = vec![Ty::list(BYTE), result.clone()];
        let callers = parameters.iter().cloned().map(Parameter::Value).collect();
        let helper = Helper {
            name,
            parameters,
            result,
            clauses,
        };
        (helper, callers)
    }

    /// The clause for a list that begins with a `word`'s bytes.
    fn words_front(&mut self, name: &str, word: Word, result: &Ty) -> Clause {
        let taken: Vec<String> = (0..word.bits() / 8).map(|_| self.name("e")).collect();
        let (left, carried, value) = (self.name("t"), self.name("a"), self.name("b"));
        let bytes = taken.iter().map(|name| Expr::var(name, BYTE)).collect();
        let read = Self::word_of_bytes(word, self.rng.chance(50));
        let read = Expr::apply(Ty::Word(word), read, bytes);
        let scope = self
            .enter_loop(&Scope::default())
            .with(&value, &Ty::Word(word));
        let next = self.step(result, &carried, &scope, 3);
        let again = vec![Expr::var(&left, Ty::list(BYTE)), next];
        let again = Expr::new(result.clone(), Kind::Call(name.to_owned(), again));
        let front = Pattern::List(ListPattern {
            front: taken.into_iter().map(Pattern::Bind).collect(),
            rest: Some(Box::new(Pattern::Bind(left))),
            back: Vec::new(),
        });
        Clause {
            patterns: vec![front, Pattern::Bind(carried)],
            guard: None,
            body: block(vec![(Pattern::Bind(value), read)], again),
        }
    }
}

fn patterns(first: Pattern, names: &[String]) -> Vec<Pattern> {
    std::iter::once(first)
        .chain(names.iter().cloned().map(Pattern::Bind))
        .collect()
}
