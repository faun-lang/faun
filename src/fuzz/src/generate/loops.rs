//! Loops that are no plain fold: ones that stop at an error, that return
//! every step's value or a state beside a list, that run a number of times,
//! and those that write bytes and texts or read words out of bytes.

use super::{DEEPEST_LOOP, Generator, Scope};
use crate::program::{Binding, Expr, Kind, Line, Pattern, Ty, Word};

const BYTE: Ty = Ty::Word(Word::U8);

/// A loop's lambda, whose parameters are the names given.
fn lambda(parameters: Vec<String>, body: Expr) -> Expr {
    let parameters = parameters.into_iter().map(Pattern::Bind).collect();
    Expr::new(body.ty.clone(), Kind::Lambda(parameters, Box::new(body)))
}

pub(super) fn block(lines: Vec<(Pattern, Expr)>, result: Expr) -> Expr {
    let lines = lines
        .into_iter()
        .map(|(pattern, value)| Line::Bind(Binding { pattern, value }))
        .collect();
    Expr::new(result.ty.clone(), Kind::Block(lines, Box::new(result)))
}

impl Generator {
    /// A loop whose result is a `ty`, where one of these fits it.
    pub(super) fn looped(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Option<Expr> {
        if scope.loops >= DEEPEST_LOOP || matches!(ty, Ty::Fault) {
            return None;
        }
        let depth = depth - 1;
        match ty {
            Ty::Word(word) if *word != Word::U8 && self.rng.chance(60) => {
                Some(self.word_from_bytes(*word, scope, depth))
            }
            Ty::Str if self.rng.chance(60) => {
                let bytes = self.bytes_written(scope, depth);
                let missing = Expr::new(Ty::Str, Kind::Text(self.text()));
                let template = "Str.from_utf8({0}).ok_or({1})";
                Some(Expr::apply(Ty::Str, template, vec![bytes, missing]))
            }
            Ty::List(element) if **element == BYTE && self.rng.chance(60) => {
                Some(self.bytes_written(scope, depth))
            }
            Ty::Result(value) if self.rng.chance(80) => {
                Some(self.fold_that_fails(value, scope, depth))
            }
            Ty::List(element) if self.rng.chance(40) => {
                Some(self.running_fold(element, scope, depth))
            }
            Ty::List(element) if self.rng.chance(60) => {
                Some(self.mapped_with_state(element, scope, depth))
            }
            _ => Some(self.repeated(ty, scope, depth)),
        }
    }

    /// A list of some type to walk.
    fn walked(&mut self, scope: &Scope, depth: usize) -> (Expr, Ty) {
        let element = self.types().element();
        let list = self.expr(&Ty::list(element.clone()), scope, depth);
        (list, element)
    }

    fn fold_that_fails(&mut self, value: &Ty, scope: &Scope, depth: usize) -> Expr {
        let ty = Ty::result(value.clone());
        let (list, element) = self.walked(scope, depth);
        let start = self.expr(value, scope, depth).typed(&self.types);
        let (carried, each) = (self.name("a"), self.name("x"));
        let inner = self.enter_loop(scope).with(&each, &element);
        let body = self.leaving(&ty, &inner, |generator, scope| {
            let next = generator.step(value, &carried, scope, depth);
            Expr::new(ty.clone(), Kind::Construct("Ok".to_owned(), vec![next]))
        });
        let step = lambda(vec![carried, each], body);
        let template = "{0}.try_fold({1}, {2})";
        Expr::apply(ty.clone(), template, vec![list, start, step])
    }

    fn running_fold(&mut self, element: &Ty, scope: &Scope, depth: usize) -> Expr {
        let (list, each_ty) = self.walked(scope, depth);
        let start = self.expr(element, scope, depth).typed(&self.types);
        let (carried, each) = (self.name("a"), self.name("x"));
        let inner = self.enter_loop(scope).with(&each, &each_ty);
        let next = self.step(element, &carried, &inner, depth);
        let step = lambda(vec![carried, each], next);
        let template = "{0}.running_fold({1}, {2})";
        Expr::apply(Ty::list(element.clone()), template, vec![list, start, step])
    }

    /// The list a walk with a state returns: beside the state it ends in, or
    /// without it.
    fn mapped_with_state(&mut self, element: &Ty, scope: &Scope, depth: usize) -> Expr {
        let (list, each_ty) = self.walked(scope, depth);
        let state = self.types().element();
        let start = self.expr(&state, scope, depth).typed(&self.types);
        let (carried, each) = (self.name("a"), self.name("x"));
        let inner = self.enter_loop(scope).with(&each, &each_ty);
        let next = self.step(&state, &carried, &inner, depth);
        let seeing = if state.is_flat() {
            inner.with(&carried, &state)
        } else {
            inner
        };
        let made = self.expr(element, &seeing, depth.min(2));
        let both = Ty::Tuple(vec![state.clone(), element.clone()]);
        let body = Expr::new(both, Kind::Tuple(vec![next, made]));
        let step = lambda(vec![carried, each], body);
        let returned = Ty::Tuple(vec![state, Ty::list(element.clone())]);
        let template = "{0}.map_with_state({1}, {2})";
        let walk = Expr::apply(returned, template, vec![list, start, step]);
        let made = self.name("m");
        let pattern = Pattern::Tuple(vec![Pattern::Wildcard, Pattern::Bind(made.clone())]);
        block(
            vec![(pattern, walk)],
            Expr::var(&made, Ty::list(element.clone())),
        )
    }

    fn repeated(&mut self, ty: &Ty, scope: &Scope, depth: usize) -> Expr {
        let count = self.count(scope, depth);
        let start = self.expr(ty, scope, depth).typed(&self.types);
        let carried = self.name("a");
        let inner = self.enter_loop(scope);
        let next = self.step(ty, &carried, &inner, depth);
        let step = lambda(vec![carried], next);
        Expr::apply(ty.clone(), "{0}.times({1}, {2})", vec![count, start, step])
    }

    /// A list of bytes a loop writes: one each turn, a word's or a text's.
    fn bytes_written(&mut self, scope: &Scope, depth: usize) -> Expr {
        let bytes = Ty::list(BYTE);
        let (list, element) = if self.rng.chance(50) {
            self.walked(scope, depth)
        } else {
            let count = self.count(scope, depth);
            let range = Expr::apply(Ty::list(Ty::Nat), "List.range({0})", vec![count]);
            (range, Ty::Nat)
        };
        let start = if self.rng.chance(60) {
            Expr::least(&bytes, &self.types)
        } else {
            self.expr(&bytes, scope, depth)
        };
        let (carried, each) = (self.name("a"), self.name("x"));
        let inner = self.enter_loop(scope).with(&each, &element);
        let so_far = Expr::var(&carried, bytes.clone());
        let next = match self.rng.below(5) {
            0 | 1 => {
                let byte = self.expr(&BYTE, &inner, depth);
                Expr::apply(bytes.clone(), "{0}.append({1})", vec![so_far, byte])
            }
            2 => {
                let text = self.expr(&Ty::Str, &inner, depth.min(2));
                let template = "{0}.concat({1}.to_utf8())";
                Expr::apply(bytes.clone(), template, vec![so_far, text])
            }
            _ => {
                let word = *self.rng.pick(&[Word::U16, Word::U32, Word::U64]);
                self.word_appended(so_far, word, &inner, depth)
            }
        };
        let step = lambda(vec![carried, each], next);
        Expr::apply(bytes, "{0}.fold({1}, {2})", vec![list, start, step])
    }

    /// `bytes` with those of a word after them.
    fn word_appended(&mut self, bytes: Expr, word: Word, scope: &Scope, depth: usize) -> Expr {
        let value = self.expr(&Ty::Word(word), scope, depth);
        let names: Vec<String> = (0..word.bits() / 8).map(|_| self.name("b")).collect();
        let tuple = Ty::Tuple(vec![BYTE; names.len()]);
        let template = *self.rng.pick(&["{0}.to_be_bytes()", "{0}.to_le_bytes()"]);
        let taken = Expr::apply(tuple, template, vec![value]);
        let written = if self.rng.chance(50) {
            let parts = names.iter().map(|name| Expr::var(name, BYTE)).collect();
            let list = Expr::new(Ty::list(BYTE), Kind::List(parts));
            Expr::apply(Ty::list(BYTE), "{0}.concat({1})", vec![bytes, list])
        } else {
            names.iter().fold(bytes, |bytes, name| {
                let byte = Expr::var(name, BYTE);
                Expr::apply(Ty::list(BYTE), "{0}.append({1})", vec![bytes, byte])
            })
        };
        let pattern = Pattern::Tuple(names.into_iter().map(Pattern::Bind).collect());
        block(vec![(pattern, taken)], written)
    }

    /// A word read at a position of a list of bytes, often past its end.
    fn word_from_bytes(&mut self, word: Word, scope: &Scope, depth: usize) -> Expr {
        let ty = Ty::Word(word);
        let list = Ty::list(BYTE);
        let bytes = if self.rng.chance(50) {
            self.bytes_written(scope, depth)
        } else {
            self.expr(&list, scope, depth)
        };
        let at = self.index(scope, depth);
        let (held, place) = (self.name("b"), self.name("b"));
        let variables = [Expr::var(&held, list), Expr::var(&place, Ty::Nat)];
        let read = (0..u128::from(word.bits() / 8))
            .map(|offset| {
                let mut operands = variables.to_vec();
                operands.push(Expr::number(Ty::Nat, offset));
                Expr::apply(BYTE, "{0}.get({1} + {2}).ok_or(0)", operands)
            })
            .collect();
        let template = Self::word_of_bytes(word, self.rng.chance(50));
        let lines = vec![(Pattern::Bind(held), bytes), (Pattern::Bind(place), at)];
        block(lines, Expr::apply(ty, template, read))
    }

    /// The call that makes a `word` of its bytes.
    pub(super) const fn word_of_bytes(word: Word, is_big_endian: bool) -> &'static str {
        match (word, is_big_endian) {
            (Word::U8, _) => "{0}",
            (Word::U16, true) => "{T}.of_be_bytes({0}, {1})",
            (Word::U16, false) => "{T}.of_le_bytes({0}, {1})",
            (Word::U32, true) => "{T}.of_be_bytes({0}, {1}, {2}, {3})",
            (Word::U32, false) => "{T}.of_le_bytes({0}, {1}, {2}, {3})",
            (Word::U64, true) => "{T}.of_be_bytes({0}, {1}, {2}, {3}, {4}, {5}, {6}, {7})",
            (Word::U64, false) => "{T}.of_le_bytes({0}, {1}, {2}, {3}, {4}, {5}, {6}, {7})",
        }
    }
}
