//! Store a linked list as an array.
//!
//! `Numbers : [End, Link(U32, Numbers)]` has the shape of a list. A cell for each
//! number takes an allocation, and each step of a loop follows a pointer. As a list
//! the numbers are side by side, and a list with one owner grows in place.
//!
//! But if the program still uses the numbers after it adds one, a list needs a copy.
//! A cell can share them. So every `Link(x, rest)` must be a step of a loop that is
//! then done with `rest`.
use super::{Front, Value};
use crate::{
    check::{BOOL, END_LIST, ERRORS, TEXT, TEXTS, Ty, U32, list_of},
    index::{Constructor, Def, Index},
    ssa::{Bin, Val},
};
use faun_syntax::lex::{
    Kind::{
        self, Arrow, Bar, CallParen, Comma, Eq, Ident, KwElse, KwIf, KwIs, KwThen, Number,
        TypeIdent,
    },
    Token,
};
use std::ops::Range;

/// The constructor that adds an item, and which of its fields is the rest.
fn shape<'f, 'a>(all: &'f [Constructor<'a>]) -> Option<(&'f Constructor<'a>, usize)> {
    let c = match all {
        [end, c] | [c, end] if end.fields.is_empty() => c,
        _ => return None,
    };
    let [a, b] = [0, 1].map(|i| c.fields.get(i) == Some(&c.ty));
    (c.fields.len() == 2 && a != b && c.names.is_empty()).then_some((c, usize::from(b)))
}

/// The tokens of a function, to see how it uses a constructor.
struct Uses<'f> {
    source: &'f str,
    tokens: &'f [Token],
}

impl Uses<'_> {
    fn is(&self, i: usize, name: &str) -> bool {
        self.tokens[i].text(self.source) == name
    }

    fn kind(&self, i: usize) -> Kind {
        self.tokens.get(i).map_or(Kind::Eof, |t| t.kind)
    }

    /// The token that closes what the one at `i` opens.
    fn closing(&self, i: usize) -> Option<usize> {
        super::pairs::closing(&self.tokens[i..]).map(|n| i + n)
    }

    /// The heads of the clauses, such as `merge(left, End)`.
    fn heads(&self) -> Vec<usize> {
        let (mut depth, mut heads) = (0, vec![0]);
        for i in 1..self.tokens.len() {
            let before = self.kind(i - 1);
            depth += i32::from(before.is_opening()) - i32::from(before.is_closing());
            let ends = before.is_closing() || matches!(before, Ident | TypeIdent | Number);
            if depth == 0 && ends && self.calls(i) {
                heads.push(i);
            }
        }
        heads
    }

    /// Whether the function's own name and arguments are here.
    fn calls(&self, i: usize) -> bool {
        self.kind(i + 1) == CallParen && self.is(i, self.tokens[0].text(self.source))
    }

    /// Whether each `Link(x, rest)` in the function is a step of a loop that is then
    /// done with `rest`. That is field `at` of the constructor `link`.
    fn consume(&self, link: &str, at: usize) -> bool {
        if !self.tokens.iter().any(|t| t.text(self.source) == link) {
            return true;
        }
        let heads = self.heads();
        let calls = (0..self.tokens.len()).filter(|&i| self.calls(i)).count();
        let ends = heads.iter().skip(1).copied().chain([self.tokens.len()]);
        heads.iter().zip(ends).all(|(&head, end)| {
            let clause = Uses {
                source: self.source,
                tokens: &self.tokens[head..end],
            };
            clause.steps(link, at, calls > heads.len()) == Some(true)
        })
    }

    fn steps(&self, link: &str, at: usize, recursive: bool) -> Option<bool> {
        let body = match self.kind(1) {
            CallParen => self
                .tokens
                .iter()
                .position(|t| matches!(t.kind, Arrow | KwThen))?,
            _ => 1,
        };
        for i in (body..self.tokens.len()).filter(|&i| self.is(i, link)) {
            // `xs.map(Link)` can do anything.
            if self.kind(i + 1) != CallParen {
                return Some(false);
            }
            let close = self.closing(i + 1)?;
            if self.in_pattern(i, close) {
                continue;
            }
            let mut depth = 0;
            let comma = (i + 2..close).find(|&k| {
                let kind = self.kind(k);
                depth += i32::from(kind.is_opening()) - i32::from(kind.is_closing());
                depth == 0 && kind == Comma
            })?;
            let rest = if at == 0 {
                i + 2..comma
            } else {
                comma + 1..close
            };
            let fresh = self.is_last(body..i, rest, recursive);
            if !fresh {
                return Some(false);
            }
        }
        Some(true)
    }

    /// Whether the list in `rest` is new, or else a loop is done with it. `before` is
    /// what comes before the constructor.
    fn is_last(&self, before: Range<usize>, rest: Range<usize>, recursive: bool) -> bool {
        match self.tokens[rest.clone()] {
            [t] if t.kind == Ident => {
                let name = t.text(self.source);
                let lambda = self.lambda(before.clone());
                let named = |k| self.is(k, name);
                let bound = |k| lambda.as_ref().is_some_and(|l| l.contains(&k));
                let used = before
                    .clone()
                    .any(|k| named(k) && !bound(k) && !self.in_pattern(k, k));
                let repeats = lambda.clone().map_or(recursive, |mut l| l.any(named));
                repeats && !used && !self.in_condition(before) && !self.reads(rest.end, name)
            }
            [t] => t.kind == TypeIdent,
            ref more => more.iter().any(|t| t.kind.is_opening()),
        }
    }

    /// Whether the constructor from `i` to `close` is in a pattern. `is` comes before
    /// one, or `then`, `if` or `=` after it.
    fn in_pattern(&self, mut i: usize, mut close: usize) -> bool {
        loop {
            if self.kind(i - 1) == KwIs || matches!(self.kind(close + 1), KwThen | KwIf | Eq) {
                return true;
            }
            let mut depth = 0;
            let around = (0..i).rev().find(|&k| {
                let kind = self.kind(k);
                depth += i32::from(kind.is_opening()) - i32::from(kind.is_closing());
                depth > 0 || depth == 0 && matches!(kind, KwThen | KwElse | Eq | Arrow)
            });
            match around.filter(|&k| self.kind(k).is_opening()) {
                Some(open) if self.closing(open).is_some() => {
                    close = self.closing(open).unwrap();
                    i = open - usize::from(self.kind(open) == CallParen);
                }
                _ => return false,
            }
        }
    }

    /// The tokens before the end of `body` that aren't in brackets which close before
    /// it, from the last one.
    fn around(&self, body: Range<usize>) -> impl Iterator<Item = (usize, Kind)> {
        let mut depth = 0;
        body.rev().filter_map(move |k| {
            let kind = self.kind(k);
            if kind.is_closing() {
                depth += 1;
                return None;
            }
            if kind.is_opening() && depth > 0 {
                depth -= 1;
                return None;
            }
            (depth == 0).then_some((k, kind))
        })
    }

    /// Whether the end of `body` is in the condition of an `if`.
    fn in_condition(&self, body: Range<usize>) -> bool {
        let mut words = self.around(body).map(|(_, kind)| kind);
        words.find(|k| matches!(k, KwIf | KwThen | KwElse)) == Some(KwIf)
    }

    /// The parameters of the lambda around the end of `body`, if there is one. A
    /// traversal passes it the list so far.
    fn lambda(&self, body: Range<usize>) -> Option<Range<usize>> {
        let mut other = false;
        let (bar, _) = self.around(body.clone()).find(|&(_, kind)| {
            other = !kind.is_opening() && (other || kind == Comma);
            !other && kind == Bar
        })?;
        let start = (body.start..bar).rev().find(|&k| self.kind(k) == Bar)?;
        Some(start + 1..bar)
    }

    /// Whether something after `start` reads `name`. Another arm of the same branch
    /// doesn't count.
    fn reads(&self, start: usize, name: &str) -> bool {
        // Conditions that started after `start`, and whether another arm has begun.
        let (mut depth, mut tests, mut other) = (0, 0, false);
        for i in start..self.tokens.len() {
            let kind = self.kind(i);
            depth += i32::from(kind.is_opening()) - i32::from(kind.is_closing());
            if depth < 0 {
                (depth, tests, other) = (0, 0, false);
            } else if depth == 0 {
                match kind {
                    KwIf => tests += 1,
                    KwThen | KwElse if tests == 0 => other = true,
                    KwElse => tests -= 1,
                    _ => (),
                }
            }
            if !other && self.is(i, name) {
                return true;
            }
        }
        false
    }
}

impl<'a> Front<'a, '_> {
    /// Find the types to store as lists.
    pub(super) fn find_chains(&mut self) {
        for file in &self.files[1..self.sources] {
            for all in file.constructors.chunk_by(|a, b| a.ty == b.ty) {
                let Some((c, rest)) = shape(all) else {
                    continue;
                };
                let item = c.fields[1 - rest];
                let holds = matches!(item, TEXT..ERRORS | TEXTS..=END_LIST);
                let list = list_of(item).filter(|_| holds && !self.types.is_generic(item));
                if let Some(list) = list
                    && file
                        .functions()
                        .iter()
                        .all(|d| consumed(file, *d, c.name, rest))
                {
                    self.types.add_chain(c.ty, list);
                }
            }
        }
    }

    /// Whether a value of a type that is stored as a list has the constructor `c`.
    pub(super) fn has_link(&mut self, v: Val, c: &Constructor<'a>) -> Option<Val> {
        self.types.chain(c.ty)?;
        let (size, zero) = (self.bound(v), self.ssa.int(0));
        let op = if c.fields.is_empty() {
            Bin::Eq
        } else {
            Bin::Ne
        };
        Some(self.ssa.binary(op, size, zero, BOOL))
    }

    /// The index of its constructor.
    pub(super) fn link_index(&mut self, v: Val, t: Ty) -> Option<Val> {
        self.types.chain(t)?;
        let last = self.constructors(t).nth(1)?;
        let test = self.has_link(v, last)?;
        Some(self.ssa.binary(Bin::To, test, test, U32))
    }

    /// Field `i` of an item, or the items after it.
    pub(super) fn link_field(&mut self, v: Val, i: usize, t: Ty) -> Option<Val> {
        let owner = self.ssa.ssa().repr[v.index()].ty();
        let list = self.types.chain(owner)?;
        if t == owner {
            let one = self.ssa.int(1);
            return Some(self.ssa.suffix(v, one, t));
        }
        debug_assert!(i == 1 || i == 2);
        let start = self.ssa.int(0);
        Some(self.read((v, list), start)?.0)
    }

    /// Add an item to the rest, or make an empty list.
    pub(super) fn link(&mut self, c: &Constructor<'a>, fields: &[Value]) -> Option<Val> {
        let list = self.types.chain(c.ty)?;
        let &[a, b] = fields else {
            return Some(self.ssa.literal([], c.ty));
        };
        let (item, rest) = if c.fields[0] == c.ty { (b, a) } else { (a, b) };
        let item = (item.0, self.types.item(list)?);
        let made = self.cons(item, rest.0, list)?;
        self.ssa.refine(made, c.ty);
        Some(made)
    }
}

fn consumed(file: &Index<'_>, d: Def, link: &str, rest: usize) -> bool {
    let uses = Uses {
        source: file.source,
        tokens: &file.tokens[d.start()..d.end()],
    };
    uses.consume(link, rest)
}

#[test]
fn choose_which_linked_lists_to_store_as_lists() {
    let listed = |function: &str| {
        let text = format!(
            "L : [End, Link(Nat, L)]\n{function}\nsize : (L, Nat) -> Nat\nsize(End, n) -> n\nsize(Link(_, r), n) -> size(r, n + 1)\nmain!(h) -> h.exit!(U8.wrap(size(f(Link(h.args!().size(), End), 9), 0)))"
        );
        let program = crate::verify::build("main.fn", &text).unwrap();
        let mut code = program.functions.values().flat_map(|f| &f.code);
        !code.any(|c| {
            matches!(
                c.1,
                crate::ssa::Inst::Field(..) | crate::ssa::Inst::Record(_)
            )
        })
    };
    for list in [
        "f : (L, Nat) -> L\nf(xs, 0) -> xs\nf(xs, n) -> f(Link(n, xs), n - 1)",
        "f : (L, Nat) -> L\nf(End, _) -> End\nf(Link(x, r), n) -> Link(x + n, f(r, n))",
        "f : (L, Nat) -> L\nf(End, n) -> Link(n, End)\nf(Link(x, r), n) -> if x > n then Link(n, r) else f(r, n)",
        "f : (L, Nat) -> L\nf(xs, n) -> List.range(n).fold(xs, |ys, i| Link(i, ys))",
    ] {
        assert!(listed(list), "{list}");
    }
    for cells in [
        // No loop adds the item.
        "f : (L, Nat) -> L\nf(xs, n) -> Link(n, xs)",
        // The next item goes before the same list.
        "f : (L, Nat) -> L\nf(xs, 0) -> xs\nf(xs, n) -> if size(f(Link(n, xs), n - 1), 0) > 3 then xs else End",
        "f : (L, Nat) -> L\nf(xs, n) -> List.range(n).map(|i| Link(i, xs)).first().ok_or(End)",
    ] {
        assert!(!listed(cells), "{cells}");
    }
}
