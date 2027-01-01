//! Arguments of calls, and names bound to values and to the members of tuples.
use super::{Arg, DefId, Front, Type, Value, boxed::untyped};
use crate::check::{FAILED, HOST, LISTS, NOTHING, NUM, PAIR, RANGE, Ty, integer, numerals};
use crate::ssa::{Inst, Val, wide};
use faun_syntax::lex::Kind::{
    Bar, CallParen, EffectIdent, Eq, Ident, KwIs, LBrace, LBracket, LParen, TypeIdent, Wild,
};
use faun_syntax::lex::Token;

/// The members of one tuple, which has at most eight.
#[derive(Clone, Copy, Default)]
pub(super) struct Few<T> {
    all: [T; 8],
    len: usize,
}

impl<T: Copy + Default> FromIterator<T> for Few<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut few = Self::default();
        for item in items {
            few.all[few.len] = item;
            few.len += 1;
        }
        few
    }
}

impl<T> std::ops::Deref for Few<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.all[..self.len]
    }
}

/// Where the bracket that `tokens` starts with closes.
pub(super) fn closing(tokens: &[Token]) -> Option<usize> {
    closed(tokens, 0)
}

/// Where the outermost of `depth` open brackets closes.
pub(super) fn closed(tokens: &[Token], mut depth: i32) -> Option<usize> {
    tokens.iter().position(|t| {
        depth += i32::from(t.kind.is_opening()) - i32::from(t.kind.is_closing());
        depth == 0
    })
}

/// The number of tokens in what can be the pattern of a binding, or 0.
fn bound(tokens: &[Token]) -> Option<usize> {
    let mut i = 0;
    loop {
        i += match tokens.get(i)?.kind {
            TypeIdent if tokens.get(i + 1)?.kind == CallParen => closing(&tokens[i + 1..])? + 2,
            Ident | Wild | TypeIdent => 1,
            LBrace | LBracket | LParen => closing(&tokens[i..])? + 1,
            _ => return Some(0),
        };
        match tokens.get(i)?.kind {
            Bar | KwIs => i += 1,
            Eq => return Some(i),
            _ => return Some(0),
        }
    }
}

impl Front<'_, '_> {
    /// The members of a tuple, and of the tuples in it, that keep words of their own
    /// where `shape` does.
    pub(super) fn leaves(
        &mut self,
        shape: Value,
        value: Value,
        all: &mut Vec<Value>,
    ) -> Option<()> {
        if !untyped(shape.1) {
            let value = self.agree(shape, value)?;
            all.push(self.typed_as(value, shape.1)?);
            return Some(());
        }
        let shapes = self.made_from(shape)?;
        if self.types.is_never(value.1) {
            for &shape in &*shapes {
                let v = self.ssa.bind(Inst::Num(0), NOTHING);
                self.leaves(shape, (v, NOTHING), all)?;
            }
            return Some(());
        }
        let members = self.members_of(value)?;
        if shapes.len() != members.len() {
            return self.types.fail("expected a tuple of another size");
        }
        for (&shape, &member) in shapes.iter().zip(&*members) {
            self.leaves(shape, member, all)?;
        }
        Some(())
    }

    /// The tuple with the shape of another one that has these leaves.
    pub(super) fn regrouped(
        &mut self,
        shape: Value,
        leaves: &mut impl Iterator<Item = Value>,
    ) -> Option<Value> {
        if !untyped(shape.1) {
            return leaves.next();
        }
        let shapes = self.made_from(shape)?;
        let members = shapes.iter().map(|&shape| self.regrouped(shape, leaves));
        let members: Few<_> = members.collect::<Option<_>>()?;
        self.regroup(shape.1, &members)
    }

    /// Pass a value as argument `i` of a definition. One that names its types
    /// needs a list in place of a range.
    pub(super) fn pass(&mut self, v: Value, def: DefId, i: usize, concrete: bool) -> Option<Arg> {
        if v.1 == HOST {
            return Some(Arg::Data(HOST));
        }
        let v = if concrete { self.materialize(v) } else { v };
        if integer(v.1) && v.1 != NUM {
            self.inputs.push(v.0);
            return Some(Arg::Data(v.1));
        }
        self.accepts(def, i, v)?;
        let v = if self.takes_errors(def, i) {
            if let Some(arg) = self.only_error(v, def)? {
                return Some(arg);
            }
            if self.attempts.sure.contains(&v) {
                self.half(v, true)?
            } else {
                v
            }
        } else {
            v
        };
        let v = self.sent(v, def, i)?;
        let mut t = self.types.root(v.1);
        let mut value = v.0;
        if t >= LISTS {
            (value, t) = self.another(value, t);
        }
        self.inputs.push(value);
        Some(Arg::Data(t))
    }

    /// The error half when `Ok` cannot occur.
    pub(super) fn failed_with(&mut self, v: Value) -> Option<Value> {
        if !self.carries(v) {
            return None;
        }
        let Some(&[value, error]) = self.made_from(v).as_deref() else {
            return None;
        };
        (self.ssa.number(value.0) == Some(-1)).then_some(error)
    }

    /// The argument for a value that is always an error. The type of the value
    /// that it leaves out can stay unknown.
    #[expect(clippy::option_option, reason = "the type of the error can be wrong")]
    fn only_error(&mut self, v: Value, def: DefId) -> Option<Option<Arg>> {
        let d = self.definition(def).1;
        let Some(error) = self.failed_with(v).filter(|_| d.cases() && !d.concrete()) else {
            return Some(None);
        };
        self.inputs.push(v.0);
        let error = self.settle(error.1, NUM)?;
        let error = self.types.layout(error);
        let t = self.types.apply(PAIR, vec![FAILED, error])?;
        Some(Some(Arg::Data(t)))
    }

    /// Whether every value of this type is an error, so that no type is known for
    /// the value of `Ok`.
    pub(super) fn always_fails(&self, t: Ty) -> bool {
        self.valued && self.types.given(t, 0) == Some(FAILED)
    }

    /// Whether a parameter is a generic result whose error has a value.
    fn takes_errors(&self, def: DefId, i: usize) -> bool {
        let (file, d) = self.definition(def);
        let applied = |s: crate::index::Signature<'_>| matches!(s.args[i], Type::Applied(_, 2));
        self.valued && file.signature(d).is_some_and(applied)
    }

    /// Whether a name of the current function refers to a value.
    pub(super) fn has_name(&self, v: Val) -> bool {
        self.locals[self.frame.base..].iter().any(|l| l.2 == v)
    }

    /// Make a named literal again for a function that takes any list, so that a
    /// later use can still decide the numerals in the first one.
    fn another(&mut self, v: Val, t: Ty) -> Value {
        if !self.has_name(v) || !numerals(self.types.layout(t)) {
            return (v, t);
        }
        let other = self.types.again(t);
        self.ssa
            .literal_again(v, other)
            .map_or((v, t), |copy| (copy, other))
    }

    /// Store an argument in the way that the callee reads it.
    fn sent(&mut self, v: Value, def: DefId, i: usize) -> Option<Value> {
        let t = self.types.root(v.1);
        // `Ok(3)` doesn't say how the callee stores an error.
        if t != FAILED && t != crate::check::F64 && !untyped(t) && !self.attempts.sure.contains(&v)
        {
            return Some(v);
        }
        let (file, d) = self.definition(def);
        match file.signature(d) {
            Some(sig) if d.concrete() || matches!(sig.args[i], Type::Data(_)) => {
                let expected = self.resolve(&sig, sig.args[i], None, &mut vec![])?;
                let v = self.decimal(v, expected)?;
                let v = self.like(v, expected)?;
                self.typed_as(v, expected)
            }
            None if t == FAILED
                && let Some(id) = self.heads[def.index()].checked_sub(1) =>
            {
                let at = self.instances[wide(id)].args().start + i;
                let v = match self.args[at] {
                    Arg::Data(t) => self.like(v, t)?,
                    _ => v,
                };
                self.boxed(v)
            }
            _ => self.boxed(v),
        }
    }

    pub(super) fn pattern(&mut self, value: Value) -> Option<()> {
        if self.eat(Wild).is_some() {
            return Some(());
        }
        if self.kind() != Ident {
            return self.certainly(value, false);
        }
        let name = self.take(Ident)?;
        self.available(name, self.frame.outer)?;
        let ty = self.types.root(value.1);
        if !matches!(ty, RANGE | FAILED) {
            self.types.field(ty, true)?;
        }
        self.locals.push((name, Arg::Data(ty), value.0));
        Some(())
    }

    /// Check that a pattern binds each name once.
    pub(super) fn distinct(&mut self, base: usize) -> Option<()> {
        for i in base..self.locals.len() {
            if self.locals[base..i].iter().any(|x| x.0 == self.locals[i].0) {
                return self.types.fail("duplicate binding in a pattern");
            }
        }
        Some(())
    }

    pub(super) fn bindings(&mut self, next: u16) -> Option<()> {
        loop {
            let start = self.frame.at;
            let tokens = &self.frame.tokens[start..];
            let width = bound(tokens)?;
            if width == 0 {
                break;
            }
            self.frame.at += width + 1;
            let first = self.ssa.ssa().code.len();
            // Only what the function returns has the type of its result.
            let mut value = self.part(None, next)?;
            let discard = width == 1 && tokens[0].kind == Wild;
            if !discard && self.types.is_never(value.1) {
                return self
                    .types
                    .fail("nothing runs after this, so it has no value");
            }
            let read = &tokens[width + 1..self.frame.at - start];
            if discard && read.iter().all(|t| t.kind != EffectIdent) {
                self.discard_call(first, value.0);
            }
            let end = self.frame.at;
            let old = self.locals.len();
            self.frame.at = start;
            if width > 1 {
                value = self.resolve_argument(value)?;
                self.certainly(value, true)?;
            } else {
                self.pattern(value)?;
            }
            self.eat(Eq)?;
            self.frame.at = start + 1;
            self.check_updates(old, read)?;
            self.frame.at = end;
        }
        Some(())
    }

    fn check_updates(&mut self, old: usize, read: &[Token]) -> Option<()> {
        for &(name, _, _) in &self.locals[old..] {
            if self.locals[self.frame.outer..old]
                .iter()
                .any(|p| p.0 == name)
                && !self.frame.file.reads(read).any(|n| n == name)
            {
                return self.types.fail(format!("duplicate binding {name}"));
            }
        }
        Some(())
    }

    // Check the call but discard it before ownership counts its tree arguments.
    // An earlier binding can also name the last call, as in x = f(y), _ = x.
    fn discard_call(&mut self, first: usize, result: Val) {
        let code = &self.ssa.ssa().code;
        if code.len() > first
            && let Some(&(v, Inst::Call(..))) = code.last()
            && v == result
        {
            self.ssa.edit().code.pop();
        }
    }
}
