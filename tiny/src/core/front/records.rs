// A closed record has one word per field in declaration order.
use super::{Arg, Front, Value, loops::REPEAT_WORD};
use crate::{
    Inst,
    check::{INT, RECORD, U64},
};
use faun_syntax::lex::Kind::{Colon, Comma, Dot, Ident, LBrace, RBrace, Star};

impl<'a, const DIRECT: bool> Front<'a, '_, DIRECT> {
    pub(super) fn record_space(&mut self) -> Option<usize> {
        let n = self.frame.file.fields.len();
        let zero = self.ssa.bind(Inst::Num(0));
        let count = self.ssa.bind(Inst::Num(i64::try_from(n).ok()?));
        Some(self.ssa.bind(Inst::Call(REPEAT_WORD, vec![zero, count])))
    }

    pub(super) fn record(&mut self, next: u16, dest: Option<usize>) -> Option<Value> {
        self.take(LBrace)?;
        let fields = &self.frame.file.fields;
        if fields.is_empty() {
            return None;
        }
        let mut values = vec![None; fields.len()];
        while self.kind() != RBrace {
            let name = self.take(Ident)?;
            let i = fields.iter().position(|f| f.0 == name)?;
            if self.take(Colon).is_none() {
                self.frame.at -= 1; // A shorthand field reads the local of the same name.
            }
            let (v, t) = self.expr(0, next)?;
            if !(fields[i].1 == U64 && t == INT) {
                self.types.unify(fields[i].1, t)?;
            }
            if values[i].replace(v).is_some() {
                return None;
            }
            if self.take(Comma).is_none() {
                break;
            }
        }
        self.take(RBrace)?;
        // Evaluate every field before overwriting the previous fold state.
        let dst = match dest {
            Some(dst) => dst,
            None => self.record_space()?,
        };
        for (i, value) in values.into_iter().enumerate() {
            let at = self.ssa.bind(Inst::Num(i64::try_from(i).ok()?));
            self.ssa.bind(Inst::Store(dst, at, value?));
        }
        Some((dst, RECORD))
    }

    pub(super) fn project(&mut self, v: usize) -> Option<Value> {
        self.take(Dot)?;
        let name = self.take(Ident)?;
        self.field(v, name)
    }

    fn field(&mut self, v: usize, name: &str) -> Option<Value> {
        let fields = &self.frame.file.fields;
        let i = fields.iter().position(|f| f.0 == name)?;
        Some((self.ssa.bind(Inst::Field(v, i)), fields[i].1))
    }

    pub(super) fn record_pattern(&mut self, (v, t): Value) -> Option<()> {
        self.types.unify(t, RECORD)?;
        self.take(LBrace)?;
        let base = self.locals.len();
        while self.kind() != RBrace {
            if self.take(Star).is_some() {
                self.take(RBrace)?;
                return Some(());
            }
            let name = self.take(Ident)?;
            let (field, ty) = self.field(v, name)?;
            if self.locals[base..].iter().any(|f| f.0 == name) {
                return None;
            }
            self.locals.push((name, Arg::Data(ty), field));
            if self.take(Comma).is_none() {
                break;
            }
        }
        self.take(RBrace)?;
        (self.locals.len() - base == self.frame.file.fields.len()).then_some(())
    }
}
