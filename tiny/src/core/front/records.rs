// A closed record has one word per field in declaration order.
use super::{Arg, Front, Value};
use crate::{
    Inst,
    check::{INT, LONGS, RECORD, U64, WORDS},
    native::ARG_NAT,
};
use faun_syntax::lex::Kind::{Colon, Comma, Dot, Ident, LBrace, RBrace, Star};

impl<'a> Front<'a, '_> {
    pub(super) fn record(&mut self, next: u16) -> Option<Value> {
        self.take(LBrace)?;
        let fields = &self.frame.file.fields;
        if fields.is_empty() {
            return None;
        }
        let mut values = [None; 14];
        while self.kind() != RBrace {
            if self.take(Star).is_some() {
                let source = self.typed(RECORD, next)?;
                for (i, value) in values[..fields.len()].iter_mut().enumerate() {
                    value.get_or_insert_with(|| self.ssa.field(source, i));
                }
                self.take(Comma);
                break;
            }
            let name = self.take(Ident)?;
            let i = fields.iter().position(|f| f.0 == name)?;
            if self.take(Colon).is_none() {
                self.frame.at -= 1; // A shorthand field reads the local of the same name.
            }
            let (v, t) = self.expr(next)?;
            if !(fields[i].1 == U64 && matches!(t, INT | crate::check::NAT)) {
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
        let mask = fields.iter().rev().fold(0, |bits, &(_, t)| {
            2 * bits + i64::from(matches!(t, WORDS..=LONGS))
        });
        let bitmap = self.ssa.bind(Inst::Num(mask));
        let bytes = self
            .ssa
            .bind(Inst::Num(24 + 8 * i64::try_from(fields.len()).ok()?));
        let dst = self.ssa.call(ARG_NAT + 26, &[bitmap, bytes]);
        for (i, value) in values.into_iter().take(fields.len()).enumerate() {
            let at = self.ssa.bind(Inst::Num(i64::try_from(i).ok()?));
            self.ssa.store(dst, at, value?);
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
        Some((self.ssa.field(v, i), fields[i].1))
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
            self.available(name, self.frame.outer)?;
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
