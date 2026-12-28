// A closed record has one word per field in declaration order.
use super::{Arg, Front, Value};
use crate::{
    check::{END_LIST, END_RECORD, RECORD, RECORDS, STRIDE, TEXT, TEXTS, Ty, WORDS},
    ssa::{Host, Val, narrow, wide},
};
use faun_syntax::lex::Kind::{Colon, Comma, Dot, Ident, LBrace, RBrace, Star};

// One nibble per field. Low bits count list layers, bit 3 ends in a record.
pub(super) fn shape(t: Ty) -> i64 {
    match t {
        TEXT | crate::check::TRY_WORDS => 1,
        TEXTS => 2,
        RECORD..=END_RECORD | crate::check::TRY_RECORD..=crate::check::LAST => 8,
        WORDS..=END_LIST => {
            let n = t - WORDS;
            i64::from(1 + n / STRIDE) + if n % STRIDE >= RECORDS - WORDS { 8 } else { 0 }
        }
        _ => 0,
    }
}

impl<'a> Front<'a, '_> {
    pub(super) fn check_context(&mut self, (v, t): Value, result: Ty) -> Option<Value> {
        if let Some(record) = self.frame.narrow {
            (v == record && matches!(t, RECORD..=END_RECORD) && self.types.root(result) == t)
                .then_some(())?;
        }
        Some((v, self.contextual_list((v, t), result)?))
    }

    pub(super) fn record(&mut self, next: u16, owner: Option<Ty>) -> Option<Value> {
        self.take(LBrace)?;
        let mut values = [("", (Val::new(0), 0)); 14];
        let mut count = 0;
        let mut spread = None;
        while self.kind() != RBrace {
            if self.take(Star).is_some() {
                let (v, t) = self.expr(next)?;
                spread = Some((v, self.types.root(t)));
                self.take(Comma);
                break;
            }
            let name = self.take(Ident)?;
            if values[..count].iter().any(|x| x.0 == name) {
                return None;
            }
            if self.take(Colon).is_none() {
                self.frame.at -= 1;
            }
            *values.get_mut(count)? = (name, self.expr(next)?);
            count += 1;
            if self.take(Comma).is_none() {
                break;
            }
        }
        self.take(RBrace)?;
        let values = &values[..count];
        let file = self.frame.file;
        let ty = match (owner, spread) {
            (Some(t), None) | (None, Some((_, t))) => t,
            (Some(_), Some(_)) => return None,
            (None, None) => {
                let mut layouts = file.records.iter().enumerate().filter(|(i, fields)| {
                    fields.len() == count
                        && !file
                            .methods
                            .iter()
                            .any(|m| m.ty == file.record_base + narrow(*i))
                        && fields.iter().all(|f| values.iter().any(|v| v.0 == f.0))
                });
                let (i, _) = layouts.next()?;
                if layouts.next().is_some() {
                    return None;
                }
                file.record_base + narrow(i)
            }
        };
        let fields = self.fields(ty)?;
        let mask = fields
            .iter()
            .rev()
            .fold(0, |bits, &(_, t)| 16 * bits + shape(t));
        let bitmap = self.ssa.int(mask);
        let bytes = self.ssa.int(24 + 8 * i64::try_from(fields.len()).ok()?);
        let dst = self.ssa.host(Host::RecordAlloc, &[bitmap, bytes], ty);
        for (i, &(name, t)) in fields.iter().enumerate() {
            let value = if let Some(&(_, (v, u))) = values.iter().find(|x| x.0 == name) {
                let field = self.contextual_list((v, u), t)?;
                if field != u && owner.is_none() && spread.is_none() {
                    (*self.frame.narrow.get_or_insert(dst) == dst).then_some(())?;
                }
                self.types.argument(field, t)?;
                count -= 1;
                v
            } else {
                self.project_slot(spread?.0, i, t)
            };
            let at = self.ssa.int(i64::try_from(i).ok()?);
            self.ssa.store(dst, at, value);
        }
        (count == 0).then_some((dst, ty))
    }

    pub(super) fn fields(&self, t: Ty) -> Option<&'a [(&'a str, Ty)]> {
        self.files.iter().find_map(|file| {
            file.records
                .get(wide(t.checked_sub(file.record_base)?))
                .map(Vec::as_slice)
        })
    }

    pub(super) fn project(&mut self, v: Val, t: Ty, next: u16) -> Option<Value> {
        self.take(Dot)?;
        let name = self.take(Ident)?;
        if self.take(faun_syntax::lex::Kind::CallParen).is_some() {
            let method = self.frame.file.methods.iter().find(|m| m.ty == t)?;
            return self.call(*method.names.get(name)?, Some((v, t)), next);
        }
        self.field(v, t, name)
    }

    fn field(&mut self, v: Val, t: Ty, name: &str) -> Option<Value> {
        let fields = self.fields(t)?;
        let i = fields.iter().position(|f| f.0 == name)?;
        let ty = fields[i].1;
        Some((self.project_slot(v, i, ty), ty))
    }

    fn project_slot(&mut self, v: Val, i: usize, ty: Ty) -> Val {
        if v == self.frame.state {
            Val::new(self.frame.arity + i)
        } else {
            self.ssa.field(v, i, ty)
        }
    }

    pub(super) fn record_pattern(&mut self, (v, t): Value) -> Option<()> {
        let t = self.types.root(t);
        self.take(LBrace)?;
        let base = self.locals.len();
        let mut seen = 0u16;
        while self.kind() != RBrace {
            if self.take(Star).is_some() {
                self.take(RBrace)?;
                return Some(());
            }
            let name = self.take(Ident)?;
            let bit = 1 << self.fields(t)?.iter().position(|f| f.0 == name)?;
            (seen & bit == 0).then_some(())?;
            seen |= bit;
            let (field, ty) = self.field(v, t, name)?;
            let name = if self.take(Colon).is_some() {
                self.take(Ident)?
            } else {
                name
            };
            self.available(name, self.frame.outer)?;
            if self.locals[base..].iter().any(|f| f.0 == name) {
                return None;
            }
            self.locals.push((name, Arg::Data(ty), field));
            if self.take(Comma).is_none() {
                break;
            }
        }
        self.take(RBrace)?;
        (self.locals.len() - base == self.fields(t)?.len()).then_some(())
    }
}
