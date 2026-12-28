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
        TEXT => 1,
        TEXTS => 2,
        RECORD..=END_RECORD => 8,
        WORDS..=END_LIST => {
            let n = t - WORDS;
            i64::from(1 + n / STRIDE) + if n % STRIDE >= RECORDS - WORDS { 8 } else { 0 }
        }
        _ => 0,
    }
}

impl<'a> Front<'a, '_> {
    pub(super) fn record(&mut self, next: u16) -> Option<Value> {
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
        let ty = match spread {
            Some((_, t)) => t,
            None => {
                let mut layouts = file.records.iter().enumerate().filter(|(_, fields)| {
                    fields.len() == count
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
        let dst = self.ssa.host(Host::RecordAlloc, &[bitmap], ty);
        for (i, &(name, t)) in fields.iter().enumerate() {
            let value = if let Some(&(_, (v, u))) = values.iter().find(|x| x.0 == name) {
                self.types.argument(u, t)?;
                count -= 1;
                v
            } else {
                self.ssa.field(spread?.0, i, t)
            };
            let at = self.ssa.int(i64::try_from(i).ok()?);
            self.ssa.store(dst, at, value);
        }
        (count == 0).then_some((dst, ty))
    }

    fn fields(&self, t: Ty) -> Option<&'a [(&'a str, Ty)]> {
        self.files.iter().find_map(|file| {
            file.records
                .get(wide(t.checked_sub(file.record_base)?))
                .map(Vec::as_slice)
        })
    }

    pub(super) fn project(&mut self, v: Val, t: Ty) -> Option<Value> {
        self.take(Dot)?;
        let name = self.take(Ident)?;
        self.field(v, t, name)
    }

    fn field(&mut self, v: Val, t: Ty, name: &str) -> Option<Value> {
        let fields = self.fields(t)?;
        let i = fields.iter().position(|f| f.0 == name)?;
        let ty = fields[i].1;
        Some((self.ssa.field(v, i, ty), ty))
    }

    pub(super) fn record_pattern(&mut self, (v, t): Value) -> Option<()> {
        let t = self.types.root(t);
        self.take(LBrace)?;
        let base = self.locals.len();
        while self.kind() != RBrace {
            if self.take(Star).is_some() {
                self.take(RBrace)?;
                return Some(());
            }
            let name = self.take(Ident)?;
            self.available(name, self.frame.outer)?;
            let (field, ty) = self.field(v, t, name)?;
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
