// A closed record has one word per field in declaration order.
use super::{Arg, Front, Value};
use crate::{
    check::{
        EMPTY, END_RECORD, FLAGS, LAST, NAT, NUM, NUMS, RECORD, ROWS, STRIDE, TEXT, TEXTS,
        TRY_BYTES, TRY_INTS, TRY_RECORD, Ty, Types, inner, integer, leaf, numerals, scalar,
    },
    index::Index,
    ssa::{Host, Val, wide},
};
use faun_syntax::lex::Kind::{Colon, Comma, Dot, Ident, LBrace, RBrace, Star};

// One nibble per field. Low bits count list layers, bit 3 ends in a record.
pub(super) fn shape(t: Ty) -> i64 {
    match t {
        TEXT | TRY_INTS..=TRY_BYTES => 1,
        TEXTS => 2,
        RECORD..=END_RECORD | TRY_RECORD..=LAST => 8,
        _ => inner(t).map_or(0, |(list, layers)| {
            i64::from(1 + layers) + if list > FLAGS { 8 } else { 0 }
        }),
    }
}

fn contains(linked: &[bool], t: Ty) -> bool {
    // The rest are generic types.
    matches!(leaf(t), RECORD..=END_RECORD)
        && linked.get(wide(leaf(t) - RECORD)).copied().unwrap_or(true)
}

/// Which record types a loop can't free precisely. The collector frees values
/// that can contain others of their own type.
pub(super) fn linked(files: &[Index<'_>]) -> Vec<bool> {
    let mut linked = vec![false; files.iter().map(|f| f.records.len()).sum()];
    loop {
        let mut changed = false;
        for file in files {
            for c in &file.constructors {
                let generic = file.generics.iter().any(|g| g.0 == c.ty);
                if generic || c.fields.iter().any(|&t| !scalar(t)) {
                    linked[wide(c.ty - RECORD)] = true;
                }
            }
            for (i, fields) in file.records.iter().enumerate() {
                let slot = wide(file.record_base - RECORD) + i;
                if !linked[slot] && fields.iter().any(|f| contains(&linked, f.1)) {
                    linked[slot] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            return linked;
        }
    }
}

impl<'a> Front<'a, '_> {
    pub(super) fn is_linked(&self, t: Ty) -> bool {
        contains(&self.linked, t)
    }

    // What a field holds, or a list in it, with the type that the value alone
    // gives it. The field was declared with type `t`.
    fn holds(&mut self, (v, u): Value, t: Ty) -> Option<Ty> {
        let u = self.types.root(u);
        let declared = leaf(t);
        if t != declared && matches!(u, EMPTY | ROWS) {
            return Some(self.loosen(declared));
        }
        if u == NUM || self.types.undecided(u) {
            integer(t).then_some(())?;
            return Some(self.types.open(u));
        }
        if Types::is_open(u) {
            return (self.types.layout(u) == t).then_some(u);
        }
        self.types.unify(u, t)?;
        if numerals(u) {
            self.items.entry(v).or_insert_with(|| self.types.numeral());
        }
        let link = self.types.root(self.link(v));
        let open = Types::is_open(link) || self.types.undecided(link);
        Some(if open && t != declared {
            link
        } else {
            declared
        })
    }

    // The type of values that haven't been seen yet.
    fn loosen(&mut self, declared: Ty) -> Ty {
        if integer(declared) {
            return self.types.numeral();
        }
        // Constructors name the types of their fields.
        let Some(fields) = self.fields(declared).filter(|f| !f[0].0.is_empty()) else {
            return declared;
        };
        let fields = fields
            .iter()
            .map(|&(_, t)| (self.loosen(leaf(t)), leaf(t)))
            .collect();
        self.types.open_record(declared, fields)
    }

    /// The type of field `i` in a record, and of the numerals in it.
    fn field_type(&mut self, t: Ty, i: usize, declared: Ty) -> (Ty, Ty) {
        let root = self.types.root(t);
        if !Types::is_open(root) {
            return (declared, NUM);
        }
        let link = self.types.open_field(root, i);
        let link = self.types.root(link);
        let Some((list, layers)) = inner(declared) else {
            return (link, NUM);
        };
        let list = if self.types.undecided(link) {
            NUMS
        } else {
            list
        };
        (list + layers * STRIDE, link)
    }

    pub(super) fn record(&mut self, next: u16, owner: Option<Ty>) -> Option<Value> {
        self.eat(LBrace)?;
        let mut values = [("", (Val::new(0), 0)); 14];
        let mut count = 0;
        let mut spread = None;
        while self.kind() != RBrace {
            if self.eat(Star).is_some() {
                let (v, t) = self.expr(next)?;
                spread = Some((v, self.types.root(t)));
                self.take(Comma);
                break;
            }
            let name = self.take(Ident)?;
            if self.eat(Colon).is_none() {
                matches!(self.kind(), Comma | RBrace).then_some(())?;
                self.frame.at -= 1;
            }
            *values.get_mut(count)? = (name, self.expr(next)?);
            count += 1;
            if self.eat(Comma).is_none() {
                break;
            }
        }
        self.eat(RBrace)?;
        let values = &mut values[..count];
        let file = self.frame.file;
        let ty = match (owner, spread) {
            (Some(t), None) | (None, Some((_, t))) => t,
            (Some(_), Some(_)) => return None,
            (None, None) => {
                let mut layouts = file.layouts().filter(|(_, fields)| {
                    fields.len() == count
                        && fields.iter().all(|f| values.iter().any(|v| v.0 == f.0))
                });
                let (ty, _) = layouts.next()?;
                layouts.next().is_none().then_some(ty)?
            }
        };
        self.fill_record(ty, values, spread, owner.is_none() && spread.is_none())
    }
    fn fill_record(
        &mut self,
        ty: Ty,
        values: &mut [(&str, Value)],
        spread: Option<Value>,
        infer: bool,
    ) -> Option<Value> {
        let mut count = values.len();
        let layout = self.types.layout(ty);
        let fields = self.fields(layout)?;
        (!fields.iter().any(|f| f.0.is_empty())).then_some(())?;
        let dst = self.allocate_record(ty, fields)?;
        let mut held = Vec::with_capacity(if infer { fields.len() } else { 0 });
        for (i, &(name, t)) in fields.iter().enumerate() {
            // Consume one initializer per declared field. Duplicates are left over.
            let value = if let Some(j) = values[..count].iter().position(|x| x.0 == name) {
                count -= 1;
                values.swap(j, count);
                let (v, u) = values[count].1;
                if infer {
                    held.push((self.holds((v, u), t)?, leaf(t)));
                } else {
                    let (t, link) = self.field_type(ty, i, t);
                    if inner(t).is_some() {
                        self.lists((v, u), t, link)?;
                    } else {
                        self.types.unify(u, t)?;
                    }
                }
                v
            } else {
                self.project_slot(spread?.0, i, t)
            };
            let at = self.ssa.int(i64::try_from(i).ok()?);
            self.ssa.store(dst, at, value);
        }
        (count == 0).then_some(())?;
        self.finish_record(dst, ty, held)
    }
    fn allocate_record(&mut self, ty: Ty, fields: &[(&str, Ty)]) -> Option<Val> {
        let mask = fields
            .iter()
            .rev()
            .fold(0, |bits, &(_, t)| 16 * bits + shape(t));
        let bitmap = self.ssa.int(mask);
        let bytes = self.ssa.int(24 + 8 * i64::try_from(fields.len()).ok()?);
        Some(self.ssa.host(Host::RecordAlloc, &[bitmap, bytes], ty))
    }
    fn finish_record(&mut self, dst: Val, mut ty: Ty, held: Vec<(Ty, Ty)>) -> Option<Value> {
        // A numeral is a natural unless something else decides its type.
        if held
            .iter()
            .any(|&(t, declared)| t != declared && !(declared == NAT && self.types.undecided(t)))
        {
            ty = self.types.open_record(ty, held);
            self.ssa.refine(dst, ty);
        } else {
            for (t, declared) in held {
                self.types.unify(t, declared)?;
            }
        }
        Some((dst, ty))
    }

    pub(super) fn fields(&self, t: Ty) -> Option<&'a [(&'a str, Ty)]> {
        self.files.iter().find_map(|file| {
            file.records
                .get(wide(t.checked_sub(file.record_base)?))
                .map(Vec::as_slice)
        })
    }

    pub(super) fn project(&mut self, v: Val, t: Ty, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let name = self.take(Ident)?;
        if self.take(faun_syntax::lex::Kind::CallParen).is_some() {
            let owner = self.types.template(t);
            let method = self.frame.file.methods.iter().find(|m| m.ty == owner)?;
            return self.call(*method.names.get(name)?, Some((v, t)), next);
        }
        let (_, field) = self.field(v, t, name)?;
        Some(field)
    }

    fn field(&mut self, v: Val, t: Ty, name: &str) -> Option<(usize, Value)> {
        let layout = self.types.layout(t);
        let fields = self.fields(layout)?;
        let i = fields.iter().position(|f| f.0 == name)?;
        let (ty, link) = self.field_type(t, i, fields[i].1);
        let field = self.project_slot(v, i, ty);
        Some((i, self.with_items(field, ty, link)))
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
        let fields = self.types.layout(t);
        let fields = self.fields(fields)?;
        self.eat(LBrace)?;
        let base = self.locals.len();
        let mut seen = 0u16;
        while self.kind() != RBrace {
            if self.eat(Star).is_some() {
                self.eat(RBrace)?;
                return Some(());
            }
            let name = self.take(Ident)?;
            let (i, (field, ty)) = self.field(v, t, name)?;
            let bit = 1 << i;
            (seen & bit == 0).then_some(())?;
            seen |= bit;
            let name = if self.eat(Colon).is_some() {
                self.take(Ident)?
            } else {
                name
            };
            self.available(name, self.frame.outer)?;
            (self.locals[base..].iter().all(|f| f.0 != name)).then_some(())?;
            self.locals.push((name, Arg::Data(ty), field));
            if self.eat(Comma).is_none() {
                break;
            }
        }
        self.eat(RBrace)?;
        (self.locals.len() - base == fields.len()).then_some(())
    }
}
