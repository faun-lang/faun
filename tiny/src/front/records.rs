// A closed record has one word per field in declaration order.
use super::{Aggregate, Arg, Front, Output, Value};
use crate::{
    check::{
        EMPTY, END_RECORD, FLAGS, LAST, NAMED, NAT, NUM, NUMS, RANGE, RECORD, RESULT, ROWS, STRIDE,
        TEXT, TEXTS, TRY, Ty, Types, inner, integer, leaf, numerals, scalar,
    },
    index::{Constructor, Index, SCHEMA},
    share::Layouts,
    ssa::{Owned, Val, narrow, wide},
};
use faun_syntax::lex::Kind::{Colon, Comma, Dot, Ident, LBrace, RBrace, Star};

// One nibble per field. Low bits count list layers, bit 3 ends in a record.
pub(super) fn shape(t: Ty) -> i64 {
    match t {
        TRY..=LAST => shape(t - TRY),
        TEXT => 1,
        TEXTS => 2,
        RECORD..=END_RECORD => 8,
        _ => inner(t).map_or(0, |(list, layers)| {
            i64::from(1 + layers) + if list > FLAGS { 8 } else { 0 }
        }),
    }
}

fn contains(linked: &[bool], t: Ty) -> bool {
    // The rest are generic types.
    t >= SCHEMA
        || matches!(leaf(t), RECORD..=END_RECORD)
            && linked.get(wide(leaf(t) - RECORD)).copied().unwrap_or(true)
}

/// Which record types a loop can't free precisely. The collector frees values
/// that can contain others of their own type.
pub(super) fn linked(files: &[Index<'_>]) -> Vec<bool> {
    // The first file has the built-in types.
    let files = &files[1..];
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

/// Where the values of each record type have a bit for sharing, unless the
/// program counts references.
pub(super) fn layouts(files: &[Index<'_>], linked: &[bool]) -> Option<Layouts> {
    let files = &files[1..];
    let cells = files.iter().flat_map(|f| &f.constructors).map(|c| c.ty);
    let cells: Vec<_> = cells.filter(|&t| linked[wide(t - RECORD)]).collect();
    files.iter().all(|f| f.data.is_none()).then_some(())?;
    let records = files.iter().flat_map(|f| &f.records).enumerate();
    let layout = |(i, fields): (usize, &Vec<(&str, Ty)>)| {
        if cells.contains(&(RECORD + narrow(i))) {
            return Some(Owned::Tag);
        }
        let plain = fields.iter().all(|f| scalar(f.1) || f.1 == RANGE);
        (!plain).then_some(Owned::Header)
    };
    Some(Layouts(records.map(layout).collect()))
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
        if (t != declared || t == TEXTS) && matches!(u, EMPTY | ROWS) {
            return Some(self.loosen(declared));
        }
        let item = if inner(u).is_some() {
            self.types.root(self.link(v))
        } else {
            u
        };
        if self.types.has_arguments(item) {
            let same = inner(u).map(|l| l.1) == inner(t).map(|l| l.1);
            same.then_some(())?;
            self.types.unify(item, declared)?;
            return Some(declared);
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
            self.numeral_item(v);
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
        match inner(declared) {
            None => (link, NUM),
            Some((_, layers)) if self.types.undecided(link) => (NUMS + layers * STRIDE, link),
            Some(_) => (declared, link),
        }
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
                let Some((ty, _)) = layouts.next() else {
                    return self.named_record(values);
                };
                layouts.next().is_none().then_some(ty)?
            }
        };
        self.fill_record(ty, values, spread, owner.is_none() && spread.is_none())
    }

    /// A record whose fields are those of a library function's result.
    fn named_record(&mut self, values: &mut [(&str, Value)]) -> Option<Value> {
        values.sort_unstable_by_key(|v| v.0);
        let mut all = self.files[0].constructors.iter();
        let c = all.find(|c| {
            c.names.len() == values.len()
                && c.names
                    .iter()
                    .all(|n| values.binary_search_by_key(n, |v| v.0).is_ok())
        })?;
        let value = |n| Some(values[values.binary_search_by_key(n, |v| v.0).ok()?].1);
        let args = c.names.iter().map(value).collect::<Option<Vec<_>>>()?;
        self.construct_from(c, &args)
    }

    /// The constructor of a record that a library function returns.
    fn named_shape(&mut self, t: Ty) -> Option<&'a Constructor<'a>> {
        let t = self.types.template(t);
        let mut all = (NAMED..RESULT).contains(&t).then(|| self.constructors(t))?;
        all.next()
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
        let mut slots = [Val::NONE; 14];
        let mut held = [(0, 0); 14];
        for (i, &(name, t)) in fields.iter().enumerate() {
            // Consume one initializer per declared field. Duplicates are left over.
            slots[i] = if let Some(j) = values[..count].iter().position(|x| x.0 == name) {
                count -= 1;
                values.swap(j, count);
                let (v, u) = values[count].1;
                if infer {
                    held[i] = (self.holds((v, u), t)?, leaf(t));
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
                self.ssa.field(spread?.0, i, t)
            };
        }
        (count == 0).then_some(())?;
        let pending = if infer { &held[..fields.len()] } else { &[] };
        let ty = self.record_type(ty, pending)?;
        let mask = fields
            .iter()
            .rev()
            .fold(0, |bits, &(_, t)| 16 * bits + shape(t));
        Some((
            self.ssa
                .record(slots.into_iter().take(fields.len()), mask, ty),
            ty,
        ))
    }
    fn record_type(&mut self, mut ty: Ty, held: &[(Ty, Ty)]) -> Option<Ty> {
        // A numeral is a natural unless something else decides its type.
        if held
            .iter()
            .any(|&(t, declared)| t != declared && !(declared == NAT && self.types.undecided(t)))
        {
            ty = self.types.open_record(ty, held.to_vec());
        } else {
            for &(t, declared) in held {
                self.types.unify(t, declared)?;
            }
        }
        Some(ty)
    }

    // Keep both sides of a call flat. A function taking a list or a nested
    // record can return an existing pointer that its caller stores again.
    pub(super) fn field_call(&self, id: usize, result: Ty) -> Option<Aggregate> {
        let f = &self.instances[id];
        if f.count == 0 {
            return None; // A constant occupies one global slot.
        }
        let output = if scalar(result) {
            None
        } else {
            Some(Output::Record(self.small_record(result)?[0].1))
        };
        let mut split = false;
        for &arg in &self.args[f.args()] {
            let Arg::Data(t) = arg else { return None };
            if !scalar(t) {
                self.small_record(t)?;
                split = true;
            }
        }
        // Pattern dispatch uses the original argument positions.
        let d = self.definition(f.def).1;
        let fields = split && !d.cases() && !d.matched() && d.second() == 0;
        (fields || output.is_some()).then_some(Aggregate { fields, output })
    }

    pub(super) fn pass_fields(&mut self, id: usize, base: usize) -> Option<()> {
        let end = self.inputs.len();
        for (i, p) in self.instances[id].args().enumerate() {
            let Arg::Data(t) = self.args[p] else {
                return None;
            };
            let v = self.inputs[base + i];
            if scalar(t) {
                self.inputs.push(v);
            } else {
                for (j, &(_, ty)) in self.fields(t)?.iter().enumerate() {
                    self.inputs.push(self.ssa.field(v, j, ty));
                }
            }
        }
        self.inputs.drain(base..end);
        Some(())
    }

    fn small_record(&self, t: Ty) -> Option<&'a [(&'a str, Ty)]> {
        self.flat_record(t).filter(|fs| fs.len() <= 3)
    }

    pub(super) fn flat_record(&self, t: Ty) -> Option<&'a [(&'a str, Ty)]> {
        matches!(t, RECORD..=END_RECORD).then_some(())?;
        let fields = self.fields(t)?;
        let plain = |&(name, ty): &(&str, Ty)| !name.is_empty() && scalar(ty);
        (!fields.is_empty() && fields.iter().all(plain)).then_some(fields)
    }

    pub(super) fn fields(&self, t: Ty) -> Option<&'a [(&'a str, Ty)]> {
        let slot = wide(t.checked_sub(RECORD)?);
        if let Some(all) = self.layouts.get() {
            return all.get(slot).map(Vec::as_slice);
        }
        self.files.iter().find_map(|file| {
            file.records
                .get(wide(t.checked_sub(file.record_base)?))
                .map(Vec::as_slice)
        })
    }

    /// Find the types of fields such as `index: Map(Str, Nat)`.
    pub(super) fn resolve_fields(&mut self) -> Option<()> {
        let files = &self.files[1..self.sources];
        let fields = files.iter().flat_map(|f| &f.records).flatten();
        if fields.into_iter().all(|f| f.1 < SCHEMA) {
            return Some(());
        }
        let mut all = Vec::new();
        for i in 1..self.sources {
            let file = self.files[i];
            for record in &file.records {
                let mut fields = record.clone();
                for (_, t) in &mut fields {
                    if *t >= SCHEMA {
                        let types = file.all_types();
                        let declared = file.schema_type(*t);
                        *t = self.resolve(&types, declared, None, &mut Vec::new())?;
                    }
                }
                all.push(fields);
            }
        }
        self.layouts.set(all).ok()
    }

    pub(super) fn project(&mut self, v: Val, t: Ty, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let name = self.take(Ident)?;
        if self.take(faun_syntax::lex::Kind::CallParen).is_some() {
            let owner = self.types.template(t);
            let def = self.method_named(owner, name)?;
            return self.call(def, Some((v, t)), next);
        }
        self.field(v, t, name).map(|(_, field)| field)
    }

    fn field(&mut self, v: Val, t: Ty, name: &str) -> Option<(usize, Value)> {
        if let Some(c) = self.named_shape(t) {
            let i = c.names.iter().position(|&n| n == name)?;
            let t = self.field_types(c, t)?[i]?;
            return Some((i, (self.field_of(v, i + 1, t), t)));
        }
        let layout = self.types.layout(t);
        let fields = self.fields(layout)?;
        let i = fields.iter().position(|f| f.0 == name)?;
        let (ty, link) = self.field_type(t, i, fields[i].1);
        let field = self.ssa.field(v, i, ty);
        Some((i, self.with_items(field, ty, link)))
    }

    pub(super) fn record_pattern(&mut self, (v, t): Value) -> Option<()> {
        let count = if let Some(c) = self.named_shape(t) {
            c.names.len()
        } else {
            let layout = self.types.layout(t);
            self.fields(layout)?.len()
        };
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
        (self.locals.len() - base == count).then_some(())
    }
}
