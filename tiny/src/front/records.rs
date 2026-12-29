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
use faun_syntax::lex::Kind::{
    CallParen, Colon, Comma, Dot, Ident, LBrace, LBracket, LParen, RBrace, RBracket, RParen, Star,
};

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

/// A constructor with field names, and the type of each field if it's decided.
pub(super) type Shape<'a> = (&'a Constructor<'a>, Vec<Option<Ty>>);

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
        let mut paths = Vec::new();
        while self.kind() != RBrace {
            if self.eat(Star).is_some() {
                self.base(&mut spread, self.frame.at, next)?;
                self.take(Comma);
                break;
            }
            let (name, path) = self.path()?;
            let value = self.initializer(name, &path, &mut spread, next)?;
            if path.is_empty() {
                *values.get_mut(count)? = (name, value);
                count += 1;
            } else {
                paths.push((path, value));
            }
            if self.eat(Comma).is_none() {
                break;
            }
        }
        self.eat(RBrace)?;
        let spread = spread.map(|(base, _)| base);
        let values = &mut values[..count];
        if !paths.is_empty() {
            owner.is_none().then_some(())?;
            paths.extend(values.iter().map(|&(name, value)| (vec![name], value)));
            let paths: Vec<_> = paths.iter().map(|(path, v)| (&path[..], *v)).collect();
            return self.with_paths(spread?, &paths);
        }
        self.whole_record(values, owner, spread)
    }

    fn whole_record(
        &mut self,
        values: &mut [(&str, Value)],
        owner: Option<Ty>,
        spread: Option<Value>,
    ) -> Option<Value> {
        let file = self.frame.file;
        let ty = match (owner, spread) {
            (Some(t), None) | (None, Some((_, t))) => t,
            (Some(_), Some(_)) => return None,
            (None, None) => {
                let mut layouts = file.layouts().filter(|(_, fields)| {
                    fields.len() == values.len()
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

    /// `a`, or `a.b.c` with all of its names in a list.
    fn path(&mut self) -> Option<(&'a str, Vec<&'a str>)> {
        let name = self.take(Ident)?;
        let mut path = Vec::new();
        while self.eat(Dot).is_some() {
            if path.is_empty() {
                path.push(name);
            }
            path.push(self.take(Ident)?);
        }
        Some((name, path))
    }

    /// The `: 1` after a field's name, or nothing for `{a}`, short for `{a: a}`.
    /// `{a: .add(1), *base}` starts from the field's old value.
    fn initializer(
        &mut self,
        name: &str,
        path: &[&str],
        base: &mut Option<(Value, usize)>,
        next: u16,
    ) -> Option<Value> {
        if self.eat(Colon).is_none() {
            (path.is_empty() && matches!(self.kind(), Comma | RBrace)).then_some(())?;
            self.frame.at -= 1;
        } else if self.kind() == Dot {
            let mut old = self.base(base, self.base_after()?, next)?;
            let alone = [name];
            for name in if path.is_empty() { &alone } else { path } {
                old = self.old_field(old, name)?;
            }
            return self.methods(old, next);
        }
        self.expr(next)
    }

    /// Reads the base of an update at the token `at` and goes back, unless it has
    /// been read. If the parser is at the base, it goes past it.
    fn base(&mut self, read: &mut Option<(Value, usize)>, at: usize, next: u16) -> Option<Value> {
        let back = self.frame.at;
        if read.is_none() {
            self.frame.at = at;
            let (v, t) = self.expr(next)?;
            *read = Some(((v, self.types.root(t)), self.frame.at));
        }
        let (base, end) = (*read)?;
        self.frame.at = if back == at { end } else { back };
        Some(base)
    }

    /// The token after the `*` of the record around the parser.
    fn base_after(&self) -> Option<usize> {
        let mut depth = 0_usize;
        let tokens = &self.frame.tokens[self.frame.at..];
        for (i, pair) in tokens.windows(2).enumerate() {
            match pair[0].kind {
                CallParen | LParen | LBracket | LBrace => depth += 1,
                RParen | RBracket | RBrace => depth = depth.checked_sub(1)?,
                Comma if depth == 0 && pair[1].kind == Star => return Some(self.frame.at + i + 2),
                _ => {}
            }
        }
        None
    }

    fn old_field(&mut self, (v, t): Value, name: &str) -> Option<Value> {
        let t = self.types.root(t);
        Some(self.field(None, (v, t), name)?.1)
    }

    /// `{a.b: x, a.c: y, d: z, *base}`, with one new record for the paths that
    /// start with the same field.
    fn with_paths(&mut self, base: Value, paths: &[(&[&'a str], Value)]) -> Option<Value> {
        let base = (base.0, self.types.root(base.1));
        let mut values = Vec::with_capacity(paths.len());
        for (i, &(path, value)) in paths.iter().enumerate() {
            let (&name, rest) = path.split_first()?;
            if rest.is_empty() {
                values.push((name, value));
                continue;
            }
            let same = |p: &&(&[&str], Value)| p.0.first() == Some(&name);
            if paths[..i].iter().any(|p| same(&p)) {
                continue;
            }
            let group = paths.iter().filter(same).map(|p| (&p.0[1..], p.1));
            let group: Vec<_> = group.collect();
            let old = self.old_field(base, name)?;
            values.push((name, self.with_paths(old, &group)?));
        }
        self.fill_record(base.1, &mut values, Some(base), false)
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
    pub(super) fn named_shape(&mut self, t: Ty) -> Option<Shape<'a>> {
        let template = self.types.template(t);
        let named = (NAMED..RESULT).contains(&template);
        let c = named.then(|| self.constructors(template))?.next()?;
        Some((c, self.field_types(c, t)?))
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
                let value = self.materialize(values[count].1);
                let (v, u) = self.like(value, t)?;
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
        if self.take(CallParen).is_some() {
            let owner = self.types.template(t);
            let def = self.method_named(owner, name)?;
            return self.call(def, Some((v, t)), next);
        }
        let shape = self.named_shape(t);
        Some(self.field(shape.as_ref(), (v, t), name)?.1)
    }

    /// The field of a record, or of the constructor `shape` if there is one.
    pub(super) fn field(
        &mut self,
        shape: Option<&Shape<'a>>,
        (v, t): Value,
        name: &str,
    ) -> Option<(usize, Value)> {
        if let Some((c, types)) = shape {
            let i = c.names.iter().position(|&n| n == name)?;
            let t = types[i]?;
            return Some((i, (self.field_of(v, i + 1, t), t)));
        }
        let layout = self.types.layout(t);
        let fields = self.fields(layout)?;
        let i = fields.iter().position(|f| f.0 == name)?;
        let (ty, link) = self.field_type(t, i, fields[i].1);
        let field = self.ssa.field(v, i, ty);
        Some((i, self.with_items(field, ty, link)))
    }
}
