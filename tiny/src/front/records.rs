// A closed record has one word per field in declaration order.
use super::{DefId, Derived, Front, Value, boxed::untyped};
use crate::{
    check::{
        BOOL, END_LIST, END_RECORD, ERRORS, Flat, INT, NAMED, NAT, NUM, PAIR, RECORD, RESULT,
        SMALL, TEXT, TEXTS, TUPLES, Ty, U16, U32, U64, Word, numerals, scalar,
    },
    index::{Constructor, MAX_FIELDS, NAMED_FIELD, SCHEMA},
    ssa::{Bin, Inst, Val, narrow, wide},
    standard::ty,
};
use faun_syntax::lex::Kind::{
    CallParen, Colon, Comma, Dot, EffectIdent, Ident, LBrace, LBracket, LParen, RBrace, RBracket,
    RParen, Star,
};
use faun_syntax::lex::Token;
use std::rc::Rc;

/// A word of a list item.
#[derive(Clone, Copy)]
pub(super) struct ItemWord {
    pub(super) ty: Ty,
    /// Whether some constructors don't have it.
    pub(super) optional: bool,
    /// Whether constructors have fields of other types here.
    pub(super) mixed: bool,
}

impl ItemWord {
    const fn plain(ty: Ty) -> Self {
        Self {
            ty,
            optional: false,
            mixed: false,
        }
    }
}

/// A named constructor and the arguments to its type.
pub(super) type Shape<'a> = (&'a Constructor<'a>, super::signature::Bindings);

/// How many bits tell the constructors of a type apart.
const fn tag_bits(c: &Constructor<'_>) -> u32 {
    c.variants.saturating_sub(1).bit_width()
}

impl<'a> Front<'a, '_> {
    pub(super) fn record(&mut self, next: u16, owner: Option<Ty>) -> Option<Value> {
        let at = self.frame.tokens[self.frame.at].start;
        let hint = (at == self.place.0).then_some(self.place.1);
        self.eat(LBrace)?;
        let mut values = [("", (Val::new(0), 0)); MAX_FIELDS];
        let (mut count, mut paths, mut spread) = (0, Vec::new(), None);
        while self.kind() != RBrace {
            if self.eat(Star).is_some() {
                if let Some((_, end)) = spread {
                    self.frame.at = end;
                } else {
                    spread = Some((self.expr(next)?, self.frame.at));
                }
                self.take(Comma);
                break;
            }
            let start = self.frame.at;
            let name = self.take(Ident)?;
            while self.eat(Dot).is_some() {
                self.eat(Ident)?;
            }
            let path = &self.frame.tokens[start..self.frame.at];
            let place = hint.and_then(|t| self.field_place(t, name));
            let value = self.initializer(path, place, &mut spread, next)?;
            if path.len() == 1 {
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
        let spread = spread.map(|((v, t), _)| (v, self.types.root(t)));
        if !paths.is_empty() {
            count += self.with_paths(spread?, &mut paths, &mut values[count..])?;
        }
        let hint = hint.filter(|&t| spread.is_none() && self.has_names(t, &values[..count]));
        self.new_record(at, &mut values[..count], owner.or(hint), spread)
    }

    /// The record literal at `at` in the source.
    fn new_record(
        &mut self,
        at: u32,
        values: &mut [(&'a str, Value)],
        owner: Option<Ty>,
        spread: Option<Value>,
    ) -> Option<Value> {
        let file = self.frame.file;
        if owner.is_some() || spread.is_some() || file.in_library() {
            return self.whole_record(values, owner, spread);
        }
        if let Some(&def) = file.empties.get(&at) {
            let sig = file.signature(def)?;
            let t = self.resolve(&sig, sig.result, None, &mut vec![])?;
            return self.whole_record(values, Some(t), None);
        }
        let mut open = values.iter();
        let open = open.any(|v| untyped(v.1.1) || self.types.open_number(v.1.1));
        // A field that each caller decides cannot take its type from a
        // declaration that happens to have the same field names.
        if open && self.varied_result(self.instances[self.frame.id].def) {
            let ty = self.expected_result();
            if self.has_names(ty, values) && self.declared_type(ty).is_none() {
                return self.fill_record(ty, values, None);
            }
            return self.named_record(values);
        }
        let record = self.whole_record(values, None, None)?;
        if open && self.types.has_guess(record.1) {
            self.guesses.push(((file.base, at), record.1));
        }
        Some(record)
    }

    /// Whether a declared record has an integer that numerals don't become by themselves.
    fn holds_integer(&mut self, t: Ty) -> bool {
        let fields = self.home(t).and_then(|f| f.layouts().find(|l| l.0 == t));
        fields.is_some_and(|(_, fields)| {
            fields.iter().any(|f| {
                let field = self.schema(t, f.1, None, &mut vec![]);
                field.is_none_or(|t| self.types.has_integer(t))
            })
        })
    }

    /// The type of the field of a record type before the parser. Note which errors its
    /// value can be.
    fn field_place(&mut self, t: Ty, name: &str) -> Option<Ty> {
        let (_, fields) = self.home(t)?.layouts().find(|l| l.0 == t)?;
        let place = fields.iter().find(|f| f.0 == name)?.1;
        if place == ERRORS {
            let errors = self.set_in_field(Some(t), (name, NAMED_FIELD));
            let value = self.frame.tokens.get(self.frame.at + 1)?.start;
            self.place_errors = errors.map(|errors| (value, errors));
        }
        self.schema(t, place, None, &mut vec![])
    }

    /// Whether a type is a record that has the names of these fields.
    fn has_names(&self, t: Ty, values: &[(&'a str, Value)]) -> bool {
        let fields = self
            .home(t)
            .and_then(|file| file.layouts().find(|l| l.0 == t));
        fields.is_some_and(|(_, fields)| {
            fields.len() == values.len() && fields.iter().all(|f| values.iter().any(|v| v.0 == f.0))
        })
    }

    /// Braces alone copy a record. A wrapper needs its constructor around them.
    fn spread_type(&mut self, t: Ty) -> Option<Ty> {
        let template = self.types.template(t);
        if self.declared_type(template).is_some() {
            return self.types.fail("a wrapper update needs its constructor");
        }
        Some(t)
    }

    pub(super) fn whole_record(
        &mut self,
        values: &mut [(&'a str, Value)],
        owner: Option<Ty>,
        spread: Option<Value>,
    ) -> Option<Value> {
        let file = self.frame.file;
        let ty = match (owner, spread) {
            (None, Some((_, t))) => self.spread_type(t)?,
            (Some(t), None) => t,
            (Some(owner), Some((_, t))) if self.types.layout(t) == owner => t,
            (Some(_), Some(_)) => {
                let record = self.whole_record(values, None, spread)?;
                return self.converted(record, owner);
            }
            (None, None) => {
                let fits = |fields: &[(&str, Ty)]| {
                    fields.len() == values.len()
                        && fields.iter().all(|f| values.iter().any(|v| v.0 == f.0))
                };
                let mut own = file.layouts().filter(|l| fits(l.1));
                let mut shared = file.prelude.records.iter().filter(|l| fits(&l.1));
                let ty = if let Some((ty, _)) = own.next() {
                    if own.next().is_none() && self.holds(ty, values) {
                        ty
                    } else if let Some(ty) = self.record_with(values) {
                        ty
                    } else {
                        return self.named_record(values);
                    }
                } else if let Some(&(ty, _)) = shared.next() {
                    shared.next().is_none().then_some(ty)?
                } else if let Some(ty) = self.imported_record(values) {
                    ty
                } else {
                    return self.named_record(values);
                };
                // This can say what the guesses in its fields are.
                self.types.unsure |= values.iter().any(|v| self.types.has_guess(v.1.1));
                if !file.in_library() && self.holds_integer(ty) {
                    self.types.guess(ty)
                } else {
                    ty
                }
            }
        };
        self.fill_record(ty, values, spread)
    }

    /// The only imported type that is a record with the names of these fields.
    #[cold]
    fn imported_record(&self, values: &[(&'a str, Value)]) -> Option<Ty> {
        let types = self.frame.file.prelude.types.iter().map(|t| t.1);
        let mut all = types.filter(|&t| self.has_names(t, values));
        let first = all.next()?;
        all.all(|t| t == first).then_some(first)
    }

    /// The record of the file whose fields have the names and types of `values`.
    #[cold]
    fn record_with(&mut self, values: &[(&'a str, Value)]) -> Option<Ty> {
        let mut all: Vec<_> = self.frame.file.layouts().map(|l| l.0).collect();
        all.retain(|&t| self.has_names(t, values) && self.holds(t, values));
        let result = self.expected_result();
        let expected = self.types.layout(result);
        let result = all.iter().find(|&&t| t == expected);
        result.or_else(|| all.first()).copied()
    }

    /// Whether the fields of a record can have these values, as far as their types are
    /// known.
    fn holds(&mut self, t: Ty, values: &[(&'a str, Value)]) -> bool {
        let file = self.frame.file;
        let plain = |t: Ty| matches!(t, TEXT..=BOOL | TEXTS..=END_LIST);
        let known = |t: Ty| plain(t) && t != NUM && !numerals(t);
        let fields = file.layouts().find(|l| l.0 == t);
        fields.is_some_and(|(_, fields)| {
            fields.iter().all(|&(name, t)| {
                let value = values.iter().find(|v| v.0 == name);
                let value = value.map(|v| self.types.root(v.1.1));
                value.is_some_and(|v| v == t || !known(t) || !known(v))
            })
        })
    }

    /// The function `Log` in `logs.map(Log)`, if `Log` wraps a record or is a
    /// constructor with fields.
    pub(super) fn maker(&mut self) -> Option<DefId> {
        let f = &mut self.frame;
        let start = f.at;
        if !matches!(f.tokens[start + 1].kind, Comma | RParen) {
            return None;
        }
        if let Some(c) = self.constructor() {
            let def = self.home(c.ty).and_then(|f| f.maker(c));
            if def.is_none() {
                self.frame.at = start;
            }
            return def;
        }
        let f = &mut self.frame;
        if f.tokens[start].text(f.file.source) == ty::OK {
            f.at += 1;
            return DefId::new(Derived::ALL.len() + 1);
        }
        let i = f.file.wrapper(f.tokens[f.at].text(f.file.source))?;
        f.at += 1;
        DefId::new(f.file.base + i)
    }

    /// The value that the current function makes, for a constructor or a type that
    /// wraps a record.
    pub(super) fn made(&mut self, name: &str) -> Option<Value> {
        let file = self.frame.file;
        let mut values = Vec::new();
        let mut slot = Val::new(0);
        for i in self.instances[self.frame.id].args() {
            let arg = self.args[i];
            values.push(arg.value(slot)?);
            slot = slot + self.slots(arg);
        }
        match file.constructors.iter().find(|c| c.name == name) {
            Some(c) => self.construct_from(c, &values),
            None => self.converted(values[0], file.scalar(name)),
        }
    }

    /// The type `name` if it wraps a record and the file can use its constructor.
    pub(super) fn wrapped_record(&self, name: &str) -> Option<Ty> {
        let file = self.frame.file;
        let ty = file.scalar(name)?;
        let declared = self.declared_type(ty).is_some();
        (declared && !file.prelude.sealed.contains(&ty)).then_some(ty)
    }

    /// The record of `Log(record)` as a `Log`, or the record in a `Log`.
    pub(super) fn converted(&mut self, value: Value, owner: Option<Ty>) -> Option<Value> {
        self.resolve_argument(value)?;
        let layout = self.types.layout(value.1);
        let declared = self.declared_type(layout).is_some();
        (declared == owner.is_none()).then_some(())?;
        let mut values = Vec::new();
        for &(name, _) in self.fields(layout)? {
            values.push((name, self.old_field(value, name)?));
        }
        self.whole_record(&mut values, owner, None)
    }

    fn initializer(
        &mut self,
        path: &[Token],
        place: Option<Ty>,
        spread: &mut Option<(Value, usize)>,
        next: u16,
    ) -> Option<Value> {
        if self.eat(Colon).is_none() {
            (path.len() == 1 && matches!(self.kind(), Comma | RBrace)).then_some(())?;
            self.frame.at -= 1;
        } else if self.kind() == Dot {
            // The first section evaluates the base. Later ones read the same value.
            if spread.is_none() {
                let back = self.frame.at;
                self.frame.at = self.base_after()?;
                *spread = Some((self.expr(next)?, self.frame.at));
                self.frame.at = back;
            }
            let mut old = (*spread)?.0;
            for token in path.iter().step_by(2) {
                old = self.old_field(old, token.text(self.frame.file.source))?;
            }
            return self.methods(old, next);
        }
        self.part(place.filter(|_| path.len() == 1), next)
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
        let mut shape = self.named_shape(t);
        Some(self.field(shape.as_mut(), (v, t), name)?.1)
    }

    /// Put paths with the same first field together. In `{a.b: x, a.c: y, *r}`
    /// this builds one record for `a`. A single field must be alone in its group.
    fn with_paths(
        &mut self,
        base: Value,
        mut paths: &mut [(&[Token], Value)],
        values: &mut [(&'a str, Value)],
    ) -> Option<usize> {
        let source = self.frame.file.source;
        let mut count = 0;
        while let Some(&(path, value)) = paths.first() {
            let name = path[0].text(source);
            let mut size = 1;
            for i in 1..paths.len() {
                if paths[i].0[0].text(source) == name {
                    paths.swap(i, size);
                    size += 1;
                }
            }
            let (group, rest) = paths.split_at_mut(size);
            let value = if path.len() == 1 && size == 1 {
                value
            } else {
                for (path, _) in &mut *group {
                    *path = path.get(2..)?;
                }
                let (v, t) = self.old_field(base, name)?;
                let old = (v, self.types.root(t));
                let mut fields = [("", (Val::NONE, 0)); MAX_FIELDS];
                let n = self.with_paths(old, group, &mut fields)?;
                self.fill_record(old.1, &mut fields[..n], Some(old))?
            };
            *values.get_mut(count)? = (name, value);
            count += 1;
            paths = rest;
        }
        Some(count)
    }

    /// Field order gives each set of names a single constructor.
    pub(super) fn named_record(&mut self, values: &mut [(&'a str, Value)]) -> Option<Value> {
        if let Some(c) = self.shape_with(values) {
            return self.shaped(c, values, None);
        }
        values.sort_unstable_by_key(|v| v.0);
        if !matches!(values.len(), 1..=8) || values.windows(2).any(|v| v[0].0 == v[1].0) {
            return None;
        }
        let names = || values.iter().map(|v| v.0);
        for (i, slot) in self.layouts.shapes.iter().enumerate() {
            let c = slot.get_or_init(|| {
                let ty = NAMED + narrow(i);
                self.types.declare(ty, values.len());
                let words = (0..8).take(values.len()).map(|i| Some(Word::Argument(i)));
                self.types.entry(ty).add(words);
                Constructor::record(ty, values.len(), names().collect())
            });
            if c.names.iter().copied().eq(names()) {
                let mut args = [(Val::NONE, 0); 8];
                for (a, v) in args.iter_mut().zip(values.iter()) {
                    *a = v.1;
                }
                return self.construct_from(c, &args[..values.len()]);
            }
        }
        self.types.fail("too many records without a declaration")
    }

    /// The record with type variables whose fields have the names of `values`.
    fn shape_with(&self, values: &[(&str, Value)]) -> Option<&'a Constructor<'a>> {
        let others = self.files[..self.sources].iter().copied();
        let mut files = std::iter::once(self.frame.file).chain(others);
        files.find_map(|f| {
            let mut all = f.constructors.iter().filter(|c| f.shapes.contains(&c.ty));
            all.find(|c| {
                c.names.len() == values.len()
                    && c.names.iter().all(|n| values.iter().any(|v| v.0 == *n))
            })
        })
    }

    /// A record made by `c` with these fields, and the others of `spread`.
    fn shaped(
        &mut self,
        c: &'a Constructor<'a>,
        values: &[(&'a str, Value)],
        spread: Option<Value>,
    ) -> Option<Value> {
        (values.iter().all(|v| c.names.contains(&v.0))).then_some(())?;
        let mut args = Vec::with_capacity(c.names.len());
        for name in &c.names {
            let mut given = values.iter().filter(|v| v.0 == *name);
            args.push(match given.next() {
                Some(v) => v.1,
                None => self.old_field(spread?, name)?,
            });
            given.next().is_none().then_some(())?;
        }
        self.construct_from(c, &args)
    }

    pub(super) fn named_shape(&mut self, t: Ty) -> Option<Shape<'a>> {
        let template = self.types.template(t);
        let c = self.shape_of(template).filter(|c| c.name.is_empty())?;
        Some((c, self.parameters_of(c.ty, t)?))
    }

    /// The only constructor of a type, if its fields have names.
    fn shape_of(&self, template: Ty) -> Option<&'a Constructor<'a>> {
        (RECORD..RESULT).contains(&template).then_some(())?;
        let mut all = self.constructors(template);
        all.next().filter(|c| !c.names.is_empty())
    }

    fn fill_record(
        &mut self,
        ty: Ty,
        values: &mut [(&'a str, Value)],
        spread: Option<Value>,
    ) -> Option<Value> {
        if let Some((c, _)) = self.named_shape(ty) {
            return self.shaped(c, values, spread);
        }
        let mut count = values.len();
        let layout = self.types.layout(ty);
        let fields = self.fields(layout)?;
        (!fields.iter().any(|f| f.0.is_empty())).then_some(())?;
        let mut slots = [Val::NONE; MAX_FIELDS];
        for (i, &(name, t)) in fields.iter().enumerate() {
            // Consume one initializer per declared field. Duplicates are left over.
            slots[i] = if let Some(j) = values[..count].iter().position(|x| x.0 == name) {
                count -= 1;
                values.swap(j, count);
                let value = self.materialize(values[count].1);
                let value = self.kept_as(value, t)?;
                let (v, u) = self.like(value, t)?;
                self.types.supply(u, t)?;
                v
            } else {
                self.member((spread?.0, layout), i)?
            };
        }
        (count == 0).then_some(())?;
        let slots = &slots[..fields.len()];
        if !self.types.nested(layout) {
            return Some((self.ssa.record(slots.iter().copied(), ty), ty));
        }
        let start = self.inputs.len();
        for (&slot, &(_, t)) in slots.iter().zip(fields) {
            if let Some(n) = self.types.inner(t) {
                for (i, &(_, t)) in (0..n).zip(self.fields(t)?) {
                    let x = self.ssa.field(slot, i.into(), t);
                    self.inputs.push(x);
                }
            } else {
                self.inputs.push(slot);
            }
        }
        Some((self.ssa.record(self.inputs.drain(start..), ty), ty))
    }

    /// Field `i` of a declared record. A small record of numbers has its own fields
    /// in the outer record, so this reads them all.
    pub(super) fn member(&mut self, (v, t): Value, i: usize) -> Option<Val> {
        let fields = self.fields(t)?;
        let ty = fields[i].1;
        if !self.types.nested(t) {
            return Some(self.ssa.field(v, i, ty));
        }
        let before = fields[..i].iter();
        let words = before.map(|f| self.types.inner(f.1).map_or(1, usize::from));
        let first = words.sum();
        if self.types.inner(ty).is_none() {
            return Some(self.ssa.field(v, first, ty));
        }
        let start = self.inputs.len();
        for (i, &(_, t)) in self.fields(ty)?.iter().enumerate() {
            let x = self.ssa.field(v, first + i, t);
            self.inputs.push(x);
        }
        Some(self.ssa.record(self.inputs.drain(start..), ty))
    }

    /// The types of the words of a record with named fields.
    fn record_words(&self, t: Ty) -> Option<Vec<Ty>> {
        let fields = self.fields(t)?;
        (!fields.first()?.0.is_empty()).then_some(())?;
        let mut words = Vec::with_capacity(fields.len());
        for &(_, ty) in fields {
            if self.types.nested(t) && self.types.inner(ty).is_some() {
                words.extend(self.fields(ty)?.iter().map(|f| f.1));
            } else {
                words.push(ty);
            }
        }
        Some(words)
    }

    /// The type of each word of a declared record that holds no pointers.
    pub(super) fn flat_record(&self, t: Ty) -> Option<Vec<Ty>> {
        matches!(t, RECORD..=END_RECORD).then_some(())?;
        self.record_words(t)
            .filter(|words| words.iter().all(|&t| self.types.plain(t)))
    }

    pub(super) fn fields(&self, t: Ty) -> Option<&'a [(&'a str, Ty)]> {
        let slot = wide(t.checked_sub(RECORD)?);
        if let Some(fields) = self.layouts.declared.get().and_then(|all| all.get(slot)) {
            return Some(fields);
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
            let base = wide(file.record_base - RECORD);
            all.resize(base, Vec::new());
            all.extend(file.records.iter().cloned());
            self.resolve_records(file, &mut all[base..])?;
        }
        self.layouts.declared.set(all).ok()
    }

    pub(super) fn resolve_records(
        &mut self,
        file: &super::Index<'_>,
        records: &mut [Vec<(&str, Ty)>],
    ) -> Option<()> {
        for (_, t) in records.iter_mut().flatten() {
            if *t >= SCHEMA {
                let types = file.all_types();
                let declared = file.schema_type(*t);
                *t = self.resolve(&types, declared, None, &mut Vec::new())?;
            }
        }
        Some(())
    }

    /// Find the types whose values fit in one number. The index of the constructor has
    /// the highest bits and its last field the lowest, so the numbers have the order of
    /// the values. A result needs the sign for an error.
    fn number_types(&mut self) {
        let n = wide(self.files[self.sources - 1].end().1 - RECORD);
        self.types.numbers = vec![0; n];
        // The second round finds types whose fields the first one found.
        for _ in 0..2 {
            for file in &self.files[1..self.sources] {
                for all in file.constructors.chunk_by(|a, b| a.ty == b.ty) {
                    let c = &all[0];
                    if c.variants != 0 && c.names.is_empty() && !self.types.is_generic(c.ty) {
                        let sizes = all.iter().map(|c| self.bits_of(&c.fields));
                        let most = sizes.collect::<Option<Vec<_>>>();
                        let most = most.and_then(|sizes| sizes.into_iter().max());
                        let bits = most.map(|n| n + tag_bits(c)).filter(|&n| n < 63);
                        let bits = u8::try_from(bits.map_or(0, |n| n.max(1))).unwrap();
                        self.types.numbers[wide(c.ty - RECORD)] = bits;
                    }
                }
            }
        }
    }

    fn bits_of(&self, fields: &[Ty]) -> Option<u32> {
        fields.iter().map(|&t| self.types.bits(t)).sum()
    }

    /// Where the index of the constructor starts in a type whose values are numbers.
    pub(super) fn tag_start(&self, c: &Constructor<'a>) -> Option<u32> {
        Some(self.types.bits(c.ty)? - tag_bits(c))
    }

    /// Build a value if its type is a number.
    pub(super) fn pack(&mut self, c: &Constructor<'a>, fields: &[Value]) -> Option<Val> {
        let (mut fixed, mut word) = (i64::from(c.index) << self.tag_start(c)?, None);
        for (i, &(v, _)) in fields.iter().enumerate() {
            let start = self.bits_of(&c.fields[i + 1..])?;
            if let Some(Inst::Num(n)) = self.ssa.ssa().definition(v) {
                fixed |= n << start;
                continue;
            }
            let mut part = self.ssa.binary(Bin::To, v, v, U64);
            if start != 0 {
                let start = self.ssa.int(start.into());
                part = self.ssa.binary(Bin::Shl, part, start, U64);
            }
            word = Some(match word {
                Some(word) => self.ssa.binary(Bin::Or, word, part, U64),
                None => part,
            });
        }
        let Some(mut word) = word else {
            return Some(self.ssa.bind(Inst::Num(fixed), c.ty));
        };
        if fixed != 0 {
            let ty = if fixed < SMALL { NUM } else { U64 };
            let fixed = self.ssa.bind(Inst::Num(fixed), ty);
            word = self.ssa.binary(Bin::Or, word, fixed, U64);
        }
        let value = self.ssa.binary(Bin::To, word, word, c.ty);
        for (i, field) in fields.iter().enumerate() {
            self.known.push(((value, narrow(c.slot(i))), field.0));
        }
        Some(value)
    }

    /// Read the fields of a value that the constructor `c` made, if its type is a number.
    pub(super) fn unpack(&mut self, v: Val, c: &Constructor<'a>) -> Option<()> {
        if c.fields.is_empty() || !self.types.plain(c.ty) {
            return Some(());
        }
        for (i, &t) in c.fields.iter().enumerate() {
            let key = (v, narrow(c.slot(i)));
            if self.known[self.frame.known..].iter().any(|k| k.0 == key) {
                continue;
            }
            let start = self.bits_of(&c.fields[i + 1..])?;
            let bits = self.types.bits(t)?;
            let mut part = v;
            if start != 0 {
                let start = self.ssa.int(start.into());
                part = self.ssa.binary(Bin::Shr, part, start, c.ty);
            }
            // A conversion to a type of the same size drops what is before this field.
            if (i != 0 || c.variants != 1) && !matches!(bits, 8 | 16 | 32) {
                let mask = self.ssa.int((1 << bits) - 1);
                part = self.ssa.binary(Bin::And, part, mask, c.ty);
            }
            let field = if t == BOOL {
                let zero = self.ssa.int(0);
                self.ssa.binary(Bin::Ne, part, zero, BOOL)
            } else {
                self.ssa.binary(Bin::To, part, part, t)
            };
            self.known.push((key, field));
        }
        Some(())
    }

    /// Whether a declared type is stored as numbers that compare as its values do.
    pub(super) fn by_number(&self, t: Ty, derived: Derived) -> bool {
        self.declared_type(t).is_none_or(|m| {
            let known = if derived == Derived::Compare {
                m.ordered
            } else {
                m.equality
            };
            known
                && !["equals", "compare"]
                    .iter()
                    .any(|n| m.names.contains_key(n))
        }) && t >= RECORD
            && self.types.plain(t)
            && self.constructors(t).all(|c| {
                let mut fields = c.fields.iter();
                fields.all(|&t| scalar(t) || self.by_number(t, derived))
            })
    }

    /// Find the types that a list can hold without a pointer to each item. A larger
    /// one takes too long to rebuild for a call that needs a pointer.
    pub(super) fn pack_records(&mut self) {
        self.number_types();
        self.types.flats.reserve(256);
        for file in &self.files {
            for c in &file.constructors {
                if self.types.plain(c.ty) {
                    continue;
                }
                // A result in a list has a record that says so.
                if !matches!(c.ty, TUPLES..=PAIR if c.fields.len() < 2) {
                    let tag = (c.slot(0) != 0).then_some(Some(Word::Small));
                    let mut flat = *self.types.entry(c.ty);
                    let fields = c.fields.iter().map(|&t| {
                        let word = file.word(t, c.ty)?;
                        self.types.stored_word(word)
                    });
                    flat.add(tag.into_iter().chain(fields));
                    *self.types.entry(c.ty) = flat;
                }
                for &t in &*c.fields {
                    self.types.hold(file.held(t));
                }
            }
        }
        for t in [PAIR, ERRORS] {
            *self.types.entry(t) = Flat::default();
        }
        self.pack_fields();
        self.types.flats.iter_mut().for_each(Flat::finish);
    }

    /// Find the declared records that a list can hold without a pointer to each item.
    fn pack_fields(&mut self) {
        let types = RECORD..self.files[self.sources - 1].end().1;
        let mut plain = false;
        for t in types.clone() {
            if let Some(fields @ [(name, _), ..]) = self.fields(t)
                && !name.is_empty()
            {
                for f in fields {
                    self.types.hold(Some(f.1));
                }
                let mut flat = *self.types.entry(t);
                plain |= flat.set(fields.iter().map(|f| self.types.stored(f.1)), t);
                *self.types.entry(t) = flat;
            }
        }
        if plain {
            self.types.nested = types.map(|t| self.embeds(t)).collect();
            for t in (RECORD..).take(self.types.nested.len()) {
                if self.types.nested(t) {
                    let words = self.record_words(t).unwrap();
                    let mut flat = *self.types.entry(t);
                    flat.set(words.iter().map(|&t| self.types.stored(t)), t);
                    flat.plain = false;
                    *self.types.entry(t) = flat;
                }
            }
        }
    }

    /// The types of the words that a list has for an item, if it has several.
    pub(super) fn item_words(&mut self, t: Ty) -> Option<Rc<[ItemWord]>> {
        let layout = self.types.layout(t);
        // The arguments of an open type can still change.
        let known = self.types.root(t) == layout;
        if known && let Some(item) = self.items.iter().find(|x| x.0 == layout) {
            return Some(Rc::clone(&item.1));
        }
        let words = match self.record_words(layout) {
            Some(words) => words.into_iter().map(ItemWord::plain).collect(),
            None => self.union_words(t, layout)?.into(),
        };
        if known {
            self.items.push((layout, Rc::clone(&words)));
        }
        Some(words)
    }

    fn union_words(&mut self, t: Ty, layout: Ty) -> Option<Vec<ItemWord>> {
        let n = self.types.width(layout)?;
        let mut words = vec![ItemWord::plain(U32); n.into()];
        let template = self.types.template(t);
        let mut args = self.parameters_of(template, t)?;
        let tag = usize::from(self.constructors(template).next()?.slot(0) != 0);
        for (i, word) in words[tag..].iter_mut().enumerate() {
            let mut known = false;
            for c in self.constructors(template) {
                let Some(&field) = c.fields.get(i) else {
                    word.optional = true;
                    continue;
                };
                let ty = self.schema(c.ty, field, None, &mut args)?;
                let [new, old] = [ty, word.ty].map(|t| self.types.root(t));
                if !known {
                    (word.ty, known) = (ty, true);
                } else if self.types.stored(new) != self.types.stored(old) {
                    word.mixed = true;
                    if self.wider(ty, word.ty) {
                        word.ty = ty;
                    }
                }
            }
        }
        Some(words)
    }

    /// Whether a word with values of both types needs the first one.
    fn wider(&mut self, a: Ty, b: Ty) -> bool {
        let rank = |t| match t {
            INT => 5,
            NAT => 4,
            U32 => 3,
            U16 => 2,
            // A list can be large, so nothing can treat it as a record.
            RECORD..=END_RECORD => 0,
            _ => 1,
        };
        let [a, b] = [a, b].map(|t| self.types.layout(t));
        rank(self.types.stored(a)) > rank(self.types.stored(b))
    }

    /// Whether the fields of small records can go in this one.
    fn embeds(&self, t: Ty) -> bool {
        let fields = self.fields(t).unwrap_or_default();
        let words = |f: &(&str, Ty)| self.types.inner(f.1).map_or(1, usize::from);
        let total: usize = fields.iter().map(words).sum();
        (fields.len() + 1..=16).contains(&total) && fields.iter().all(|f| !f.0.is_empty())
    }

    pub(super) fn project(&mut self, v: Val, t: Ty, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        if self.kind() == EffectIdent {
            self.allow_effect()?;
        }
        let name = self.take_name()?;
        if self.take(CallParen).is_some() {
            let owner = self.types.template(t);
            let def = self.method_named(owner, name)?;
            return self.call(def, Some((v, t)), next);
        }
        let template = self.types.template(t);
        if self.frame.file.prelude.sealed.contains(&template) {
            return self.types.fail("the fields of this type are private");
        }
        self.check_receiver(v, t, name)?;
        // `Id(s) : {slot: Nat}` also has a field `slot`.
        let mut shape = match self.shape_of(template) {
            Some(c) => Some((c, self.parameters_of(c.ty, t)?)),
            None => None,
        };
        Some(self.field(shape.as_mut(), (v, t), name)?.1)
    }

    /// Reading p.x on an unsigned parameter asks for a record. Within
    /// Point it asks for a Point if Point declares x.
    fn check_receiver(&mut self, v: Val, t: Ty, name: &str) -> Option<()> {
        let frame = &self.frame;
        let file = frame.file;
        if frame.arity == 0
            || frame.inline.is_some()
            || file.in_library()
            || file.methods.is_empty() && file.prelude.types.is_empty()
        {
            return Some(());
        }
        let instance = &self.instances[frame.id];
        let (_, d) = self.definition(instance.def);
        if file.tokens[d.start()].kind != Ident {
            return Some(());
        }
        let Some(i) = self.locals[frame.outer..]
            .iter()
            .take(d.arity())
            .position(|l| l.2 == v)
        else {
            return Some(());
        };
        let layout = self.types.layout(t);
        if file
            .signature(d)
            .is_some_and(|s| !matches!(s.args[i], super::Type::Variable(..)))
        {
            return Some(());
        }
        if let Some(m) = file.methods.iter().find(|m| m.body.contains(&d.start()))
            && self.fields(m.ty)?.iter().any(|f| f.0 == name)
        {
            return self.types.unify(layout, m.ty);
        }
        if self.declared_type(layout).is_some() {
            return self.types.fail("expected a record");
        }
        Some(())
    }

    /// The field of a record, or of the constructor `shape` if there is one.
    pub(super) fn field(
        &mut self,
        shape: Option<&mut Shape<'a>>,
        (v, t): Value,
        name: &str,
    ) -> Option<(usize, Value)> {
        if let Some(shape) = shape {
            let (c, args) = shape;
            let i = c.names.iter().position(|&n| n == name)?;
            let t = self.schema(c.ty, c.fields[i], None, args)?;
            self.unpack(v, c)?;
            let value = (self.field_of(v, c.slot(i), t), t);
            self.field_errors(c.ty, (name, NAMED_FIELD), value);
            return Some((i, value));
        }
        let layout = self.types.layout(t);
        let fields = self.fields(layout)?;
        let i = fields.iter().position(|f| f.0 == name)?;
        let ty = fields[i].1;
        let value = (self.member((v, layout), i)?, ty);
        self.field_errors(layout, (name, NAMED_FIELD), value);
        Some((i, value))
    }
}
