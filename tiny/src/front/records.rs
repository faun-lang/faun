// A closed record has one word per field in declaration order.
use super::{Aggregate, Arg, DefId, Front, Value};
use crate::{
    check::{
        EMPTY, END_RECORD, NAMED, NAT, NUM, NUMS, RECORD, RESULT, ROWS, STRIDE, TEXTS, Ty, Types,
        inner, integer, leaf, numerals, scalar,
    },
    index::{Constructor, SCHEMA},
    ssa::{Val, narrow, wide},
    standard::ty,
};
use faun_syntax::lex::Kind::{
    CallParen, Colon, Comma, Dot, Ident, LBrace, LBracket, LParen, RBrace, RBracket, RParen, Star,
};
use faun_syntax::lex::Token;

/// A named constructor and the arguments to its type.
pub(super) type Shape<'a> = (&'a Constructor<'a>, super::signature::Bindings);

impl<'a> Front<'a, '_> {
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
    pub(super) fn field_type(&mut self, t: Ty, i: usize, declared: Ty) -> (Ty, Ty) {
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
            let value = self.initializer(path, &mut spread, next)?;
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
        self.whole_record(&mut values[..count], owner, spread)
    }

    pub(super) fn whole_record(
        &mut self,
        values: &mut [(&'a str, Value)],
        owner: Option<Ty>,
        spread: Option<Value>,
    ) -> Option<Value> {
        let file = self.frame.file;
        let ty = match (owner, spread) {
            (Some(t), None) | (None, Some((_, t))) => t,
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
                if let Some((ty, _)) = own.next() {
                    match own.next() {
                        None => ty,
                        Some(_) => self.record_with(values)?,
                    }
                } else if let Some(&(ty, _)) = shared.next() {
                    shared.next().is_none().then_some(ty)?
                } else {
                    return self.named_record(values);
                }
            }
        };
        self.fill_record(ty, values, spread, owner.is_none() && spread.is_none())
    }

    /// The only record of the file whose fields have the names and types of `values`.
    #[cold]
    fn record_with(&mut self, values: &[(&'a str, Value)]) -> Option<Ty> {
        let file = self.frame.file;
        let types: Vec<_> = values
            .iter()
            .map(|v| (v.0, self.types.root(v.1.1)))
            .collect();
        let mut all = file
            .layouts()
            .filter(|(_, f)| f.len() == types.len() && f.iter().all(|f| types.contains(f)));
        let (ty, _) = all.next()?;
        all.next().is_none().then_some(ty)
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
            return DefId::new(super::Derived::ALL.len() + 1);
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
        self.expr(next)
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
                let mut fields = [("", (Val::NONE, 0)); 14];
                let n = self.with_paths(old, group, &mut fields)?;
                self.fill_record(old.1, &mut fields[..n], Some(old), false)?
            };
            *values.get_mut(count)? = (name, value);
            count += 1;
            paths = rest;
        }
        Some(count)
    }

    /// Field order gives each set of names a single constructor.
    pub(super) fn named_record(&mut self, values: &mut [(&'a str, Value)]) -> Option<Value> {
        values.sort_unstable_by_key(|v| v.0);
        if !matches!(values.len(), 1..=8) || values.windows(2).any(|v| v[0].0 == v[1].0) {
            return None;
        }
        let names = || values.iter().map(|v| v.0);
        for (i, slot) in self.layouts.shapes.iter().enumerate() {
            let c = slot.get_or_init(|| {
                let ty = NAMED + narrow(i);
                self.types.declare(ty, values.len());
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

    pub(super) fn named_shape(&mut self, t: Ty) -> Option<Shape<'a>> {
        let template = self.types.template(t);
        let named = (NAMED..RESULT).contains(&template);
        let c = named.then(|| self.constructors(template))?.next()?;
        Some((c, self.parameters_of(c.ty, t)?))
    }

    fn fill_record(
        &mut self,
        ty: Ty,
        values: &mut [(&'a str, Value)],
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
        Some((
            self.ssa.record(slots.into_iter().take(fields.len()), ty),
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
            Some(self.small_record(result)?[0].1)
        };
        let mut split = false;
        for &arg in &self.args[f.args()] {
            let Arg::Data(t) = arg else { return None };
            if !scalar(t) {
                self.small_record(t)?;
                split = true;
            }
        }
        // A walk over a list passes a record on at every step. A pointer takes
        // one register.
        let fields = split && !self.definition(f.def).1.matched();
        (fields || output.is_some()).then_some(Aggregate { fields, output })
    }

    pub(super) fn pass_fields(&mut self, id: usize, base: usize) -> Option<()> {
        let packed = self.inputs.split_off(base);
        let mut rest = packed.into_iter();
        for i in self.instances[id].args() {
            let arg = self.args[i];
            let Some(types) = self.separate(arg) else {
                let slots = self.slots(arg);
                self.inputs.extend(rest.by_ref().take(slots));
                continue;
            };
            let v = rest.next()?;
            for (j, &ty) in types.iter().enumerate() {
                let field = self.ssa.field(v, j, ty);
                self.inputs.push(field);
            }
        }
        // What the function itself captures follows its arguments.
        self.inputs.extend(rest);
        Some(())
    }

    pub(super) fn small_record(&self, t: Ty) -> Option<&'a [(&'a str, Ty)]> {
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
            let base = all.len();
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

    /// Find the records that a list can hold without a pointer to each. A
    /// larger record takes too long to rebuild for a call that needs a pointer.
    pub(super) fn pack_records(&mut self) {
        let n: usize = self.files.iter().map(|f| f.records.len()).sum();
        let width = |i| {
            let fields = self.flat_record(RECORD + narrow(i))?;
            u8::try_from(fields.len()).ok().filter(|&n| n <= 4)
        };
        let widths = (0..n).map(|i| width(i).unwrap_or(0));
        if widths.clone().any(|n| n != 0) {
            self.types.widths = widths.collect();
        }
    }

    pub(super) fn project(&mut self, v: Val, t: Ty, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let name = self.take(Ident)?;
        if self.take(CallParen).is_some() {
            let owner = self.types.template(t);
            let def = self.method_named(owner, name)?;
            return self.call(def, Some((v, t)), next);
        }
        self.check_receiver(v, t, name)?;
        let mut shape = self.named_shape(t);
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
            return Some((i, (self.field_of(v, c.slot(i), t), t)));
        }
        let layout = self.types.layout(t);
        let fields = self.fields(layout)?;
        let i = fields.iter().position(|f| f.0 == name)?;
        let (ty, link) = self.field_type(t, i, fields[i].1);
        let field = self.ssa.field(v, i, ty);
        Some((i, self.with_items(field, ty, link)))
    }
}
