//! Specialize a scheme in the file's type tables. The terms live only for inference.
use super::{Def, FieldErrors, Index, Ty, Type, mark, narrow, tuple, ty, wide};
use crate::{
    check::{ERRORS, TUPLES},
    index::{FAILS, MAX_FIELDS, NAMED_FIELD, OPEN, written_name},
    infer::Shape,
};

/// A result hole can precede other declarations already in the table.
fn note(sets: &mut Vec<(u32, u32)>, at: usize, set: u32) {
    let at = narrow(at);
    if sets.last().is_none_or(|last| last.0 < at) {
        sets.push((at, set));
    } else {
        match sets.binary_search_by_key(&at, |s| s.0) {
            Ok(i) => sets[i].1 = set,
            Err(i) => sets.insert(i, (at, set)),
        }
    }
}

impl Shape {
    fn variable(&self) -> bool {
        match self {
            Self::Variable(_) => true,
            Self::Hole(_) => false,
            Self::Tuple(args) | Self::Function(args) | Self::Named(_, args) => {
                args.iter().any(Self::variable)
            }
            Self::Record(fields) => fields.iter().any(|(_, t)| t.variable()),
            Self::Tags(tags) => tags
                .iter()
                .any(|(_, fields)| fields.iter().any(Self::variable)),
        }
    }
}

impl<'a> Index<'a> {
    pub(crate) fn sign_inferred(
        &mut self,
        def: usize,
        parts: &'a [Shape],
        limited: bool,
        limit: Ty,
    ) {
        let Some(mut d) = self.inferred(self.defs[def], parts, limit) else {
            return;
        };
        d.patterns |= u8::from(limited) * OPEN;
        self.defs[def] = d;
    }

    pub(crate) fn sign_empty(&mut self, at: u32, value: &'a Shape, limit: Ty) {
        if let Some(def) = self.inferred(Def::new(0, 0, 0), std::slice::from_ref(value), limit) {
            self.empties.insert(at, def);
        }
    }

    fn inferred(&mut self, mut d: Def, parts: &'a [Shape], limit: Ty) -> Option<Def> {
        let records = self.records.len();
        let count = self.outcomes.len();
        let arity = d.arity();
        let start = if parts.len() == 1 && arity > 0 {
            // Fill the result in place. Keep the parameters and their error sets.
            let start = wide(d.signature.checked_sub(1)?);
            self.signatures.get(start + arity)?;
            start
        } else {
            (parts.len() == arity + 1).then_some(())?;
            let start = self.signatures.len();
            self.signatures.resize(start + parts.len(), Type::Data(0));
            start
        };
        let offset = arity + 1 - parts.len();
        for (i, shape) in parts.iter().enumerate() {
            let at = start + i + offset;
            let returns = at == start + arity;
            self.signatures[at] = match shape {
                Shape::Function(types) if !returns => {
                    let first = self.shape_parts(types)?;
                    Type::Callback(first, (types.len() - 1).try_into().ok()?)
                }
                _ => self.shape(shape)?,
            };
            self.note_errors(shape, at);
        }
        if self.record_base + narrow(self.records.len()) > limit {
            self.records.truncate(records);
            return None;
        }
        mark(
            &mut d,
            parts.iter().filter(|t| t.variable()).count(),
            false,
            &self.signatures[start..=start + arity],
        );
        d.signature = (start + 1).try_into().ok()?;
        d.patterns |= u8::from(self.outcomes.len() > count) * FAILS;
        Some(d)
    }

    fn note_errors(&mut self, shape: &'a Shape, at: usize) {
        if let Some(set) = self.shape_errors(shape, false) {
            note(&mut self.outcomes, at, set);
        }
        if let Shape::Named(name, args) = shape
            && name == ty::RESULT
            && let [value, _] = &args[..]
            && let Some(set) = self.shape_set(value)
        {
            note(&mut self.values, at, set);
        }
    }

    fn shape_parts(&mut self, args: &'a [Shape]) -> Option<u32> {
        let start = self.signatures.len();
        self.signatures.resize(start + args.len(), Type::Data(0));
        for (i, arg) in args.iter().enumerate() {
            self.signatures[start + i] = self.shape(arg)?;
        }
        Some(narrow(start))
    }

    fn shape(&mut self, shape: &'a Shape) -> Option<Type> {
        match shape {
            Shape::Variable(slot) | Shape::Hole(slot) => {
                Some(Type::Variable((*slot).try_into().ok()?, false))
            }
            Shape::Tuple(items) => self.shape_apply(tuple(items.len())?, items),
            Shape::Function(_) => None,
            Shape::Named(name, args) => self.shape_named(shape, name, args),
            Shape::Record(fields) if fields.is_empty() => Some(Type::Data(TUPLES.try_into().ok()?)),
            Shape::Record(fields) => {
                let fields = fields.iter().map(|(name, t)| (name.as_str(), t));
                if let Some(t) = self.record_shape(fields.clone(), Shape::variable, Self::shape) {
                    return Some(t);
                }
                (fields.len() <= MAX_FIELDS).then_some(())?;
                let first = self.fields.len();
                let fields =
                    fields.map(|(name, t)| Some((name, self.shape_field(t, (name, NAMED_FIELD))?)));
                let fields = fields.collect::<Option<Vec<_>>>()?;
                let ty = self.layout(fields, false)?;
                self.own_fields(first, ty);
                Some(Type::Data(ty.try_into().ok()?))
            }
            Shape::Tags(tags) if tags.is_empty() => Some(Type::Never),
            Shape::Tags(tags) => {
                let tags = tags
                    .iter()
                    .map(|(name, fields)| (written_name(name), fields.as_slice()));
                if let Some(t) = self.match_set(tags, Self::shape) {
                    return Some(t);
                }
                let set = self.shape_set(shape)?;
                self.shape_union(shape)
                    .or_else(|| Some(Type::Data(self.plain_set(set)?.try_into().ok()?)))
            }
        }
    }

    fn shape_named(&mut self, shape: &'a Shape, name: &'a str, args: &'a [Shape]) -> Option<Type> {
        match (name, args) {
            (ty::LIST, [item]) => {
                let item = self.shape(item)?;
                self.list_type(item)
            }
            (ty::RESULT, [value, error]) => {
                let value = self.shape(value)?;
                if self.shape_set(error).is_some() && self.shape_union(error).is_none() {
                    return self.result_type(value);
                }
                self.error_values = true;
                let error = self.shape(error)?;
                self.outcome_type(value, error)
            }
            (name, []) => self.alias(name).or_else(|| {
                let set = self.shape_set(shape)?;
                Some(Type::Data(self.plain_set(set)?.try_into().ok()?))
            }),
            (name, args) => {
                if let Some(&(_, count, t)) = self.templates.iter().find(|a| a.0 == name) {
                    (args.len() == count).then_some(())?;
                    let args = args
                        .iter()
                        .map(|arg| self.shape(arg))
                        .collect::<Option<Vec<_>>>()?;
                    return self.substitute(t, &args);
                }
                let template = self.scalar(name)?;
                (self.parameters(template) == args.len()).then_some(())?;
                self.shape_apply(template, args)
            }
        }
    }

    fn shape_apply(&mut self, ty: Ty, args: &'a [Shape]) -> Option<Type> {
        let at = narrow(self.signatures.len());
        self.signatures.push(Type::Data(ty.try_into().ok()?));
        self.shape_parts(args)?;
        Some(Type::Applied(at, args.len().try_into().ok()?))
    }

    fn shape_field(&mut self, shape: &'a Shape, place: (&'a str, u32)) -> Option<Ty> {
        let t = self.shape(shape)?;
        (!shape.variable() && !matches!(shape, Shape::Hole(_))).then_some(())?;
        if let Some(set) = self.shape_errors(shape, false) {
            self.fields.push(FieldErrors {
                owner: 0,
                place,
                set,
            });
        }
        Some(self.field_type(t))
    }

    fn shape_union(&mut self, shape: &'a Shape) -> Option<Type> {
        if let Shape::Named(name, _) = shape {
            return self.alias(name);
        }
        let Shape::Tags(tags) = shape else {
            return None;
        };
        tags.iter().any(|t| !t.1.is_empty()).then_some(())?;
        let first = self.fields.len();
        let mut all = Vec::with_capacity(tags.len());
        for (label, fields) in tags {
            let name = self.shape_error_name(label, fields);
            let fields = fields
                .iter()
                .enumerate()
                .map(|(i, t)| self.shape_field(t, (name, narrow(i))));
            all.push((label.as_str(), fields.collect::<Option<_>>()?));
        }
        self.union_of(all);
        self.own_fields(first, ERRORS);
        Some(Type::Data(ERRORS.try_into().ok()?))
    }

    fn shape_error_name(&mut self, label: &'a str, fields: &'a [Shape]) -> &'a str {
        self.choose_error(label, fields.is_empty(), |file| {
            fields
                .iter()
                .map(|t| {
                    let ty = file.shape(t)?;
                    (!t.variable() && !matches!(t, Shape::Hole(_))).then(|| file.field_type(ty))
                })
                .collect()
        })
    }

    fn shape_set(&mut self, shape: &'a Shape) -> Option<u32> {
        match shape {
            Shape::Named(name, args) if args.is_empty() => {
                self.errors.iter().find(|e| e.0 == name).map(|e| e.1)
            }
            Shape::Tags(tags) => {
                let set = tags
                    .iter()
                    .map(|(name, fields)| (self.shape_error_name(name, fields), fields.len()))
                    .collect();
                Some(self.store_set(set))
            }
            _ => None,
        }
    }

    fn shape_errors(&mut self, shape: &'a Shape, nested: bool) -> Option<u32> {
        match shape {
            Shape::Named(name, args) if name == ty::RESULT => self.shape_set(args.get(1)?),
            Shape::Named(name, args) if !nested && name == ty::LIST => {
                self.shape_errors(args.first()?, true)
            }
            Shape::Tuple(items) => {
                let mut results = items.iter().filter(|t| {
                    matches!(t, Shape::Variable(_))
                        || matches!(t, Shape::Named(name, _) if name == ty::RESULT)
                });
                let (first, None) = (results.next()?, results.next()) else {
                    return None;
                };
                self.shape_errors(first, true)
            }
            _ if !nested => self.shape_set(shape),
            _ => None,
        }
    }
}
