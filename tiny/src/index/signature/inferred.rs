//! Specialize a scheme in the file's type tables. The terms live only for inference.
use super::{Def, FieldErrors, Index, Ty, Type, mark, narrow, tuple, ty, wide};
use crate::{
    check::{ERRORS, TUPLES},
    index::{FAILS, MAX_FIELDS, NAMED_FIELD, OPEN, written_name},
    infer::Shape,
};

impl Shape {
    fn variable(&self) -> bool {
        match self {
            Self::Variable(_) => true,
            Self::Tuple(args) | Self::Named(_, args) => args.iter().any(Self::variable),
            Self::Record(fields) => fields.iter().any(|(_, t)| t.variable()),
            _ => false,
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
        let Some((mut d, vars)) = self.inferred(self.defs[def], parts, limit) else {
            return;
        };
        d.patterns |= u8::from(limited) * OPEN;
        self.defs[def] = d;
        if !self.numbers.is_empty() {
            self.name_variables(d.signature, vars);
        }
    }

    pub(crate) fn sign_empty(&mut self, at: u32, value: &'a Shape, limit: Ty) {
        if let Some((def, _)) = self.inferred(Def::new(0, 0, 0), std::slice::from_ref(value), limit)
        {
            self.empties.insert(at, def);
        }
    }

    fn inferred(
        &mut self,
        mut d: Def,
        parts: &'a [Shape],
        limit: Ty,
    ) -> Option<(Def, Vec<&'a str>)> {
        let records = self.records.len();
        let start = self.signatures.len();
        let count = self.outcomes.len();
        let arity = d.arity();
        let mut vars = Vec::new();
        let offset = if parts.len() == 1 && arity > 0 {
            let old = wide(d.signature.checked_sub(1)?);
            let args = self.signatures.get(old..old + arity)?.to_vec();
            self.signatures.extend(args);
            arity
        } else {
            0
        };
        (parts.len() + offset == arity + 1).then_some(())?;
        self.signatures.resize(start + arity + 1, Type::Data(0));
        let mut given = 0;
        for (i, shape) in parts.iter().enumerate() {
            let at = start + i + offset;
            let returns = at == start + arity;
            if returns {
                given = vars.len();
            }
            self.signatures[at] = match shape {
                Shape::Function(types) if !returns => {
                    let first = self.shape_parts(types, &mut vars)?;
                    Type::Callback(first, (types.len() - 1).try_into().ok()?)
                }
                _ => self.shape(shape, &mut vars)?,
            };
            if let Some(set) = self.shape_errors(shape, false) {
                self.outcomes.push((narrow(at), set));
            }
            if let Shape::Named(_, args) = shape
                && let [value, _] = &args[..]
                && let Some(set) = self.shape_set(value)
            {
                self.values.push((narrow(at), set));
            }
        }
        if self.record_base + narrow(self.records.len()) > limit {
            self.records.truncate(records);
            return None;
        }
        mark(
            &mut d,
            &vars,
            given,
            &self.signatures[start..=start + arity],
        );
        d.signature = (start + 1).try_into().ok()?;
        d.patterns |= u8::from(self.outcomes.len() > count) * FAILS;
        Some((d, vars))
    }

    fn shape_parts(&mut self, args: &'a [Shape], vars: &mut Vec<&'a str>) -> Option<u32> {
        let start = self.signatures.len();
        self.signatures.resize(start + args.len(), Type::Data(0));
        for (i, arg) in args.iter().enumerate() {
            self.signatures[start + i] = self.shape(arg, vars)?;
        }
        Some(narrow(start))
    }

    fn shape(&mut self, shape: &'a Shape, vars: &mut Vec<&'a str>) -> Option<Type> {
        match shape {
            Shape::Variable(name) => {
                let i = vars.iter().position(|&n| n == name).unwrap_or_else(|| {
                    vars.push(name);
                    vars.len() - 1
                });
                Some(Type::Variable(i.try_into().ok()?, false))
            }
            Shape::Hole => {
                vars.push("_");
                Some(Type::Variable((vars.len() - 1).try_into().ok()?, false))
            }
            Shape::Tuple(items) => self.shape_apply(tuple(items.len())?, items, vars),
            Shape::Function(_) => None,
            Shape::Named(name, args) => match (name.as_str(), &args[..]) {
                (ty::LIST, [item]) => {
                    let item = self.shape(item, vars)?;
                    self.list_type(item)
                }
                (ty::RESULT, [value, error]) => {
                    let value = self.shape(value, vars)?;
                    if self.shape_set(error).is_some() && self.shape_union(error).is_none() {
                        return self.result_type(value);
                    }
                    self.error_values = true;
                    let error = self.shape(error, vars)?;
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
                            .map(|arg| self.shape(arg, vars))
                            .collect::<Option<Vec<_>>>()?;
                        return self.substitute(t, &args);
                    }
                    let template = self.scalar(name)?;
                    (self.parameters(template) == args.len()).then_some(())?;
                    self.shape_apply(template, args, vars)
                }
            },
            Shape::Record(fields) if fields.is_empty() => Some(Type::Data(TUPLES.try_into().ok()?)),
            Shape::Record(fields) => {
                let fields = fields.iter().map(|(name, t)| (name.as_str(), t));
                if let Some(t) = self.record_shape(fields.clone(), Shape::variable, |file, t| {
                    file.shape(t, vars)
                }) {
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
                if let Some(t) = self.match_set(tags, |file, arg| file.shape(arg, vars)) {
                    return Some(t);
                }
                let set = self.shape_set(shape)?;
                self.shape_union(shape)
                    .or_else(|| Some(Type::Data(self.plain_set(set)?.try_into().ok()?)))
            }
        }
    }

    fn shape_apply(&mut self, ty: Ty, args: &'a [Shape], vars: &mut Vec<&'a str>) -> Option<Type> {
        let at = narrow(self.signatures.len());
        self.signatures.push(Type::Data(ty.try_into().ok()?));
        self.shape_parts(args, vars)?;
        Some(Type::Applied(at, args.len().try_into().ok()?))
    }

    fn shape_field(&mut self, shape: &'a Shape, place: (&'a str, u32)) -> Option<Ty> {
        let mut vars = Vec::new();
        let t = self.shape(shape, &mut vars)?;
        vars.is_empty().then_some(())?;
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
                    let mut vars = Vec::new();
                    let ty = file.shape(t, &mut vars)?;
                    vars.is_empty().then(|| file.field_type(ty))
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
