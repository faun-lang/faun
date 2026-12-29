//! The text of a value in the form of its source, for `inspect` and `${…}`.
use super::{Front, Value, derive::Derived};
use crate::{
    check::{BOOL, F64, FAILED, TEXT, Ty, U32, payload},
    index::Constructor,
    ssa::{Bin, Host, Val},
    standard::{lookup, ty},
};
use std::iter::repeat;

impl<'a> Front<'a, '_> {
    /// The text that `inspect` gives for a value.
    pub(super) fn inspect(&mut self, v: Value) -> Option<Val> {
        let v = self.boxed(v)?;
        let t = self.types.fix(v.1)?;
        let layout = self.types.layout(t);
        if layout == FAILED || payload(layout).is_some() {
            return self.types.fail("can't show a result or its error");
        }
        let own = if let Some(own) = self.own(t, Derived::Inspect) {
            own
        } else if self.composite(t) {
            let empty = self.ssa.literal([], TEXT);
            let args = [v, (empty, TEXT)];
            return Some(self.invoke_values(Derived::Inspect.definition()?, &args)?.0);
        } else {
            let owner = match self.types.root(t) {
                TEXT => ty::STR,
                F64 => ty::F64,
                BOOL => return Some(self.flag_text(v.0)),
                t if self.numeric_entry(t, "inspect").is_some() => {
                    return self.interpolation(v.0, t, false);
                }
                _ => ty::LIST,
            };
            self.library_def(lookup(owner, "inspect")?)?
        };
        let (text, t) = self.invoke_values(own, &[v])?;
        self.types.unify(t, TEXT)?;
        Some(text)
    }

    fn add_text(&mut self, out: Val, text: &str) -> Val {
        let text = self.ssa.literal(text.bytes().map(i64::from), TEXT);
        self.ssa.host(Host::Concat, &[out, text], TEXT)
    }

    /// Add the text of a value to `out`.
    pub(super) fn derive_inspect(&mut self, v: Val, t: Ty, out: Val) -> Option<Val> {
        let template = self.types.template(t);
        let all: Vec<_> = self.constructors(template).collect();
        if all.is_empty() {
            let fields = self.fields(t)?.iter().enumerate();
            let fields = fields.map(|(i, f)| (f.0, i, f.1)).collect();
            let methods = self.home(template).map_or(&[][..], |f| &f.methods);
            let Some(wrapper) = methods.iter().find(|m| m.ty == template) else {
                return self.inspect_fields(v, fields, out);
            };
            let out = self.add_text(out, &format!("{}(", wrapper.name));
            let out = self.inspect_fields(v, fields, out)?;
            return Some(self.add_text(out, ")"));
        }
        self.inspect_cases(v, t, &all, out)
    }

    fn inspect_cases(
        &mut self,
        v: Val,
        t: Ty,
        all: &[&'a Constructor<'a>],
        out: Val,
    ) -> Option<Val> {
        let (c, rest) = all.split_first()?;
        if rest.is_empty() {
            return self.inspect_case(v, t, c, out);
        }
        let tag = self.field_of(v, 0, U32);
        let index = self.ssa.int(c.index.into());
        let test = self.ssa.binary(Bin::Eq, tag, index, BOOL);
        let yes = self.ssa.start();
        let known = self.known.len();
        let same = self.inspect_case(v, t, c, out)?;
        self.known.truncate(known);
        let no = self.ssa.start();
        let other = self.inspect_cases(v, t, rest, out)?;
        self.known.truncate(known);
        Some(self.ssa.join(test, (yes, [same]), (no, [other]), [TEXT]))
    }

    fn inspect_case(&mut self, v: Val, t: Ty, c: &Constructor<'a>, out: Val) -> Option<Val> {
        let mut args = self.parameters_of(c.ty, t)?;
        let names = c.names.iter().copied().chain(repeat(""));
        let fields = names.zip(&*c.fields).enumerate();
        let fields: Vec<_> = fields
            .map(|(i, (name, &f))| Some((name, i + 1, self.schema(c.ty, f, None, &mut args)?)))
            .collect::<Option<_>>()?;
        if c.name.is_empty() {
            return self.inspect_fields(v, fields, out);
        }
        let out = self.add_text(out, c.name);
        if fields.is_empty() {
            return Some(out);
        }
        if c.names.is_empty() {
            return self.inspect_fields(v, fields, out);
        }
        let out = self.add_text(out, "(");
        let out = self.inspect_fields(v, fields, out)?;
        Some(self.add_text(out, ")"))
    }

    /// The fields of a tuple or constructor have no names.
    fn inspect_fields(
        &mut self,
        v: Val,
        mut fields: Vec<(&str, usize, Ty)>,
        mut out: Val,
    ) -> Option<Val> {
        let named = fields.first().is_some_and(|f| !f.0.is_empty());
        let (open, close) = if named { ("{", "}") } else { ("(", ")") };
        fields.sort_by_key(|f| f.0);
        let mut before = String::from(open);
        for (name, i, t) in fields {
            before.push_str(name);
            before.push_str(if named { ": " } else { "" });
            out = self.add_text(out, &before);
            let field = (self.field_of(v, i, t), t);
            let text = self.inspect(field)?;
            out = self.ssa.host(Host::Concat, &[out, text], TEXT);
            before = String::from(", ");
        }
        Some(self.add_text(out, close))
    }
}
