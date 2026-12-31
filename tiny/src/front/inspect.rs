//! The text of a value in the form of its source, for `inspect` and `${…}`.
use super::{Front, Value, derive::Derived};
use crate::{
    check::{BOOL, F64, FAILED, TEXT, Ty, payload},
    index::Constructor,
    ssa::{Bin, Host, Val},
    standard::{lookup, ty},
};
use std::iter::repeat;

impl<'a> Front<'a, '_> {
    /// The text that `inspect` gives for a value.
    pub(super) fn inspect(&mut self, v: Value) -> Option<Val> {
        if self.is_error(v) {
            return self.error_text(v.0, None);
        }
        if v.1 == FAILED {
            return self.types.fail("can't show an error that was stored");
        }
        if self.is_result(v.1) || self.carries(v) {
            return self.inspect_result(v);
        }
        if self.types.is_never(v.1) {
            return Some(self.ssa.literal([], TEXT));
        }
        let v = self.boxed(v)?;
        self.decide_errors(v.1)?;
        let t = self.types.fix(v.1)?;
        let layout = self.types.layout(t);
        if layout == FAILED || payload(layout).is_some() {
            return self.types.fail("can't show a result or its error");
        }
        let own = if let Some(own) = self.own(t, Derived::Inspect) {
            own
        } else if self.composite(t) {
            return self.inspect_composite(v, t);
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

    fn inspect_composite(&mut self, v: Value, t: Ty) -> Option<Val> {
        let template = self.types.template(t);
        if self.declared_type(template).is_some_and(|m| !m.printable)
            && !self.home(template)?.in_library()
        {
            return self.types.fail("this type has no inspect method");
        }
        let empty = self.ssa.literal([], TEXT);
        let args = [v, (empty, TEXT)];
        Some(self.invoke_values(Derived::Inspect.definition()?, &args)?.0)
    }

    /// `Ok(value)` or `Error(error)`.
    fn inspect_result(&mut self, v: Value) -> Option<Val> {
        let (value, error) = self.halves(v)?;
        let value = self.boxed(value)?;
        let test = self.succeeds(value.0, true);
        let yes = self.ssa.start();
        let known = self.known.len();
        let ok = self.success(value)?;
        let ok = self.inspect(ok)?;
        let ok = self.tagged(ty::OK, ok);
        self.known.truncate(known);
        let no = self.ssa.start();
        let error = self.error_text(value.0, error)?;
        let error = self.tagged(ty::ERROR, error);
        Some(self.join(test, (yes, (ok, TEXT)), (no, (error, TEXT)))?.0)
    }

    /// The text of the error in a result, which is its name or a value.
    pub(super) fn error_text(&mut self, code: Val, error: Option<Value>) -> Option<Val> {
        if let Some(error) = error {
            self.decide_error(error.1)?;
            let error = self.held(error)?;
            if self.unknown_error(error.1) {
                // No function returns an error.
                return Some(self.ssa.literal([], TEXT));
            }
            return self.inspect(error);
        }
        let Some(names) = self.error_names(code) else {
            return self.types.fail("can't show the errors of this result");
        };
        let mut text = self.ssa.literal([], TEXT);
        for (number, name) in names {
            let number = self.ssa.int(number);
            let same = self.ssa.binary(Bin::Eq, code, number, BOOL);
            let name = self.ssa.literal(name.bytes().map(i64::from), TEXT);
            text = self.ssa.select(same, name, text, TEXT);
        }
        Some(text)
    }

    fn tagged(&mut self, tag: &str, text: Val) -> Val {
        let start = self
            .ssa
            .literal(tag.bytes().chain(*b"(").map(i64::from), TEXT);
        let start = self.ssa.host(Host::Concat, &[start, text], TEXT);
        self.add_text(start, ")")
    }

    pub(super) fn add_text(&mut self, out: Val, text: &str) -> Val {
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
        let test = self.has_tag(v, c);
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
            .map(|(i, (name, &f))| Some((name, c.slot(i), self.schema(c.ty, f, None, &mut args)?)))
            .collect::<Option<_>>()?;
        if c.name.is_empty() {
            return self.inspect_fields(v, fields, out);
        }
        let out = self.add_text(out, crate::index::written_name(c.name));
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
        if fields.is_empty() {
            return Some(self.add_text(out, "{}"));
        }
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
