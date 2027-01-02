//! Run the expectations of a package, and write the parts of those that are false.
use super::{Front, Value};
use crate::{
    check::{BOOL, FAILED, TEXT, Ty, U64},
    explain::{END, Form, START},
    index::Trace,
    ssa::{Host, Val},
};
use faun_syntax::lex::Kind::{Comma, Number};

impl Front<'_, '_> {
    /// Write `+` or `-` after each expectation, so that the last one shows where the
    /// program stopped.
    pub(super) fn expectations(&mut self) -> Option<Value> {
        for &def in self.tests? {
            let (holds, t) = self.invoke_values(def, &[])?;
            self.types.unify(t, BOOL)?;
            let [yes, no] = (*b"+-").map(|b| self.ssa.literal([i64::from(b)], TEXT));
            let text = self.ssa.select(holds, yes, no, TEXT);
            self.ssa.host(Host::WriteBytes, &[text], U64);
            self.flush();
        }
        let (code, t) = (self.ssa.int(0), self.types.never());
        Some((self.ssa.host(Host::Exit, &[code], t), t))
    }

    /// The call that [`crate::explain`] adds around an expression, after its `(`.
    pub(super) fn traced(&mut self, next: u16) -> Option<Value> {
        let call = self.frame.tokens[self.frame.at - 2].start;
        let number = self.take(Number)?;
        self.eat(Comma)?;
        let form = if self.frame.tokens[self.frame.at + 1].kind == Comma {
            let form = self.take(Number)?;
            self.eat(Comma)?;
            form
        } else {
            ""
        };
        self.move_places(call);
        let locals = self.locals.len();
        let value = self.expr(next)?;
        self.locals.truncate(locals);
        self.end_args()?;
        if form == Form::RAN {
            self.write_record(number, "", None);
            return Some(value);
        }
        self.write_part(number, value)?;
        if form == Form::SIDES {
            let (mut left, mut right) = self.sides.take()?;
            if [left.1, right.1].contains(&FAILED) {
                // The other side knows what a written error belongs to.
                (left, right) = self.alike(left, right)?;
            }
            self.write_part(number, left)?;
            self.write_part(number, right)?;
        }
        Some(value)
    }

    /// What depends on the type of an expression looks for it by its place. Here that
    /// is where `call` was.
    const fn move_places(&mut self, call: u32) {
        let start = self.frame.tokens[self.frame.at].start;
        if self.place.0 == call {
            self.place.0 = start;
        }
        if let Some(place) = &mut self.place_errors
            && place.0 == call
        {
            place.0 = start;
        }
        if let Some(compared) = &mut self.compared
            && compared.0 == call
        {
            compared.0 = start;
        }
    }

    fn write_part(&mut self, number: &str, value: Value) -> Option<()> {
        if let Some(name) = self.unprintable(value.1) {
            self.write_record(number, &format!("!{name}"), None);
        } else {
            let text = self.value_text(value)?;
            self.write_record(number, ":", Some(text));
        }
        Some(())
    }

    fn write_record(&mut self, number: &str, kind: &str, text: Option<Val>) {
        let line = format!("{START}{number}{kind}");
        let mut line = self.ssa.literal(line.bytes().map(i64::from), TEXT);
        if let Some(text) = text {
            line = self.ssa.host(Host::Concat, &[line, text], TEXT);
        }
        let line = self.add_text(line, &END.to_string());
        self.ssa.host(Host::ReportError, &[line], U64);
    }

    /// The name of a type without `inspect` that keeps a value from being shown.
    fn unprintable(&mut self, t: Ty) -> Option<String> {
        if let Some(item) = self.types.item(t) {
            return self.unprintable(item);
        }
        let template = self.types.template(t);
        if let Some(declared) = self.declared_type(template)
            && !declared.printable
            && !self.home(template)?.in_library()
        {
            return Some(declared.name.to_owned());
        }
        None
    }

    /// Keep the sides of a comparison for [`Self::traced`].
    pub(super) fn note_sides(&mut self, left: Value, right: Value) {
        if self.frame.file.trace == Trace::Parts {
            self.sides = Some((left, right));
        }
    }
}
