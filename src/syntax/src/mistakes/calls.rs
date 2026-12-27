//! Explains calls that are written as in other languages, such as `f x` and
//! `f(name: a)`.

use super::{Kind, Message, Part, SyntaxError, Unexpected, suggestion};
use crate::lex::Kind::{
    Amp, Arrow, CallParen, Colon, Decimal, Dot, EffectIdent, Eof, Eq, Ident, LBrace, LBracket,
    LParen, Number, Plus, RParen, StrEnd, StrStart, TypeIdent,
};
use faun_diagnostics::syntax::foreign;

/// The functions that print in other languages.
const PRINTERS: [&str; 5] = ["print", "println", "printf", "puts", "echo"];

/// The length of the longest string that `print "text"` is explained with.
const LONGEST_STRING: usize = 40;

impl Unexpected<'_> {
    pub(super) fn value_mistake(&self, kind: Kind, open: Option<usize>) -> Option<SyntaxError> {
        let bracket = open.map(|open| self.code.kind_at(open));
        let in_call = bracket == Some(CallParen);
        if bracket == Some(LBrace)
            && let Some(error) = self.record_mistake(kind, open?)
        {
            return Some(error);
        }
        match kind {
            LBracket if self.follows_operand() && self.touches_previous() => {
                Some(self.index_in_brackets())
            }
            Arrow if in_call => self.arrow_lambda(),
            Eq if in_call && self.name_bound_in_lambda(self.at).is_some() => {
                self.binding_in_lambda().map(|message| self.here(message))
            }
            Eq | Colon if in_call => self.named_argument(open?),
            Plus | Amp if !self.follows_operand() && self.begins_operand(1) => {
                Some(self.here(self.sign_without_value()))
            }
            // In a block, `{r: 1}` is a line of its own, and type checking
            // reports it.
            LBrace
                if self.kind(-1) == TypeIdent
                    && self.at > self.code.line + 1
                    && bracket != Some(LParen) =>
            {
                Some(self.tag_with_record())
            }
            LBrace => self.braced_lambda(),
            Number | Decimal if self.kind(-1) == Dot => Some(self.here(self.tuple_position()?)),
            Dot if self.kind(1) == Dot && self.expects("`*`") => self.copy_with_dots(open?),
            LParen => self.spaced_call().map(|message| self.here(message)),
            _ => self.python_lambda().or_else(|| {
                let message = self.spaced_argument()?;
                Some(self.here(message))
            }),
        }
    }

    /// Explains `&x`, `&mut x` and `+x`.
    fn sign_without_value(&self) -> Message {
        let operand = self.at + 1 + usize::from(self.text(1) == "mut");
        let operand = self.code.operand_from(operand);
        foreign::sign_without_value(self.text(0), operand.and_then(Part::shown))
    }

    /// Explains `Circle {r: 1}`, whose `{` is the token.
    fn tag_with_record(&self) -> SyntaxError {
        let tag = self.text(-1);
        let record = self.code.group(self.at).and_then(Part::shown);
        let written = format!("{tag}({})", record.unwrap_or("{…}"));
        self.error_at(-1, -1, foreign::call_without_parentheses(&written))
    }

    /// Explains `f(name: a)` and `f(name = a)`, whose bracket is at `open`.
    fn named_argument(&self, open: usize) -> Option<SyntaxError> {
        let is_argument =
            self.kind(-1) == Ident && self.code.begins_argument(self.at.checked_sub(1)?);
        // These aren't calls, and the `:` is before a type: `f(x: Nat) -> x`,
        // `f : T(x: Nat)` and `T(a: Nat) : …`.
        let is_declared = open == self.code.line + 1
            || self.code.kind_at(self.code.line) == TypeIdent
            || self.code.kind_at(self.code.line + 1) == Colon;
        if !is_argument || is_declared {
            return None;
        }
        let name = self.text(-1);
        let called = open.checked_sub(1)?;
        let tag = self.code.text_at(called);
        let message = if self.code.kind_at(called) == TypeIdent && self.takes_record(tag) {
            let fields = self.code.members(open).and_then(|fields| {
                let fields = fields.into_iter().map(|field| self.updated_field(field));
                Some(fields.collect::<Option<Vec<_>>>()?.join(", "))
            });
            let written = fields.map(|fields| format!("{tag}({{{fields}}})"));
            foreign::named_field_of_tag(name, written.as_deref())
        } else {
            foreign::named_argument(name, self.unnamed_arguments(open).as_deref())
        };
        Some(self.error_at(-1, 0, message))
    }

    /// Whether the file calls `Tag({…})` somewhere, which suggests that `Tag`
    /// contains a record.
    fn takes_record(&self, tag: &str) -> bool {
        (0..self.code.tokens.len()).any(|at| {
            self.code.text_at(at) == tag
                && self.code.kind_at(at + 1) == CallParen
                && self.code.kind_at(at + 2) == LBrace
        })
    }

    /// Returns `f(1, 2)` for the bracket of `f(a: 1, b: 2)`.
    fn unnamed_arguments(&self, open: usize) -> Option<String> {
        let mut arguments = self.code.members(open)?;
        for argument in &mut arguments {
            let is_named = self.code.kind_at(argument.first) == Ident
                && matches!(self.code.kind_at(argument.first + 1), Eq | Colon);
            argument.first += 2 * usize::from(is_named);
        }
        let arguments = arguments.iter().map(|argument| argument.shown());
        let arguments = arguments.collect::<Option<Vec<_>>>()?.join(", ");
        let called = self.code.operand_before(open)?.shown()?;
        suggestion(format!("{called}({arguments})"))
    }

    /// Explains `f (x)`, whose `(` is the token.
    fn spaced_call(&self) -> Option<Message> {
        if !self.kind(-1).is_name() || self.code.begins_row(self.at) {
            return None;
        }
        let name = self.text(-1);
        let arguments = self.code.group(self.at).and_then(Part::shown);
        let written = arguments.map(|arguments| format!("{name}{arguments}"));
        Some(foreign::space_before_parenthesis(written.as_deref(), name))
    }

    /// Explains `f x y` and `print "text"`, whose `x` or string is the token.
    fn spaced_argument(&self) -> Option<Message> {
        // `x as T` and `a xor b` aren't calls.
        if !matches!(self.kind(-1), Ident | EffectIdent)
            || !self.expects("a new line")
            || matches!(self.text(0), "as" | "xor")
        {
            return None;
        }
        let arguments = if self.kind(0) == StrStart {
            self.string_to_row_end()?.to_owned()
        } else {
            self.names_to_row_end()?.join(", ")
        };
        if self.kind(0) == StrStart && self.touches_previous() {
            return None;
        }
        let function = self.called_name()?;
        // In `(a, f x)`, a comma could be missing instead.
        if self.expects("`,`") && !self.code.begins_row(function) {
            return None;
        }
        if function + 1 == self.at && PRINTERS.contains(&self.text(-1)) {
            return Some(foreign::print_without_parentheses(&arguments));
        }
        let function = self.code.part(function..self.at).shown()?;
        let written = format!("{function}({arguments})");
        Some(foreign::call_without_parentheses(&written))
    }

    /// Returns the names and numbers from the token to the end of its row or to
    /// a `)`, if there is nothing else.
    fn names_to_row_end(&self) -> Option<Vec<&str>> {
        if self.code.begins_row(self.at) {
            return None;
        }
        let row = self.code.row_from(self.at);
        let end = row.find(RParen).unwrap_or(row.end);
        let names = (self.at..end).map(|at| {
            matches!(self.code.kind_at(at), Ident | Number).then(|| self.code.text_at(at))
        });
        names
            .collect::<Option<Vec<_>>>()
            .filter(|names| !names.is_empty())
    }

    /// Returns the string that begins at the token, if it ends its row.
    fn string_to_row_end(&self) -> Option<&str> {
        let end =
            (self.at..self.code.tokens.len()).find(|&at| self.code.kind_at(at) == StrEnd)? + 1;
        let text = self.code.part(self.at..end).shown()?;
        let ends_row = self.code.kind_at(end) == Eof || self.code.begins_row(end);
        (ends_row && text.len() <= LONGEST_STRING).then_some(text)
    }

    /// Returns the first token of `a.b.c`, the function of `a.b.c x`, whose `x`
    /// is the token.
    fn called_name(&self) -> Option<usize> {
        let is_dot = |at| self.code.kind_at(at) == Dot;
        let mut first = self.at.checked_sub(1)?;
        while first >= self.code.line + 2
            && is_dot(first - 1)
            && matches!(self.code.kind_at(first - 2), Ident | TypeIdent)
        {
            first -= 2;
        }
        (first == self.code.line || !is_dot(first - 1)).then_some(first)
    }
}
