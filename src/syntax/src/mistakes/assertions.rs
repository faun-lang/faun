use crate::code::is_short;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    /// `expect f(x) is (_, 3)` for `expect f(x).1 == 3`, whose tuple ends at
    /// `last`, and the member as written.
    pub(super) fn expectation_of_member(&self, last: usize) -> Option<(&str, Option<String>)> {
        let first = self.code.operand_start(last)?;
        let expect = first.checked_sub(1)?;
        if self.code.kind_at(expect) != Kind::KwExpect {
            return None;
        }
        let written = self.code.shown(first, self.at)?;
        let test = || {
            let tuple = self.code.shown(first, last)?;
            let rest = self.at + 1;
            let end = self.code.expression_end(rest)?;
            let compares_number = self.code.kind_at(rest) == Kind::EqEq
                && end == rest + 1
                && matches!(self.code.kind_at(end), Kind::Number | Kind::Decimal);
            let test = match (compares_number, self.text(0)) {
                (true, "0") => format!("expect {tuple} is ({}, _)", self.code.text_at(end)),
                (true, "1") => format!("expect {tuple} is (_, {})", self.code.text_at(end)),
                (_, position) => {
                    let (pattern, name) = foreign::position_pattern(position);
                    let rest = self.code.shown(rest, end)?;
                    format!("expect {tuple} is {pattern} & {name} {rest}")
                }
            };
            is_short(&test).then_some(test)
        };
        Some((written, test()))
    }

    /// Whether the word before the token begins another language's test rather
    /// than a function's definition with no parentheses, `test a = …`.
    pub(super) fn begins_test(&self) -> bool {
        self.begins_operand(0) && !self.code.expression_like(self.at, Kind::Eq)
    }

    /// The condition of `assert a == b` or of `test "name" (a == b)`.
    pub(super) fn tested_condition(&self) -> Option<String> {
        if self.kind(0) != Some(Kind::StrStart) {
            // `test name a == b` names the test.
            let is_named = self.kind(0) == Some(Kind::Ident)
                && self.begins_operand(1)
                && matches!(self.kind(1), Some(Kind::Ident | Kind::Number));
            let first = self.at + usize::from(is_named);
            return self.code.value_after(first.checked_sub(1)?);
        }
        let open = self.code.closing_of(self.at)? + 1;
        matches!(
            self.code.kind_at(open),
            Kind::LParen | Kind::CallParen | Kind::LBrace
        )
        .then(|| self.condition_in(open))
        .flatten()
    }

    /// `a == b` for a line `assert(a == b)`, `assert_eq!(a, b)` or
    /// `test("name", a == b)`, which calls another language's assertion.
    pub(crate) fn asserted(&self) -> Option<Message> {
        let open = self.code.line + 1;
        if self.code.kind_at(open) != Kind::CallParen {
            return None;
        }
        let close = self.code.closing_of(open)?;
        let written = match self.code.text_at(self.code.line) {
            "assert" | "assert!" => self.condition_in(open),
            "assert_eq" | "assert_eq!" | "assertEqual" | "assertEquals" => {
                match self.code.split(open + 1, close, Kind::Comma)[..] {
                    [(left, comma), (right, end)] => Some(format!(
                        "{} == {}",
                        self.code.shown(left, comma.checked_sub(1)?)?,
                        self.code.shown(right, end.checked_sub(1)?)?
                    )),
                    _ => None,
                }
            }
            "test" => None,
            _ => return None,
        };
        Some(foreign::assertion_outside_function(written.as_deref()))
    }

    /// The one comparison between the bracket at `open` and its partner.
    fn condition_in(&self, open: usize) -> Option<String> {
        let close = self.code.closing_of(open)?;
        let first = open + 1;
        let first = first
            + usize::from(
                matches!(self.code.text_at(first), "assert")
                    || self.code.kind_at(first) == Kind::KwExpect,
            );
        let last = self.code.expression_end(first)?;
        let compares = self
            .code
            .operators(first, last)
            .any(|kind| matches!(kind, Kind::EqEq | Kind::Ne));
        (last + 1 == close && compares)
            .then(|| self.code.translated(first, last))
            .flatten()
    }
}
