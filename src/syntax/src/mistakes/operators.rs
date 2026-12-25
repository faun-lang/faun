use crate::code::is_short;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// The functions other languages write between their operands that are
/// methods here.
pub(super) const METHODS: [&str; 5] = ["max", "min", "pow", "compare", "concat"];

impl Unexpected<'_> {
    /// `!a` for what `not` or `~` before the token at `first` negates.
    pub(crate) fn negated(&self, first: usize) -> Option<String> {
        let ends = |at: usize| {
            matches!(self.code.kind_at(at), Kind::Amp | Kind::Bar)
                || matches!(self.code.text_at(at), "and" | "or")
        };
        let end = self.code.expression_end(first)? + 1;
        let last = (first..end)
            .find(|&at| ends(at) && self.is_outside(first, at))
            .unwrap_or(end)
            .checked_sub(1)?;
        let written = self.code.translated(first, last)?;
        let is_whole = self.code.has_operator(first, last);
        Some(if is_whole {
            format!("!({written})")
        } else {
            format!("!{written}")
        })
    }

    /// Whether no bracket opened from `first` is still open at `at`.
    pub(crate) fn is_outside(&self, first: usize, at: usize) -> bool {
        self.code
            .split(first, at + 1, self.code.kind_at(at))
            .iter()
            .any(|&(_, end)| end == at)
    }

    /// `!(a is b)` for `a is not b`, whose `b` is the token.
    pub(super) fn negated_test(&self) -> Option<String> {
        let is = self.at.checked_sub(2)?;
        let value = self
            .code
            .shown(self.code.expression_start(is.checked_sub(1)?)?, is - 1)?;
        let pattern = self.code.shown(self.at, self.code.operand_end(self.at)?)?;
        Some(format!("!({value} is {pattern})"))
    }

    pub(super) fn word_operator(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::Ident) || !self.follows_operand() {
            return None;
        }
        let word = self.text(0);
        let message = match word {
            "and" if self.begins_operand(1) => {
                let written = self.code.expression_around(self.at);
                foreign::unknown_operator(word, Some(fixes::write_and(written.as_deref())))
            }
            "or" if self.begins_operand(1) => {
                let written = self.code.expression_around(self.at);
                foreign::unknown_operator(word, Some(fixes::write_or(written.as_deref())))
            }
            "xor" if self.begins_operand(1) => {
                let written = self.joined(self.at, 1, "^");
                foreign::unknown_operator(word, Some(fixes::write_xor(written.as_deref())))
            }
            "as" if self.kind(1) == Some(Kind::TypeIdent) => {
                let written = self.converted();
                foreign::unknown_operator(word, Some(fixes::convert_with_call(written.as_deref())))
            }
            "in" if self.begins_operand(1) && self.text(-2) != "for" => {
                foreign::unknown_operator(word, Some(self.membership()?))
            }
            "elif" | "elsif" | "elseif" if self.expects("`else`") => {
                foreign::unknown_keyword(word, fixes::write_another_if())
            }
            "for" if self.text(2) == "in" => {
                let written = self.mapped_list();
                foreign::unknown_keyword(word, fixes::map_list(written.as_deref()))
            }
            _ => return None,
        };
        Some(SyntaxError::new(self.span(0, 0), message))
    }

    /// `x in xs` or `x in 1..9`, whose `in` is the token.
    fn membership(&self) -> Option<Fix> {
        let end = self.code.operand_end(self.at + 1)?;
        let is_range = [end + 1, end + 2].map(|at| self.code.kind_at(at)) == [Kind::Dot; 2];
        Some(if is_range {
            let written = self
                .code
                .operand_before(self.at)
                .zip(
                    self.code
                        .shown(self.at + 1, self.code.operand_end(end + 3)?),
                )
                .map(|(value, range)| format!("{value} is {range}"));
            fixes::test_range(written.as_deref())
        } else {
            let written = self
                .code
                .operand_before(self.at)
                .zip(self.code.operand_from(self.at + 1))
                .map(|(value, list)| format!("{list}.contains({value})"));
            fixes::call_contains(written.as_deref())
        })
    }

    /// `U8.wrap(x)` for `x as U8`, whose `as` is the token.
    fn converted(&self) -> Option<String> {
        let value = self.code.operand_before(self.at)?;
        Some(match self.text(1) {
            "Nat" => format!("{value}.to_nat()"),
            "Int" => format!("{value}.to_int()"),
            ty @ ("U8" | "U16" | "U32" | "U64") => format!("{ty}.wrap({value})"),
            ty @ ("F32" | "F64") => format!("{ty}.round_of_nat({value})"),
            _ => return None,
        })
    }

    /// The tokens at `at` and after it, where they touch.
    pub(super) fn pair(&self, at: isize) -> Option<&str> {
        let first = self.at.checked_add_signed(at)?;
        (first >= self.code.line && self.touches(at))
            .then(|| self.span(at, at + 1).text(self.code.source))
    }

    pub(super) fn operator(&self, offset: isize) -> Option<SyntaxError> {
        let operator = self.pair(offset)?;
        let at = self.index(offset)?;
        if operator.ends_with('=')
            && let Some(name) = self.name_bound_in_lambda(at)
            && let Some(value) = self.changed_value(operator, at, name)
        {
            let message = self.lambda_changes(name, at, &value);
            return Some(SyntaxError::new(self.span(offset, offset + 1), message));
        }
        let whole = self.code.expression_around(at);
        let whole = whole.as_deref();
        let fix = match operator {
            "&&" => Some(fixes::write_and(whole)),
            "||" if !matches!(self.kind(offset - 1), Some(Kind::CallParen | Kind::Comma)) => {
                Some(fixes::write_or(whole))
            }
            "//" => Some(fixes::divide_or_comment(self.joined(at, 2, "/").as_deref())),
            "**" => Some(fixes::call_pow(self.method_call(at, 2, "pow").as_deref())),
            "++" if self.begins_operand(offset + 2) && !self.ends_line_after(offset + 1) => Some(
                fixes::call_concat(self.method_call(at, 2, "concat").as_deref()),
            ),
            "++" => (self.kind(offset - 1) == Some(Kind::Ident))
                .then(|| self.bound_again(at, |name| format!("{name} + 1")))
                .flatten(),
            "<>" => Some(fixes::compare_or_join(
                whole,
                self.method_call(at, 2, "concat").as_deref(),
            )),
            "!==" => Some(fixes::compare_unequal(whole)),
            "===" => Some(fixes::compare_equal(whole)),
            "+=" | "-=" | "*=" | "/=" | "%=" => self.assignment(operator, at),
            "|>" => Some(fixes::pass_as_argument(self.piped(at).as_deref())),
            ":=" => self.colon_equals(offset),
            "::" => self.double_colon(offset),
            _ => return None,
        };
        Some(SyntaxError::new(
            self.span(offset, offset + 1),
            foreign::unknown_operator(operator, fix),
        ))
    }

    fn colon_equals(&self, at: isize) -> Option<Fix> {
        let colon = self.index(at)?;
        let name = (self.kind(at - 1) == Some(Kind::Ident)).then(|| self.text(at - 1).to_owned());
        let bound = self.bare_tuple(colon).or(name)?;
        let value = self.code.value_after(colon + 1);
        Some(fixes::bind_with_equals(&bound, value.as_deref()))
    }

    /// `a / b` for `a // b`, whose operator is `length` tokens from `at`.
    fn joined(&self, at: usize, length: usize, operator: &str) -> Option<String> {
        let (left, right) = (
            self.code.operand_before(at)?,
            self.code.operand_from(at + length)?,
        );
        let written = format!("{left} {operator} {right}");
        is_short(&written).then_some(written)
    }

    /// `a.method(b)` for an operator of `length` tokens from `at`.
    fn method_call(&self, at: usize, length: usize, method: &str) -> Option<String> {
        let (receiver, argument) = (
            self.code.operand_before(at)?,
            self.code.operand_from(at + length)?,
        );
        let written = format!("{receiver}.{method}({argument})");
        is_short(&written).then_some(written)
    }

    /// `g(f(a))` for `a |> f |> g`, whose first `|>` is at `at`. A stage with
    /// arguments takes the value before them.
    fn piped(&self, at: usize) -> Option<String> {
        let last = at.checked_sub(1)?;
        let mut value = self
            .code
            .shown(self.code.expression_start(last)?, last)?
            .to_owned();
        let mut bar = at;
        while self.code.kind_at(bar) == Kind::Bar && self.code.kind_at(bar + 1) == Kind::Gt {
            let name = bar + 2;
            let end = self.code.operand_end(name)?;
            let call = (name..=end).rev().find(|&at| {
                self.code.kind_at(at) == Kind::CallParen && self.code.closing_of(at) == Some(end)
            });
            value = match call {
                Some(open) if open + 1 < end => format!(
                    "{}({value}, {})",
                    self.code.shown(name, open - 1)?,
                    self.code.shown(open + 1, end - 1)?
                ),
                Some(open) => format!("{}({value})", self.code.shown(name, open - 1)?),
                None if self.code.kind_at(end).is_name() => {
                    format!("{}({value})", self.code.shown(name, end)?)
                }
                None => return None,
            };
            bar = end + 1;
        }
        is_short(&value).then_some(value)
    }

    fn double_colon(&self, at: isize) -> Option<Fix> {
        let (before, after) = (self.text(at - 1), self.text(at + 2));
        let colon = self.index(at)?;
        let begins_item = colon.checked_sub(1) == Some(self.code.line);
        if self.code.tokens[self.code.line].kind != Kind::KwImport && begins_item {
            return Some(fixes::write_one_colon(
                before,
                self.code.rest_of_row(colon + 2),
            ));
        }
        let joins_names = [at - 1, at + 2]
            .into_iter()
            .all(|side| self.kind(side).is_some_and(Kind::is_name));
        if joins_names && self.touches(at - 1) && self.touches(at + 1) {
            return Some(fixes::write_dot(before, after));
        }
        if !self.kind(at - 1).is_some_and(Kind::ends_operand) {
            return None;
        }
        let list = || {
            let first = self.code.operand_before(colon)?;
            let rest = self.code.operand_from(colon + 2)?;
            let written = format!("[{first}, *{rest}]");
            is_short(&written).then_some(written)
        };
        Some(fixes::write_list_with_rest(list().as_deref()))
    }
}
