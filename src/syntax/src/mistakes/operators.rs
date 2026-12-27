//! Explains operators of other languages, such as `&&`, `not` and `|>`.

use super::{Part, SyntaxError, Unexpected, require, suggestion};
use crate::lex::Kind::{Bar, CallParen, Char, Colon, Dot, Gt, Ident, KwImport, Number, TypeIdent};
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// Functions that other languages write between operands, as in
/// `` a `max` b ``, and that are methods in Faun.
pub(super) const METHODS: [&str; 5] = ["max", "min", "pow", "compare", "concat"];

impl<'a> Unexpected<'a> {
    /// Returns `!a` for `not a & b`, whose `a` is at `first`.
    pub(super) fn negated(&self, first: usize) -> Option<String> {
        let negated = self.test_from(first)?;
        let written = negated.translated()?;
        Some(if negated.operators().next().is_some() {
            format!("!({written})")
        } else {
            format!("!{written}")
        })
    }

    /// Returns `!(a is b)` for `a is not b`, whose `b` is the token.
    pub(super) fn negated_test(&self) -> Option<String> {
        let value = self.test_before(self.at - 2)?.shown()?;
        let pattern = self.operand_from(self.at)?.shown()?;
        Some(format!("!({value} is {pattern})"))
    }

    /// Explains `a and b`, `x as U8` and `x in xs`. Their operator is the
    /// token.
    pub(super) fn word_operator(&self) -> Option<SyntaxError> {
        require(self.kind(0) == Ident && self.follows_operand())?;
        let word = self.text(0);
        let operator = self.part(self.at..self.at + 1);
        let around = || self.expression_around(self.at);
        let fix = match word {
            "elif" | "elsif" | "elseif" if self.expects("`else`") => {
                let fix = fixes::write_another_if();
                return Some(self.here(foreign::unknown_keyword(word, fix)));
            }
            "for" if self.text(2) == "in" => {
                let fix = fixes::map_list(self.mapped_list().as_deref());
                return Some(self.here(foreign::unknown_keyword(word, fix)));
            }
            "not" if self.text(1) == "in" => {
                let written = self.contained(self.at + 2).map(|test| format!("!{test}"));
                let fix = fixes::call_contains(written.as_deref());
                let message = foreign::unknown_operator("not in", Some(fix));
                return Some(self.error_at(0, 1, message));
            }
            "as" if self.kind(1) == TypeIdent && self.kind_at(self.line) != KwImport => {
                fixes::convert_with_call(self.converted().as_deref())
            }
            _ if !self.begins_operand(1) => return None,
            "and" => fixes::write_and(around().as_deref()),
            "or" => fixes::write_or(around().as_deref()),
            "xor" => fixes::write_xor(self.joined(operator, "^").as_deref()),
            "in" if self.text(-2) != "for" => self.membership()?,
            _ => return None,
        };
        Some(self.here(foreign::unknown_operator(word, Some(fix))))
    }

    /// Returns the fix `xs.contains(x)` for `x in xs`, and `x is 1..9` for
    /// `x in 1..9`. The `in` is the token.
    fn membership(&self) -> Option<Fix> {
        let list = self.operand_from(self.at + 1)?;
        let is_range = self.kinds(list.end) == [Dot; 2];
        if !is_range {
            return Some(fixes::call_contains(self.contained(self.at + 1).as_deref()));
        }
        let written = || {
            let end = self.operand_from(list.end + 2)?.end;
            // `x is a..b` would need `a` and `b` to be numbers.
            let has_numbers = [list.first, end - 1]
                .iter()
                .all(|&at| matches!(self.kind_at(at), Number | Char));
            let range = self.part(list.first..end).shown()?;
            has_numbers.then_some(format!("{} is {range}", self.member()?))
        };
        Some(fixes::test_range(written().as_deref()))
    }

    /// Returns `xs.contains(x)` for the `in` or the `not in` of `x in xs`, where
    /// `list` is the index of the `xs`.
    fn contained(&self, list: usize) -> Option<String> {
        let list = self.operand_from(list)?.shown()?;
        Some(format!("{list}.contains({})", self.member()?))
    }

    /// Returns `x` for the `in` of `x in xs`, and `None` for `1 + x in xs`, where
    /// it isn't clear what is tested.
    fn member(&self) -> Option<&str> {
        let test = self.test_before(self.at)?;
        let member = self.operand_before(self.at)?;
        require(member.first == test.first)?;
        member.shown()
    }

    /// Returns `U8.wrap(x)` for `x as U8`, whose `as` is the token.
    fn converted(&self) -> Option<String> {
        let value = self.operand_before(self.at)?.shown()?;
        Some(match self.text(1) {
            "Nat" => format!("{value}.to_nat()"),
            "Int" => format!("{value}.to_int()"),
            ty @ ("U8" | "U16" | "U32" | "U64") => format!("{ty}.wrap({value})"),
            ty @ ("F32" | "F64") => format!("{ty}.round_of_nat({value})"),
            _ => return None,
        })
    }

    /// Returns the token at `at` and the next one, if there is no space
    /// between them. The lexer reads `&&` as two tokens.
    pub(super) fn pair(&self, at: usize) -> Option<Part<'a>> {
        (at >= self.line && self.touches_next(at)).then(|| self.part(at..at + 2))
    }

    /// Explains the operator that begins at `at`, if it's two tokens long.
    pub(super) fn operator(&self, at: usize) -> Option<SyntaxError> {
        let operator = self.pair(at)?;
        let written = operator.shown()?;
        if let Some(name) = self.name_bound_in_lambda(at)
            && let Some(value) = self.changed_value(operator, name)
        {
            let message = self.lambda_changes(name, at, &value);
            return Some(SyntaxError::new(operator.span()?, message));
        }
        // `f(|| 1)` is a lambda without parameters. For a known operator,
        // retain the error even when no concrete fix fits the operands.
        let whole = || self.expression_around(at);
        let fix = match written {
            "&&" => Some(fixes::write_and(whole().as_deref())),
            "||" if !self.begins_argument(at) => Some(fixes::write_or(whole().as_deref())),
            "===" => Some(fixes::compare_equal(whole().as_deref())),
            "!==" => Some(fixes::compare_unequal(whole().as_deref())),
            "<>" => {
                let joined = self.method_call(operator, "concat");
                Some(fixes::compare_or_join(
                    whole().as_deref(),
                    joined.as_deref(),
                ))
            }
            "**" => Some(fixes::call_pow(
                self.method_call(operator, "pow").as_deref(),
            )),
            "//" => Some(fixes::divide_or_comment(
                self.joined(operator, "/").as_deref(),
            )),
            "|>" => Some(fixes::pass_as_argument(self.piped(operator).as_deref())),
            "++" => self.increment(operator),
            ":=" => self.colon_equals(operator),
            "::" => self.double_colon(operator),
            "+=" | "-=" | "*=" | "/=" | "%=" => self.assignment(operator),
            _ => return None,
        };
        let message = foreign::unknown_operator(written, fix);
        Some(SyntaxError::new(operator.span()?, message))
    }

    /// Returns the fix for `a ++ b`, which joins lists in other languages, and
    /// for `n++`.
    fn increment(&self, operator: Part<'_>) -> Option<Fix> {
        let next = operator.end;
        if self.kind_at(next).begins_expression() && !self.begins_row(next) {
            let written = self.method_call(operator, "concat");
            return Some(fixes::call_concat(written.as_deref()));
        }
        let name = operator.first.checked_sub(1)?;
        require(self.kind_at(name) == Ident)?;
        self.bound_again(operator, |name| format!("{name} + 1"))
    }

    /// Returns the fix `x = 1` for `x := 1`.
    fn colon_equals(&self, operator: Part<'_>) -> Option<Fix> {
        let name = operator.first.checked_sub(1)?;
        let bound = self.bare_tuple(operator.first).or_else(|| {
            let is_name = self.kind_at(name) == Ident;
            is_name.then(|| self.text_at(name).to_owned())
        })?;
        let value = self.value_after(operator.end - 1);
        Some(fixes::bind_with_equals(&bound, value.as_deref()))
    }

    /// Returns `a / b` for `a // b`.
    fn joined(&self, operator: Part<'_>, correct: &str) -> Option<String> {
        let [left, right] = self.operands(operator.first..operator.end)?;
        suggestion(format!("{left} {correct} {right}"))
    }

    /// Returns `a.pow(b)` for `a ** b`.
    fn method_call(&self, operator: Part<'_>, method: &str) -> Option<String> {
        let [receiver, argument] = self.operands(operator.first..operator.end)?;
        suggestion(format!("{receiver}.{method}({argument})"))
    }

    /// Returns `g(f(a), 1)` for the first `|>` of `a |> f |> g(1)`.
    fn piped(&self, operator: Part<'_>) -> Option<String> {
        let mut value = self.expression_before(operator.first)?.shown()?.to_owned();
        let mut bar = operator.first;
        while self.kinds(bar) == [Bar, Gt] {
            let step = self.operand_from(bar + 2)?;
            value = self.pipe_step(step, &value)?;
            bar = step.end;
        }
        suggestion(value)
    }

    /// Returns `g(value, 1)` for the step `g(1)`, and `f(value)` for `f`.
    fn pipe_step(&self, step: Part<'_>, value: &str) -> Option<String> {
        let last = step.end - 1;
        let open = (step.first..step.end)
            .rfind(|&at| self.kind_at(at) == CallParen && self.closing_of(at) == Some(last));
        let Some(open) = open else {
            require(self.kind_at(last).is_name())?;
            return Some(format!("{}({value})", step.shown()?));
        };
        let function = self.part(step.first..open).shown()?;
        let arguments = self.part(open + 1..last);
        Some(if arguments.is_empty() {
            format!("{function}({value})")
        } else {
            format!("{function}({value}, {})", arguments.shown()?)
        })
    }

    /// Returns the fix for a `::`: `f : Nat` for the item `f :: Nat`, `a.b` for
    /// `a::b`, and `[x, *xs]` for `x :: xs`.
    fn double_colon(&self, operator: Part<'_>) -> Option<Fix> {
        let before = operator.first.checked_sub(1)?;
        let after = operator.end;
        let line = self.line;
        if before == line && self.kind_at(line) != KwImport {
            let ty = self.rest_of_row(after);
            return Some(fixes::write_one_colon(self.text_at(line), ty));
        }
        let is_path = self.kind_at(before).is_name()
            && self.kind_at(after).is_name()
            && self.touches_next(before)
            && self.touches_next(after - 1);
        if is_path {
            let [before, after] = [before, after].map(|at| self.text_at(at));
            return Some(fixes::write_dot(before, after));
        }
        require(self.kind_at(before).ends_operand())?;
        let written = || {
            let first = self.operand_before(operator.first)?.shown()?;
            let rest = self.operand_from(after)?;
            require(self.kind_at(rest.end) != Colon)?;
            let rest = rest.shown()?;
            suggestion(format!("[{first}, *{rest}]"))
        };
        Some(fixes::write_list_with_rest(written().as_deref()))
    }
}
