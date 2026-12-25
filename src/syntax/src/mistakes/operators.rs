//! Explains operators of other languages, such as `&&`, `not` and `|>`.

use super::Unexpected;
use crate::code::{Part, is_short};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// Functions that other languages write between operands, as in
/// `` a `max` b ``, and that are methods in Faun.
pub(super) const METHODS: [&str; 5] = ["max", "min", "pow", "compare", "concat"];

/// The operators of other languages that the lexer reads as two tokens.
const OPERATORS: [&str; 16] = [
    "&&", "||", "===", "!==", "<>", "++", "**", "//", "|>", ":=", "::", "+=", "-=", "*=", "/=",
    "%=",
];

impl<'a> Unexpected<'a> {
    /// Returns `!a` for `not a & b`, whose `a` is at `first`.
    pub(super) fn negated(&self, first: usize) -> Option<String> {
        let negated = self.code.test_from(first)?;
        let written = negated.translated()?;
        Some(if negated.operators().next().is_some() {
            format!("!({written})")
        } else {
            format!("!{written}")
        })
    }

    /// Returns `!(a is b)` for `a is not b`, whose `b` is the token.
    pub(super) fn negated_test(&self) -> Option<String> {
        let value = self.code.test_before(self.at - 2)?.shown()?;
        let pattern = self.code.operand_from(self.at)?.shown()?;
        Some(format!("!({value} is {pattern})"))
    }

    /// Explains `a and b`, `x as U8` and `x in xs`. Their operator is the
    /// token.
    pub(super) fn word_operator(&self) -> Option<SyntaxError> {
        if self.kind(0) != Kind::Ident || !self.follows_operand() {
            return None;
        }
        let word = self.text(0);
        let operator = self.code.part(self.at..self.at + 1);
        let around = || self.code.expression_around(self.at);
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
                return Some(SyntaxError::new(self.span(0, 1), message));
            }
            "as" if self.kind(1) == Kind::TypeIdent
                && self.code.kind_at(self.code.line) != Kind::KwImport =>
            {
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
        let list = self.code.operand_from(self.at + 1)?;
        let is_range = [list.end, list.end + 1].map(|at| self.code.kind_at(at)) == [Kind::Dot; 2];
        if !is_range {
            return Some(fixes::call_contains(self.contained(self.at + 1).as_deref()));
        }
        let written = || {
            let end = self.code.operand_from(list.end + 2)?.end;
            // `x is a..b` would need `a` and `b` to be numbers.
            let has_numbers = [list.first, end - 1]
                .iter()
                .all(|&at| matches!(self.code.kind_at(at), Kind::Number | Kind::Char));
            let range = self.code.part(list.first..end).shown()?;
            has_numbers.then_some(format!("{} is {range}", self.member()?))
        };
        Some(fixes::test_range(written().as_deref()))
    }

    /// Returns `xs.contains(x)` for the `in` or the `not in` of `x in xs`, where
    /// `list` is the index of the `xs`.
    fn contained(&self, list: usize) -> Option<String> {
        let list = self.code.operand_from(list)?.shown()?;
        Some(format!("{list}.contains({})", self.member()?))
    }

    /// Returns `x` for the `in` of `x in xs`, and `None` for `1 + x in xs`, where
    /// it isn't clear what is tested.
    fn member(&self) -> Option<&str> {
        let test = self.code.test_before(self.at)?;
        let member = self.code.operand_before(self.at)?;
        (member.first == test.first)
            .then(|| member.shown())
            .flatten()
    }

    /// Returns `U8.wrap(x)` for `x as U8`, whose `as` is the token.
    fn converted(&self) -> Option<String> {
        let value = self.code.operand_before(self.at)?.shown()?;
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
        (at >= self.code.line && self.code.touches_next(at)).then(|| self.code.part(at..at + 2))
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
        // `f(|| 1)` is a lambda without parameters.
        let is_lambda = written == "||" && self.code.begins_argument(at);
        if !OPERATORS.contains(&written) || is_lambda {
            return None;
        }
        Some(SyntaxError::new(
            operator.span()?,
            foreign::unknown_operator(written, self.fix_for(operator, written)),
        ))
    }

    /// Returns the fix for the operator `written`, or `None` if the code around
    /// it doesn't show what was meant.
    fn fix_for(&self, operator: Part<'_>, written: &str) -> Option<Fix> {
        let whole = self.code.expression_around(operator.first);
        let whole = whole.as_deref();
        Some(match written {
            "&&" => fixes::write_and(whole),
            "||" => fixes::write_or(whole),
            "===" => fixes::compare_equal(whole),
            "!==" => fixes::compare_unequal(whole),
            "<>" => {
                let joined = self.method_call(operator, "concat");
                fixes::compare_or_join(whole, joined.as_deref())
            }
            "**" => fixes::call_pow(self.method_call(operator, "pow").as_deref()),
            "//" => fixes::divide_or_comment(self.joined(operator, "/").as_deref()),
            "|>" => fixes::pass_as_argument(self.piped(operator).as_deref()),
            "++" => return self.increment(operator),
            ":=" => return self.colon_equals(operator),
            "::" => return self.double_colon(operator),
            _ => return self.assignment(operator),
        })
    }

    /// Returns the fix for `a ++ b`, which joins lists in other languages, and
    /// for `n++`.
    fn increment(&self, operator: Part<'_>) -> Option<Fix> {
        let next = operator.end;
        if self.code.kind_at(next).begins_expression() && !self.code.begins_row(next) {
            let written = self.method_call(operator, "concat");
            return Some(fixes::call_concat(written.as_deref()));
        }
        let name = operator.first.checked_sub(1)?;
        (self.code.kind_at(name) == Kind::Ident)
            .then(|| self.bound_again(operator, |name| format!("{name} + 1")))
            .flatten()
    }

    /// Returns the fix `x = 1` for `x := 1`.
    fn colon_equals(&self, operator: Part<'_>) -> Option<Fix> {
        let name = operator.first.checked_sub(1)?;
        let bound = self.bare_tuple(operator.first).or_else(|| {
            let is_name = self.code.kind_at(name) == Kind::Ident;
            is_name.then(|| self.code.text_at(name).to_owned())
        })?;
        let value = self.code.value_after(operator.end - 1);
        Some(fixes::bind_with_equals(&bound, value.as_deref()))
    }

    /// Returns `a / b` for `a // b`.
    fn joined(&self, operator: Part<'_>, correct: &str) -> Option<String> {
        let left = self.code.operand_before(operator.first)?.shown()?;
        let right = self.code.operand_from(operator.end)?.shown()?;
        let written = format!("{left} {correct} {right}");
        is_short(&written).then_some(written)
    }

    /// Returns `a.pow(b)` for `a ** b`.
    fn method_call(&self, operator: Part<'_>, method: &str) -> Option<String> {
        let receiver = self.code.operand_before(operator.first)?.shown()?;
        let argument = self.code.operand_from(operator.end)?.shown()?;
        let written = format!("{receiver}.{method}({argument})");
        is_short(&written).then_some(written)
    }

    /// Returns `g(f(a), 1)` for the first `|>` of `a |> f |> g(1)`.
    fn piped(&self, operator: Part<'_>) -> Option<String> {
        let first = self.code.expression_before(operator.first)?;
        let mut value = first.shown()?.to_owned();
        let mut bar = operator.first;
        while self.code.kind_at(bar) == Kind::Bar && self.code.kind_at(bar + 1) == Kind::Gt {
            let step = self.code.operand_from(bar + 2)?;
            value = self.pipe_step(step, &value)?;
            bar = step.end;
        }
        is_short(&value).then_some(value)
    }

    /// Returns `g(value, 1)` for the step `g(1)`, and `f(value)` for `f`.
    fn pipe_step(&self, step: Part<'_>, value: &str) -> Option<String> {
        let last = step.end - 1;
        let open = (step.first..step.end).rev().find(|&at| {
            self.code.kind_at(at) == Kind::CallParen && self.code.closing_of(at) == Some(last)
        });
        let Some(open) = open else {
            let is_name = self.code.kind_at(last).is_name();
            return is_name.then(|| Some(format!("{}({value})", step.shown()?)))?;
        };
        let function = self.code.part(step.first..open).shown()?;
        let arguments = self.code.part(open + 1..last);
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
        let line = self.code.line;
        if before == line && self.code.kind_at(line) != Kind::KwImport {
            let ty = self.code.rest_of_row(after);
            return Some(fixes::write_one_colon(self.code.text_at(line), ty));
        }
        let is_path = self.code.kind_at(before).is_name()
            && self.code.kind_at(after).is_name()
            && self.code.touches_next(before)
            && self.code.touches_next(after - 1);
        if is_path {
            let [before, after] = [before, after].map(|at| self.code.text_at(at));
            return Some(fixes::write_dot(before, after));
        }
        if !self.code.kind_at(before).ends_operand() {
            return None;
        }
        let written = || {
            let first = self.code.operand_before(operator.first)?.shown()?;
            let rest = self.code.operand_from(after)?;
            if self.code.kind_at(rest.end) == Kind::Colon {
                return None;
            }
            let rest = rest.shown()?;
            let written = format!("[{first}, *{rest}]");
            is_short(&written).then_some(written)
        };
        Some(fixes::write_list_with_rest(written().as_deref()))
    }
}
