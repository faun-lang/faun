//! Explains loops, which Faun doesn't have, and lambdas that change a
//! variable outside them.

use super::Unexpected;
use crate::code::{Part, is_short};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes::{self, Loop};
use faun_diagnostics::syntax::foreign;

/// The methods that call a lambda with each element.
const LOOPS: [&str; 5] = ["each!", "each", "for_each", "forEach", "map"];

/// The length of the longest `total = xs.fold(…)` that an error shows. It can
/// be longer than an expression in a sentence, because the error prints it on a
/// row of its own.
const LONGEST_LINE: usize = 80;

impl Unexpected<'_> {
    /// Explains `for (…) {` and `while (…) {` in a block. The parser reads
    /// `for(…)` as a call and stops in it or at the `{`.
    pub(super) fn loop_with_a_header(&self) -> Option<SyntaxError> {
        let open = if self.kind(0) == Kind::LBrace && self.kind(-1) == Kind::RParen {
            self.code.opening_of(self.at - 1)?
        } else {
            self.opener()?
        };
        let keyword = open.checked_sub(1).filter(|&at| at > self.code.line)?;
        if self.code.kind_at(open) != Kind::CallParen || !self.code.begins_row(keyword) {
            return None;
        }
        let word = self.code.text_at(keyword);
        let fix = match word {
            "for" => fixes::map_or_fold(None),
            "while" => fixes::write_recursion(),
            _ => return None,
        };
        Some(SyntaxError::new(
            self.code.tokens[keyword].span(),
            foreign::unknown_loop(word, fix),
        ))
    }

    /// Returns `x` and `xs` for the first `x` of `x in xs`.
    pub(super) fn loop_after(&self, item: usize) -> Option<Loop<'_>> {
        if self.code.kind_at(item) != Kind::Ident || self.code.text_at(item + 1) != "in" {
            return None;
        }
        let list = self.code.operand_from(item + 2)?;
        let is_range = self.code.kind_at(list.end) == Kind::Dot
            || self.code.text_at(list.first) == "range" && !self.code.defines("range");
        Some(Loop {
            item: self.code.text_at(item),
            list: if is_range {
                self.numbers_from(list)?
            } else {
                list.shown()?.to_owned()
            },
        })
    }

    /// Returns `List.range(n)` for `0..n`, `range(n)` and `range(0, n)`. In
    /// most languages, these end at `n - 1`, as `List.range` does.
    fn numbers_from(&self, list: Part<'_>) -> Option<String> {
        let is_range = [list.end, list.end + 1].map(|at| self.code.kind_at(at)) == [Kind::Dot; 2];
        let is_call = self.code.text_at(list.first) == "range"
            && self.code.closing_of(list.first + 1) == Some(list.end - 1);
        let (start, end) = if is_range {
            let end = self.code.operand_from(list.end + 2)?;
            (list.shown()?, end.shown()?)
        } else if is_call {
            match self.code.inside(list.first + 1)?.split(Kind::Comma)[..] {
                [end] => ("0", end.shown()?),
                [start, end] => (start.shown()?, end.shown()?),
                _ => return None,
            }
        } else {
            return None;
        };
        Some(if start == "0" {
            format!("List.range({end})")
        } else {
            format!("List.range({end}).drop({start})")
        })
    }

    /// Returns `xs.keep_if(|x| a).map(|x| y)` for `[y for x in xs if a]`, whose
    /// `for` is the token.
    pub(super) fn mapped_list(&self) -> Option<String> {
        let open = self
            .opener()
            .filter(|&open| self.code.kind_at(open) == Kind::LBracket)?;
        let element = self.code.part(open + 1..self.at);
        // The `for` is a name, so the expression includes it.
        if self.code.expression_from(element.first)?.end < element.end {
            return None;
        }
        let element = element.translated()?;
        let Loop { item, list } = self.loop_after(self.at + 1)?;
        let end = self.code.operand_from(self.at + 3)?.end;
        let close = self.code.closing_of(open)?;
        let kept = match self.code.kind_at(end) {
            Kind::KwIf => {
                let condition = self.code.part(end + 1..close).value()?;
                format!(".keep_if(|{item}| {condition})")
            }
            _ if end == close => String::new(),
            _ => return None,
        };
        let mapped = if element == item {
            String::new()
        } else {
            format!(".map(|{item}| {element})")
        };
        let written = format!("{list}{kept}{mapped}");
        is_short(&written).then_some(written)
    }

    /// Explains `|x| total = total + x`. Returns `None` for `|x| y = x + 1`,
    /// which doesn't read `y`, so it was meant to bind a new name.
    pub(super) fn binding_in_lambda(&self) -> Option<Message> {
        let name = self.name_bound_in_lambda(self.at)?;
        let value = self.code.expression_from(self.at + 1)?;
        let written = value.translated()?;
        let reads_itself = (value.first..value.end)
            .any(|at| self.code.kind_at(at) == Kind::Ident && self.code.text_at(at) == name);
        reads_itself.then(|| self.lambda_changes(name, self.at, &written))
    }

    /// Returns `total` for the operator of `|x| total = …` and
    /// `|x| total += …`, unless the lambda has a parameter `total`.
    pub(super) fn name_bound_in_lambda(&self, operator: usize) -> Option<&str> {
        let name = operator
            .checked_sub(1)
            .filter(|&name| name > self.code.line)?;
        let is_parameter = (self.code.line..name - 1)
            .rev()
            .take_while(|&at| self.code.kind_at(at) != Kind::Bar)
            .any(|at| self.code.text_at(at) == self.code.text_at(name));
        (self.code.kind_at(name) == Kind::Ident
            && self.code.is_lambda_bar(name - 1)
            && !is_parameter)
            .then(|| self.code.text_at(name))
    }

    /// Explains `|x| name = value`, whose `=` or other operator is at
    /// `operator`.
    pub(super) fn lambda_changes(&self, name: &str, operator: usize, value: &str) -> Message {
        foreign::lambda_changes_name(name, self.folded(name, operator, value).as_deref())
    }

    /// Returns `total = xs.fold(total, |total, x| total + x)` for a line
    /// `xs.each!(|x| total = total + x)`.
    fn folded(&self, name: &str, operator: usize, value: &str) -> Option<String> {
        let close = operator.checked_sub(2)?;
        let bar = (self.code.line..close)
            .rev()
            .find(|&at| self.code.kind_at(at) == Kind::Bar)?;
        let open = bar.checked_sub(1)?;
        let dot = bar.checked_sub(3)?;
        let is_loop = self.code.kind_at(open) == Kind::CallParen
            && LOOPS.contains(&self.code.text_at(dot + 1))
            && self.code.kind_at(dot) == Kind::Dot
            && self.code.begins_row(self.code.closing_of(open)? + 1);
        let list = self.code.operand_before(dot)?;
        let item = self.code.part(bar + 1..close).shown()?;
        if !is_loop || !self.code.begins_row(list.first) || item == name || value.contains('…') {
            return None;
        }
        let list = list.shown()?;
        let written = format!("{name} = {list}.fold({name}, |{name}, {item}| {value})");
        (written.chars().count() <= LONGEST_LINE).then_some(written)
    }
}
