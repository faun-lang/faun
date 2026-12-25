use crate::code::is_short;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes::{self, Loop};
use faun_diagnostics::syntax::foreign;

/// The methods that call a lambda with each element.
const LOOPS: [&str; 5] = ["each!", "each", "for_each", "forEach", "map"];

/// A whole line in a help can be longer than an expression in one.
const LONGEST_LINE: usize = 80;

impl Unexpected<'_> {
    /// `|x| total = total + x`. A name that its own value does not read is
    /// bound in the lambda, not changed.
    pub(super) fn binding_in_lambda(&self) -> Option<Message> {
        let name = self.name_bound_in_lambda(self.at)?;
        let last = self.code.expression_end(self.at + 1)?;
        let value = self.code.translated(self.at + 1, last)?;
        let reads_itself = (self.at + 1..=last)
            .any(|at| self.code.kind_at(at) == Kind::Ident && self.code.text_at(at) == name);
        reads_itself.then(|| self.lambda_changes(name, self.at, &value))
    }

    /// `x` and `xs` of `for x in xs`.
    pub(super) fn loop_after(&self, item: usize) -> Option<Loop<'_>> {
        let list = item + 2;
        if self.code.kind_at(item) != Kind::Ident || self.code.text_at(item + 1) != "in" {
            return None;
        }
        Some(Loop {
            item: self.code.text_at(item),
            list: self.looped_numbers(list).or_else(|| {
                Some(
                    self.code
                        .shown(list, self.code.operand_end(list)?)?
                        .to_owned(),
                )
            })?,
        })
    }

    /// The list of the numbers in the `1..n`, `range(n)` or `range(1, n)`
    /// that begins at `first`. The last one is `n - 1` in most languages.
    fn looped_numbers(&self, first: usize) -> Option<String> {
        let end = self.code.operand_end(first)?;
        let (start, last) = if [end + 1, end + 2].map(|at| self.code.kind_at(at)) == [Kind::Dot; 2]
        {
            let last = self.code.shown(end + 3, self.code.operand_end(end + 3)?)?;
            (self.code.shown(first, end)?, last)
        } else if self.code.text_at(first) == "range"
            && self.code.closing_of(first + 1) == Some(end)
        {
            match self.code.split(first + 2, end, Kind::Comma).as_slice() {
                [(only, last)] => ("0", self.code.shown(*only, last.checked_sub(1)?)?),
                [(start, comma), (last, close)] => (
                    self.code.shown(*start, comma.checked_sub(1)?)?,
                    self.code.shown(*last, close.checked_sub(1)?)?,
                ),
                _ => return None,
            }
        } else {
            return None;
        };
        Some(if start == "0" {
            format!("List.range({last})")
        } else {
            format!("List.range({last}).drop({start})")
        })
    }

    /// `for (…) {` and `while (…) {` in a block, whose word reads as a
    /// function's name.
    pub(super) fn loop_with_a_header(&self) -> Option<SyntaxError> {
        let header = if self.kind(0) == Some(Kind::LBrace) && self.kind(-1) == Some(Kind::RParen) {
            self.code.opening_of(self.at - 1)?
        } else {
            self.opener()?
        };
        let word = header
            .checked_sub(1)
            .filter(|&word| word > self.code.line)?;
        let is_for = self.code.text_at(word) == "for";
        let is_loop = self.code.kind_at(header) == Kind::CallParen
            && (is_for || self.code.text_at(word) == "while")
            && self.code.is_first_on_line(self.code.tokens[word]);
        is_loop.then(|| {
            let word = self.code.tokens[word];
            let fix = if is_for {
                fixes::map_or_fold(None)
            } else {
                fixes::write_recursion()
            };
            SyntaxError::new(
                word.span(),
                foreign::unknown_loop(word.text(self.code.source), fix),
            )
        })
    }

    /// `xs.map(|x| y)` for `[y for x in xs]`, whose `for` is the token.
    pub(super) fn mapped_list(&self) -> Option<String> {
        let open = self
            .opener()
            .filter(|&open| self.code.kind_at(open) == Kind::LBracket)?;
        let last = self.at - 1;
        // The `for` is a name to `expression_end`, which reads past it.
        let element = (self.code.expression_end(open + 1)? > last)
            .then(|| self.code.translated(open + 1, last))
            .flatten()?;
        let Loop { item, list } = self.loop_after(self.at + 1)?;
        let end = self.code.operand_end(self.at + 3)? + 1;
        let close = self.code.closing_of(open)?;
        let kept = match self.code.kind_at(end) {
            Kind::KwIf => {
                let condition = self.code.value_between(end, close)?;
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

    /// The name that is all of a lambda's body before the operator at `at`.
    pub(super) fn name_bound_in_lambda(&self, at: usize) -> Option<&str> {
        let name = at.checked_sub(1).filter(|&name| name > self.code.line)?;
        let is_parameter = (self.code.line..name - 1)
            .rev()
            .take_while(|&at| self.code.kind_at(at) != Kind::Bar)
            .any(|at| self.code.text_at(at) == self.code.text_at(name));
        (self.code.kind_at(name) == Kind::Ident
            && self.code.is_lambda_bar(name - 1)
            && !is_parameter)
            .then(|| self.code.text_at(name))
    }

    /// `|x| name = value`, whose `=` or operator is at `at`.
    pub(super) fn lambda_changes(&self, name: &str, at: usize, value: &str) -> Message {
        foreign::lambda_changes_name(name, self.folded(name, at, value).as_deref())
    }

    /// `total = xs.fold(total, |total, x| total + x)` for a line
    /// `xs.each!(|x| total = total + x)`.
    fn folded(&self, name: &str, at: usize, value: &str) -> Option<String> {
        let close = at.checked_sub(2)?;
        let open = (self.code.line..close)
            .rev()
            .find(|&open| self.code.kind_at(open) == Kind::Bar)?;
        let call = open.checked_sub(1)?;
        let method = call.checked_sub(1)?;
        let dot = method.checked_sub(1)?;
        let is_loop = self.code.kind_at(call) == Kind::CallParen
            && LOOPS.contains(&self.code.text_at(method))
            && self.code.kind_at(dot) == Kind::Dot
            && self
                .code
                .is_first_on_line(self.code.tokens[self.code.closing_of(call)? + 1]);
        let list = self.code.operand_before(dot)?;
        let begins_line = self
            .code
            .is_first_on_line(self.code.tokens[self.code.operand_start(dot.checked_sub(1)?)?]);
        let item = self.code.shown(open + 1, close - 1)?;
        if !is_loop || !begins_line || value.contains('…') {
            return None;
        }
        let written = format!("{name} = {list}.fold({name}, |{name}, {item}| {value})");
        (item != name && written.chars().count() <= LONGEST_LINE).then_some(written)
    }
}
