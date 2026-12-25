//! Recognises what is written as another language would write it.
//!
//! A suggestion is made only where the tokens leave no doubt what was meant,
//! since a wrong one costs the reader more than none.

use super::error::SyntaxError;
use super::grammar::{is_name, snake_case};
use super::lex::Kind;
use super::nearby::is_short;
use super::unexpected::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::definitions::NamedFunction;
use faun_diagnostics::syntax::fixes::{self, Fix, Loop};
use faun_diagnostics::syntax::foreign;
use faun_diagnostics::syntax::{conditions, definitions};

/// What other languages call to write a line.
pub(crate) const PRINTERS: [&str; 5] = ["print", "println", "printf", "puts", "echo"];

/// The methods that call a lambda with each element.
const LOOPS: [&str; 5] = ["each!", "each", "for_each", "forEach", "map"];

/// A whole line in a help can be longer than an expression in one.
const LONGEST_LINE: usize = 80;

pub(crate) const FUNCTION_KEYWORDS: [&str; 5] = ["fn", "fun", "func", "function", "lambda"];

/// The types that C and its descendants write before a name, except `double`,
/// which is as likely a function.
pub(crate) const C_TYPES: [&str; 7] = ["int", "float", "bool", "string", "char", "auto", "long"];

impl Unexpected<'_> {
    /// Reports a keyword, operator or comment that Faun does not have.
    pub(crate) fn foreign(&self) -> Option<SyntaxError> {
        self.comment()
            .or_else(|| self.declaration())
            .or_else(|| self.keyword())
            .or_else(|| self.loop_with_a_header())
            .or_else(|| self.condition_after_its_value())
            .or_else(|| self.word_operator())
            .or_else(|| self.ternary())
            .or_else(|| self.fat_arrow())
            .or_else(|| self.operator(-1))
            .or_else(|| self.operator(0))
    }

    /// A comment's mark before the token, or at its line's start, where
    /// `--` goes on with the line above.
    fn comment(&self) -> Option<SyntaxError> {
        let first_on_line = (self.line..=self.at)
            .rev()
            .find(|&at| self.is_first_on_line(self.tokens[at]))
            .and_then(|first| isize::try_from(first).ok())
            .zip(isize::try_from(self.at).ok())
            .map(|(first, at)| first - at);
        [-1, 0].into_iter().chain(first_on_line).find_map(|at| {
            let pair = self.pair(at)?;
            let begins = matches!(pair, "//" | "/*" | "--")
                && (pair != "//" || self.is_first_on_line(self.token(at)?));
            begins.then(|| SyntaxError::new(self.span(at, at + 1), foreign::comment_mark(pair)))
        })
    }

    /// The unexpected token follows the keyword, which was read as a name.
    fn keyword(&self) -> Option<SyntaxError> {
        if self.at == self.line || self.kind(-1) != Some(Kind::Ident) {
            return None;
        }
        let word = self.text(-1);
        let fix = if self.begins_line(-1) {
            self.declaration_keyword(word)
                .or_else(|| self.expression_keyword(word))
        } else {
            self.expression_keyword(word)
        }?;
        let message = match word {
            "not" => foreign::unknown_operator(word, Some(fix)),
            "for" | "while" => foreign::unknown_loop(word, fix),
            _ => foreign::unknown_keyword(word, fix),
        };
        Some(SyntaxError::new(self.span(-1, -1), message))
    }

    fn declaration_keyword(&self, word: &str) -> Option<Fix> {
        let name = self.text(0);
        let is_value = matches!(self.kind(0), Some(Kind::Ident | Kind::EffectIdent));
        let is_type = self.kind(0) == Some(Kind::TypeIdent);
        Some(match word {
            "def" | "fn" | "func" | "fun" | "function" if is_value => self.function_after(self.at),
            "let" | "const" | "var" | "val" | "mut" => return self.binding_after_keyword(),
            "type" if is_type && self.expression_like(self.at + 1, Kind::Bar) => {
                fixes::start_with_tags(name, self.tags_after(self.at + 1).as_deref())
            }
            "type" if is_type => return self.type_named(self.at),
            "data" | "enum" if is_type => {
                fixes::start_with_tags(name, self.tags_after(self.at + 1).as_deref())
            }
            "struct" | "class" | "record" if is_type => {
                fixes::start_with_record(name, self.fields_after(self.at + 1).as_deref())
            }
            "from" | "use" | "using" if is_value => self.import_after(self.at),
            "test" | "assert" | "it" if self.begins_test() => {
                fixes::write_expect(self.tested_condition().as_deref())
            }
            _ => return None,
        })
    }

    /// `let x = …`, `let mut x = …`, `let x: T = …` or `let (a, b) = …`.
    fn binding_after_keyword(&self) -> Option<Fix> {
        let skips = usize::from(self.text(0) == "mut" && self.kind(1) == Some(Kind::Ident));
        let name = self.at + skips;
        let end = match self.kind_at(name) {
            Kind::Ident | Kind::EffectIdent => name,
            Kind::LParen => self.closing_of(name)?,
            Kind::TypeIdent if self.text_at(name + 1) != "(" => name,
            _ => return None,
        };
        let equals = match self.kind_at(end + 1) {
            Kind::Eq => Some(end + 1),
            Kind::Colon => (end + 1..self.row_end(end)).find(|&at| self.kind_at(at) == Kind::Eq),
            _ if end > name => None,
            _ if skips == 0 => return None,
            _ => None,
        };
        let value = equals.and_then(|equals| self.value_after(equals));
        let lowercase = snake_case(self.text_at(name));
        let bound = match self.kind_at(name) {
            Kind::TypeIdent => &lowercase,
            _ => self.code(name, end)?,
        };
        if value.is_none()
            && let Some(function) = equals.and_then(|equals| self.arrow_function(bound, equals))
        {
            return Some(function);
        }
        Some(if end == name {
            fixes::start_with_name(bound, value.as_deref())
        } else {
            fixes::start_with_pattern(bound, value.as_deref())
        })
    }

    /// `const f = (x) => x + 1`, where `name` is `f`.
    fn arrow_function(&self, name: &str, equals: usize) -> Option<Fix> {
        let arrow =
            (equals..self.row_end(equals)).find(|&at| self.kind_at(at) == Kind::FatArrow)?;
        let [(first, _)] = self.split(equals + 1, arrow, Kind::Comma)[..] else {
            return None;
        };
        let parameters = match self.kind_at(first) {
            Kind::LParen if self.closing_of(first) == Some(arrow - 1) => self.inside(first),
            Kind::Ident if first + 1 == arrow => Some(self.text_at(first).to_owned()),
            _ => None,
        }?;
        let body = self.value_after(arrow);
        Some(fixes::start_with_function(
            &format!("{name}({parameters})"),
            body.as_deref(),
        ))
    }

    /// The function that begins at `name`, with only its parameters' names, and
    /// its body where that is on its row.
    fn function_after(&self, name: usize) -> Fix {
        let function = self.text_at(name);
        let open = name + 1;
        let end = (self.kind_at(open) == Kind::CallParen)
            .then(|| self.closing_of(open))
            .flatten();
        if function == "main" {
            return fixes::start_with_function("main!(host)", None);
        }
        let Some(end) = end else {
            return fixes::start_with_function(&format!("{function}(…)"), None);
        };
        let names: Vec<&str> = self
            .split(open + 1, end, Kind::Comma)
            .into_iter()
            .filter(|&(first, last)| first < last)
            .map(|(first, _)| self.text_at(first))
            .collect();
        let head = format!("{function}({})", names.join(", "));
        let row_end = self.row_end(end);
        let body = (end..row_end)
            .find(|&at| {
                self.kind_at(at) == Kind::LBrace && self.closing_of(at) == Some(row_end - 1)
            })
            .and_then(|open| self.value_between(open, row_end - 1));
        fixes::start_with_function(&head, body.as_deref())
    }

    /// Whether a token of `kind` is on the row, after the token at `first`.
    pub(crate) fn expression_like(&self, first: usize, kind: Kind) -> bool {
        (first..self.row_end(first)).any(|at| self.kind_at(at) == kind)
    }

    /// `A, B` for `{ A, B }`, `= A | B` or `= A of a | B` after a type's name.
    fn tags_after(&self, first: usize) -> Option<String> {
        let (from, to, separator) = match self.kind_at(first) {
            Kind::LBrace => (first + 1, self.closing_of(first)?, Kind::Comma),
            Kind::Eq => (first + 1, self.row_end(first), Kind::Bar),
            _ => return None,
        };
        let tags = self
            .split(from, to, separator)
            .into_iter()
            .filter(|&(first, end)| first < end)
            .map(|(first, end)| self.tag(first, end))
            .collect::<Option<Vec<_>>>()?;
        let tags = tags.join(", ");
        (!tags.is_empty() && is_short(&tags)).then_some(tags)
    }

    /// A tag as written, or `Tag(a, b)` for `Tag a b`.
    pub(crate) fn tag(&self, first: usize, end: usize) -> Option<String> {
        if self.kind_at(first) != Kind::TypeIdent {
            return None;
        }
        let name = self.text_at(first);
        let is_whole = first + 1 == end
            || self.kind_at(first + 1) == Kind::CallParen
                && self.closing_of(first + 1) == Some(end - 1);
        if is_whole {
            return self.code(first, end - 1).map(str::to_owned);
        }
        let are_names =
            (first + 1..end).all(|at| matches!(self.kind_at(at), Kind::TypeIdent | Kind::Ident));
        let fields: Vec<&str> = (first + 1..end).map(|at| self.text_at(at)).collect();
        are_names.then(|| format!("{name}({})", fields.join(", ")))
    }

    /// The fields in the braces after a type's name, on any number of rows.
    fn fields_after(&self, open: usize) -> Option<String> {
        if self.kind_at(open) != Kind::LBrace {
            return None;
        }
        let close = self.closing_of(open)?;
        let fields = self
            .split(open + 1, close, Kind::Comma)
            .into_iter()
            .filter(|&(first, end)| first < end)
            .map(|(first, end)| {
                let is_field = self.kind_at(first) == Kind::Ident
                    && self.kind_at(first + 1) == Kind::Colon
                    && !(first..end).any(|at| self.kind_at(at) == Kind::Error);
                is_field.then(|| self.code(first, end - 1)).flatten()
            })
            .collect::<Option<Vec<_>>>()?
            .join(", ");
        (!fields.is_empty() && is_short(&fields)).then_some(fields)
    }

    /// `from module import a, b`.
    fn import_after(&self, first: usize) -> Fix {
        let mut last = first;
        while self.kind_at(last + 1) == Kind::Dot && self.kind_at(last + 2) == Kind::Ident {
            last += 2;
        }
        // Rust's `std` is Faun's `faun`.
        let module = match self.code(first, last) {
            Some("std") => "faun",
            module => module.unwrap_or("module"),
        };
        let names = (self.kind_at(last + 1) == Kind::KwImport)
            .then(|| self.names_from(last + 2, self.row_end(last + 1)))
            .flatten();
        fixes::import_names(module, names.as_deref())
    }

    /// The names from `first` to before `end`, where only commas are between
    /// them.
    pub(crate) fn names_from(&self, first: usize, end: usize) -> Option<String> {
        let is_list = first < end
            && (first..end)
                .all(|at| is_name(self.kind_at(at)) != (self.kind_at(at) == Kind::Comma));
        is_list
            .then(|| self.code(first, end - 1))
            .flatten()
            .map(str::to_owned)
    }

    /// Whether the word before the token begins another language's test rather
    /// than a function's definition with no parentheses, `test a = …`.
    fn begins_test(&self) -> bool {
        self.begins_operand(0) && !self.expression_like(self.at, Kind::Eq)
    }

    /// The condition of `assert a == b` or of `test "name" (a == b)`.
    fn tested_condition(&self) -> Option<String> {
        if self.kind(0) != Some(Kind::StrStart) {
            // `test name a == b` names the test.
            let is_named = self.kind(0) == Some(Kind::Ident)
                && self.begins_operand(1)
                && matches!(self.kind(1), Some(Kind::Ident | Kind::Number));
            let first = self.at + usize::from(is_named);
            return self.value_after(first.checked_sub(1)?);
        }
        let open = self.closing_of(self.at)? + 1;
        matches!(
            self.kind_at(open),
            Kind::LParen | Kind::CallParen | Kind::LBrace
        )
        .then(|| self.condition_in(open))
        .flatten()
    }

    /// `a == b` for a line `assert(a == b)`, `assert_eq!(a, b)` or
    /// `test("name", a == b)`, which calls another language's assertion.
    pub(crate) fn asserted(&self) -> Option<Message> {
        let open = self.line + 1;
        if self.kind_at(open) != Kind::CallParen {
            return None;
        }
        let close = self.closing_of(open)?;
        let written = match self.text_at(self.line) {
            "assert" | "assert!" => self.condition_in(open),
            "assert_eq" | "assert_eq!" | "assertEqual" | "assertEquals" => {
                match self.split(open + 1, close, Kind::Comma)[..] {
                    [(left, comma), (right, end)] => Some(format!(
                        "{} == {}",
                        self.code(left, comma.checked_sub(1)?)?,
                        self.code(right, end.checked_sub(1)?)?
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
        let close = self.closing_of(open)?;
        let first = open + 1;
        let first = first
            + usize::from(
                matches!(self.text_at(first), "assert") || self.kind_at(first) == Kind::KwExpect,
            );
        let last = self.expression_end(first)?;
        let compares = self
            .operators(first, last)
            .any(|kind| matches!(kind, Kind::EqEq | Kind::Ne));
        (last + 1 == close && compares)
            .then(|| self.translated(first, last))
            .flatten()
    }

    fn expression_keyword(&self, word: &str) -> Option<Fix> {
        if !self.begins_operand(0) {
            return None;
        }
        let open = self.opener().map(|open| self.tokens[open].kind);
        let in_list = matches!(open, Some(Kind::CallParen | Kind::LBracket | Kind::LBrace));
        let begins_line = self.begins_line(-1);
        let begins_value = begins_line || !self.kind(-2).is_some_and(Kind::ends_operand);
        Some(match word {
            "match" | "case" | "switch" if !in_list => {
                fixes::match_with_is(self.operand_from(self.at).map(bare))
            }
            "not" if self.at > self.line + 1 && self.kind(-2) == Some(Kind::KwIs) => {
                fixes::negate_test(self.negated_test().as_deref())
            }
            "not" => fixes::write_not(self.negated(self.at).as_deref()),
            "for" if !in_list => fixes::map_or_fold(self.loop_after(self.at)),
            "while" if !in_list => fixes::write_recursion(),
            "elif" | "elsif" | "elseif" if begins_line => fixes::write_another_if(),
            "let" | "var" | "val" | "const" if self.kind(1) == Some(Kind::Eq) => {
                fixes::bind_in_block(self.bound_at(self.at))
            }
            "try" if begins_value && self.tries_value() => {
                let bound = usize::from(self.kind(1) == Some(Kind::Eq)) * 2;
                fixes::return_early_after(self.operand_from(self.at + bound))
            }
            "try" | "catch" if begins_value && self.begins_attempt() => fixes::match_result(),
            "throw" | "raise" if begins_value && !in_list => {
                fixes::return_error(self.thrown().as_deref())
            }
            "assert" if begins_value && !in_list => {
                fixes::write_expect(self.value_after(self.at - 1).as_deref())
            }
            "new" if begins_value && self.kind(0) == Some(Kind::TypeIdent) => {
                fixes::remove_new(self.operand_from(self.at))
            }
            _ => return None,
        })
    }

    /// `try f(x)`, where the file has no function `try`.
    fn tries_value(&self) -> bool {
        matches!(self.kind(0), Some(Kind::Ident | Kind::TypeIdent)) && !self.defines(self.text(-1))
    }

    /// `try {` or `try (`, where the file has no function `try`.
    fn begins_attempt(&self) -> bool {
        matches!(self.kind(0), Some(Kind::LBrace | Kind::LParen)) && !self.defines(self.text(-1))
    }

    /// `"text"` for `"text"`, and for `new Error("text")`.
    fn thrown(&self) -> Option<String> {
        let first = self.at + usize::from(self.text(0) == "new");
        let is_error =
            self.kind_at(first) == Kind::TypeIdent && self.kind_at(first + 1) == Kind::CallParen;
        if is_error {
            return self.inside(first + 1);
        }
        self.translated(first, self.expression_end(first)?)
            .map(|written| bare(&written).to_owned())
    }

    /// `x` and `xs` of `for x in xs`.
    fn loop_after(&self, item: usize) -> Option<Loop<'_>> {
        let list = item + 2;
        if self.kind_at(item) != Kind::Ident || self.text_at(item + 1) != "in" {
            return None;
        }
        Some(Loop {
            item: self.text_at(item),
            list: self
                .looped_numbers(list)
                .or_else(|| Some(self.code(list, self.operand_end(list)?)?.to_owned()))?,
        })
    }

    /// The list of the numbers in the `1..n`, `range(n)` or `range(1, n)`
    /// that begins at `first`. The last one is `n - 1` in most languages.
    fn looped_numbers(&self, first: usize) -> Option<String> {
        let end = self.operand_end(first)?;
        let (start, last) = if [end + 1, end + 2].map(|at| self.kind_at(at)) == [Kind::Dot; 2] {
            let last = self.code(end + 3, self.operand_end(end + 3)?)?;
            (self.code(first, end)?, last)
        } else if self.text_at(first) == "range" && self.closing_of(first + 1) == Some(end) {
            match self.split(first + 2, end, Kind::Comma).as_slice() {
                [(only, last)] => ("0", self.code(*only, last.checked_sub(1)?)?),
                [(start, comma), (last, close)] => (
                    self.code(*start, comma.checked_sub(1)?)?,
                    self.code(*last, close.checked_sub(1)?)?,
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

    /// `!a` for what `not` or `~` before the token at `first` negates.
    pub(crate) fn negated(&self, first: usize) -> Option<String> {
        let ends = |at: usize| {
            matches!(self.kind_at(at), Kind::Amp | Kind::Bar)
                || matches!(self.text_at(at), "and" | "or")
        };
        let end = self.expression_end(first)? + 1;
        let last = (first..end)
            .find(|&at| ends(at) && self.is_outside(first, at))
            .unwrap_or(end)
            .checked_sub(1)?;
        let written = self.translated(first, last)?;
        let is_whole = self.has_operator(first, last);
        Some(if is_whole {
            format!("!({written})")
        } else {
            format!("!{written}")
        })
    }

    /// Whether no bracket opened from `first` is still open at `at`.
    fn is_outside(&self, first: usize, at: usize) -> bool {
        self.split(first, at + 1, self.kind_at(at))
            .iter()
            .any(|&(_, end)| end == at)
    }

    /// `!(a is b)` for `a is not b`, whose `b` is the token.
    fn negated_test(&self) -> Option<String> {
        let is = self.at.checked_sub(2)?;
        let value = self.code(self.expression_start(is.checked_sub(1)?)?, is - 1)?;
        let pattern = self.code(self.at, self.operand_end(self.at)?)?;
        Some(format!("!({value} is {pattern})"))
    }

    /// `for (…) {` and `while (…) {` in a block, whose word reads as a
    /// function's name.
    fn loop_with_a_header(&self) -> Option<SyntaxError> {
        let header = if self.kind(0) == Some(Kind::LBrace) && self.kind(-1) == Some(Kind::RParen) {
            self.opening_of(self.at - 1)?
        } else {
            self.opener()?
        };
        let word = header.checked_sub(1).filter(|&word| word > self.line)?;
        let is_for = self.text_at(word) == "for";
        let is_loop = self.kind_at(header) == Kind::CallParen
            && (is_for || self.text_at(word) == "while")
            && self.is_first_on_line(self.tokens[word]);
        is_loop.then(|| {
            let word = self.tokens[word];
            let fix = if is_for {
                fixes::map_or_fold(None)
            } else {
                fixes::write_recursion()
            };
            SyntaxError::new(
                word.span(),
                foreign::unknown_loop(word.text(self.source), fix),
            )
        })
    }

    /// `a if condition else b`.
    fn condition_after_its_value(&self) -> Option<SyntaxError> {
        let is_after = self.kind(0) == Some(Kind::KwIf)
            && self.follows_operand()
            && !self.is_first_on_line(self.tokens[self.at]);
        let next = (self.at + usize::from(is_after)..self.row_end(self.at))
            .find(|&at| matches!(self.kind_at(at), Kind::KwThen | Kind::KwElse))?;
        if !is_after || self.kind_at(next) != Kind::KwElse {
            return None;
        }
        let written = || {
            let value = self.code(self.expression_start(self.at - 1)?, self.at - 1)?;
            let condition = self.value_between(self.at, next)?;
            let otherwise = self.value_after(next)?;
            Some(format!("if {condition} then {value} else {otherwise}"))
        };
        let message = foreign::condition_after_value(written().as_deref());
        Some(SyntaxError::new(self.span(0, 0), message))
    }

    fn word_operator(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::Ident) || !self.follows_operand() {
            return None;
        }
        let word = self.text(0);
        let message = match word {
            "and" if self.begins_operand(1) => {
                let written = self.expression_around(self.at);
                foreign::unknown_operator(word, Some(fixes::write_and(written.as_deref())))
            }
            "or" if self.begins_operand(1) => {
                let written = self.expression_around(self.at);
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
        let end = self.operand_end(self.at + 1)?;
        let is_range = [end + 1, end + 2].map(|at| self.kind_at(at)) == [Kind::Dot; 2];
        Some(if is_range {
            let written = self
                .operand_before(self.at)
                .zip(self.code(self.at + 1, self.operand_end(end + 3)?))
                .map(|(value, range)| format!("{value} is {range}"));
            fixes::test_range(written.as_deref())
        } else {
            let written = self
                .operand_before(self.at)
                .zip(self.operand_from(self.at + 1))
                .map(|(value, list)| format!("{list}.contains({value})"));
            fixes::call_contains(written.as_deref())
        })
    }

    /// `U8.wrap(x)` for `x as U8`, whose `as` is the token.
    fn converted(&self) -> Option<String> {
        let value = self.operand_before(self.at)?;
        Some(match self.text(1) {
            "Nat" => format!("{value}.to_nat()"),
            "Int" => format!("{value}.to_int()"),
            ty @ ("U8" | "U16" | "U32" | "U64") => format!("{ty}.wrap({value})"),
            ty @ ("F32" | "F64") => format!("{ty}.round_of_nat({value})"),
            _ => return None,
        })
    }

    /// `xs.map(|x| y)` for `[y for x in xs]`, whose `for` is the token.
    fn mapped_list(&self) -> Option<String> {
        let open = self
            .opener()
            .filter(|&open| self.kind_at(open) == Kind::LBracket)?;
        let last = self.at - 1;
        // The `for` is a name to `expression_end`, which reads past it.
        let element = (self.expression_end(open + 1)? > last)
            .then(|| self.translated(open + 1, last))
            .flatten()?;
        let Loop { item, list } = self.loop_after(self.at + 1)?;
        let end = self.operand_end(self.at + 3)? + 1;
        let close = self.closing_of(open)?;
        let kept = match self.kind_at(end) {
            Kind::KwIf => {
                let condition = self.value_between(end, close)?;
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

    fn ternary(&self) -> Option<SyntaxError> {
        if self.kind(-1) != Some(Kind::Question) || !self.begins_operand(0) {
            return None;
        }
        let colon = (self.at..self.row_end(self.at))
            .take_while(|&at| self.kind_at(at) != Kind::Arrow)
            .find(|&at| self.kind_at(at) == Kind::Colon)?;
        let written = || {
            let question = self.at - 1;
            let before = question.checked_sub(1)?;
            let condition = self.translated(self.expression_start(before)?, before)?;
            let value = self.value_between(question, colon)?;
            let otherwise = self.value_after(colon)?;
            Some(format!("if {condition} then {value} else {otherwise}"))
        };
        let message = foreign::ternary(written().as_deref());
        Some(SyntaxError::new(self.span(-1, -1), message))
    }

    /// `(a, b)` for a block's line that binds `a, b = …`, whose names end by
    /// `end`.
    pub(crate) fn bare_tuple(&self, end: usize) -> Option<String> {
        let is_part = |kind| matches!(kind, Kind::Ident | Kind::Wild | Kind::Comma);
        let is_first = |at: usize| self.is_first_on_line(self.tokens[at]);
        let first = (self.line..=end)
            .rev()
            .find(|&at| is_first(at) || !is_part(self.tokens[at - 1].kind))?;
        let written = self.tokens[first..]
            .iter()
            .take_while(|token| is_part(token.kind))
            .count();
        let after = [first + written, first + written + 1]
            .map(|at| self.tokens.get(at).map_or(Kind::Eof, |token| token.kind));
        let binds = matches!(after, [Kind::Eq, _] | [Kind::Colon, Kind::Eq]);
        if self.opener().is_none() || !is_first(first) || written < 3 || !binds {
            return None;
        }
        let names = self.tokens[first]
            .span()
            .through(self.tokens[first + written - 1].span());
        Some(format!("({})", names.text(self.source)))
    }

    /// The tokens at `at` and after it, where they touch.
    fn pair(&self, at: isize) -> Option<&str> {
        let first = self.at.checked_add_signed(at)?;
        (first >= self.line && self.touches(at)).then(|| self.span(at, at + 1).text(self.source))
    }

    fn operator(&self, offset: isize) -> Option<SyntaxError> {
        let operator = self.pair(offset)?;
        let at = self.index(offset)?;
        if operator.ends_with('=')
            && let Some(name) = self.name_bound_in_lambda(at)
            && let Some(value) = self.changed_value(operator, at, name)
        {
            let message = self.lambda_changes(name, at, &value);
            return Some(SyntaxError::new(self.span(offset, offset + 1), message));
        }
        let whole = self.expression_around(at);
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
        let value = self.value_after(colon + 1);
        Some(fixes::bind_with_equals(&bound, value.as_deref()))
    }

    /// `a / b` for `a // b`, whose operator is `length` tokens from `at`.
    fn joined(&self, at: usize, length: usize, operator: &str) -> Option<String> {
        let (left, right) = (self.operand_before(at)?, self.operand_from(at + length)?);
        let written = format!("{left} {operator} {right}");
        is_short(&written).then_some(written)
    }

    /// `a.method(b)` for an operator of `length` tokens from `at`.
    fn method_call(&self, at: usize, length: usize, method: &str) -> Option<String> {
        let (receiver, argument) = (self.operand_before(at)?, self.operand_from(at + length)?);
        let written = format!("{receiver}.{method}({argument})");
        is_short(&written).then_some(written)
    }

    /// `/=` is another language's `!=` where it does not begin by naming what
    /// it assigns.
    fn assignment(&self, operator: &str, at: usize) -> Option<Fix> {
        let changed = self.bound_again(at, |name| {
            self.changed_value(operator, at, name)
                .unwrap_or_else(|| "…".to_owned())
        });
        changed.or_else(|| {
            let whole = self.expression_around(at);
            (operator == "/=").then(|| fixes::compare_unequal(whole.as_deref()))
        })
    }

    /// `n * (a + b)` for `n *= a + b`, whose operator is at `at`.
    fn changed_value(&self, operator: &str, at: usize, name: &str) -> Option<String> {
        let operator = match operator {
            "+=" | "-=" | "*=" | "/=" | "%=" => &operator[..1],
            _ => return None,
        };
        let value = self.value_after(at + 1).unwrap_or_else(|| "…".to_owned());
        let last = self.expression_end(at + 2);
        let needs_group = last.is_some_and(|last| {
            self.operators(at + 2, last)
                .any(|inner| !binds_tighter(inner, operator))
        });
        Some(if needs_group {
            format!("{name} {operator} ({value})")
        } else {
            format!("{name} {operator} {value}")
        })
    }

    /// The name that is all of a lambda's body before the operator at `at`.
    pub(crate) fn name_bound_in_lambda(&self, at: usize) -> Option<&str> {
        let name = at.checked_sub(1).filter(|&name| name > self.line)?;
        let is_parameter = (self.line..name - 1)
            .rev()
            .take_while(|&at| self.kind_at(at) != Kind::Bar)
            .any(|at| self.text_at(at) == self.text_at(name));
        (self.kind_at(name) == Kind::Ident && self.is_lambda_bar(name - 1) && !is_parameter)
            .then(|| self.text_at(name))
    }

    /// `|x| name = value`, whose `=` or operator is at `at`.
    pub(crate) fn lambda_changes(&self, name: &str, at: usize, value: &str) -> Message {
        foreign::lambda_changes_name(name, self.folded(name, at, value).as_deref())
    }

    /// `total = xs.fold(total, |total, x| total + x)` for a line
    /// `xs.each!(|x| total = total + x)`.
    fn folded(&self, name: &str, at: usize, value: &str) -> Option<String> {
        let close = at.checked_sub(2)?;
        let open = (self.line..close)
            .rev()
            .find(|&open| self.kind_at(open) == Kind::Bar)?;
        let call = open.checked_sub(1)?;
        let method = call.checked_sub(1)?;
        let dot = method.checked_sub(1)?;
        let is_loop = self.kind_at(call) == Kind::CallParen
            && LOOPS.contains(&self.text_at(method))
            && self.kind_at(dot) == Kind::Dot
            && self.is_first_on_line(self.tokens[self.closing_of(call)? + 1]);
        let list = self.operand_before(dot)?;
        let begins_line =
            self.is_first_on_line(self.tokens[self.operand_start(dot.checked_sub(1)?)?]);
        let item = self.code(open + 1, close - 1)?;
        if !is_loop || !begins_line || value.contains('…') {
            return None;
        }
        let written = format!("{name} = {list}.fold({name}, |{name}, {item}| {value})");
        (item != name && written.chars().count() <= LONGEST_LINE).then_some(written)
    }

    /// Binds what is before the operator at `at`, a name or a record's field
    /// at a line's start, to its new value.
    fn bound_again(&self, at: usize, value: impl Fn(&str) -> String) -> Option<Fix> {
        let last = at.checked_sub(1).filter(|&last| last >= self.line)?;
        let first = self.operand_start(last)?;
        let is_path = (first..=last).all(|at| {
            matches!(
                (self.kind_at(at), (at - first) % 2),
                (Kind::Ident, 0) | (Kind::Dot, 1)
            )
        });
        let begins_line = first == self.line
            || self.kind_at(first - 1) == Kind::LParen
            || self.is_first_on_line(self.tokens[first]);
        if !is_path || !begins_line {
            return None;
        }
        let written = self.code(first, last)?;
        let value = value(written);
        Some(match written.split_once('.') {
            Some((record, path)) => fixes::bind_changed_copy(record, path, &value),
            None => fixes::bind_again(written, &value),
        })
    }

    /// `g(f(a))` for `a |> f |> g`, whose first `|>` is at `at`. A stage with
    /// arguments takes the value before them.
    fn piped(&self, at: usize) -> Option<String> {
        let last = at.checked_sub(1)?;
        let mut value = self.code(self.expression_start(last)?, last)?.to_owned();
        let mut bar = at;
        while self.kind_at(bar) == Kind::Bar && self.kind_at(bar + 1) == Kind::Gt {
            let name = bar + 2;
            let end = self.operand_end(name)?;
            let call = (name..=end).rev().find(|&at| {
                self.kind_at(at) == Kind::CallParen && self.closing_of(at) == Some(end)
            });
            value = match call {
                Some(open) if open + 1 < end => format!(
                    "{}({value}, {})",
                    self.code(name, open - 1)?,
                    self.code(open + 1, end - 1)?
                ),
                Some(open) => format!("{}({value})", self.code(name, open - 1)?),
                None if is_name(self.kind_at(end)) => {
                    format!("{}({value})", self.code(name, end)?)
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
        let begins_item = colon.checked_sub(1) == Some(self.line);
        if self.tokens[self.line].kind != Kind::KwImport && begins_item {
            return Some(fixes::write_one_colon(before, self.rest_of_row(colon + 2)));
        }
        let joins_names = [at - 1, at + 2]
            .into_iter()
            .all(|side| self.kind(side).is_some_and(is_name));
        if joins_names && self.touches(at - 1) && self.touches(at + 1) {
            return Some(fixes::write_dot(before, after));
        }
        if !self.kind(at - 1).is_some_and(Kind::ends_operand) {
            return None;
        }
        let list = || {
            let first = self.operand_before(colon)?;
            let rest = self.operand_from(colon + 2)?;
            let written = format!("[{first}, *{rest}]");
            is_short(&written).then_some(written)
        };
        Some(fixes::write_list_with_rest(list().as_deref()))
    }

    fn fat_arrow(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::FatArrow) {
            return None;
        }
        let Some(open) = self.opener() else {
            if let Some(defined) = self.arrow_definition(self.line) {
                return Some(SyntaxError::new(self.span(0, 0), defined));
            }
            let head = self
                .at
                .checked_sub(1)
                .and_then(|last| self.code(self.line, last))
                .unwrap_or("f(x)");
            let body = self.value_after(self.at);
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::function_with_mark("=>", head, body.as_deref()),
            ));
        };
        let is_arm =
            self.kind_at(open) == Kind::LParen && open > 0 && self.kind_at(open - 1) == Kind::KwIs;
        if is_arm {
            return Some(self.arm_without_then());
        }
        Some(
            self.arrow_lambda().unwrap_or_else(|| {
                SyntaxError::new(self.span(0, 0), foreign::misplaced_fat_arrow())
            }),
        )
    }

    /// `f(x) -> x + 1` for `f = (x) => x + 1`, whose name is at `name`.
    fn arrow_definition(&self, name: usize) -> Option<Message> {
        if !matches!(self.kind_at(name), Kind::Ident | Kind::EffectIdent)
            || self.kind_at(name + 1) != Kind::Eq
        {
            return None;
        }
        let first = name + 2;
        let last = self.at.checked_sub(1)?;
        let parameters = match self.kind_at(first) {
            Kind::Ident | Kind::Wild if first == last => self.text_at(first),
            Kind::LParen if self.closing_of(first) == Some(last) && first + 1 < last => {
                self.code(first + 1, last - 1)?
            }
            _ => return None,
        };
        Some(definitions::parameters_after_name(NamedFunction {
            name: self.text_at(name),
            parameters,
            body: self.value_after(self.at).as_deref(),
        }))
    }

    /// An arm whose pattern is before another token than `then`.
    pub(crate) fn arm_without_then(&self) -> SyntaxError {
        let written = || {
            let last = self.at.checked_sub(1)?;
            let pattern = self.code(self.expression_start(last)?, last)?;
            let result = self.code(self.at + 1, self.expression_end(self.at + 1)?)?;
            Some(format!("{pattern} then {result}"))
        };
        SyntaxError::new(
            self.span(0, 0),
            conditions::arm_without_then(self.text(0), written().as_deref()),
        )
    }

    /// A lambda written `x -> …` or `(x, y) -> …` as an argument, whose arrow
    /// is the token.
    pub(crate) fn arrow_lambda(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(1)?;
        let (first, parameters) = match self.kind_at(last) {
            Kind::Ident | Kind::Wild => (last, self.text_at(last)),
            Kind::RParen => {
                let open = self.opening_of(last)?;
                if self.kind_at(open) == Kind::CallParen
                    && FUNCTION_KEYWORDS.contains(&self.text_at(open.checked_sub(1)?))
                {
                    return self
                        .begins_argument(open - 1)
                        .then(|| self.lambda_with_arrow(self.code(open + 1, last - 1)));
                }
                let are_names = (open + 1..last)
                    .all(|at| matches!(self.kind_at(at), Kind::Ident | Kind::Wild | Kind::Comma));
                if self.kind_at(open) != Kind::LParen || open + 1 == last || !are_names {
                    return None;
                }
                (open, self.code(open + 1, last - 1)?)
            }
            _ => return None,
        };
        self.begins_argument(first)
            .then(|| self.lambda_with_arrow(Some(parameters)))
    }

    pub(crate) fn begins_argument(&self, first: usize) -> bool {
        first
            .checked_sub(1)
            .is_some_and(|before| matches!(self.kind_at(before), Kind::CallParen | Kind::Comma))
    }

    /// Another language's lambda, whose body is after the token.
    fn lambda_with_arrow(&self, parameters: Option<&str>) -> SyntaxError {
        let body = self
            .expression_end(self.at + 1)
            .and_then(|end| self.translated(self.at + 1, end));
        SyntaxError::new(
            self.span(0, 0),
            foreign::lambda_with_arrow(parameters.unwrap_or("x"), body.as_deref()),
        )
    }

    /// `fn(x) { x + 1 }`, whose brace is the token.
    pub(crate) fn braced_lambda(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(1)?;
        let open = self.opening_of(last)?;
        let word = open.checked_sub(1)?;
        let is_lambda = self.kind(0) == Some(Kind::LBrace)
            && self.kind_at(open) == Kind::CallParen
            && FUNCTION_KEYWORDS.contains(&self.text_at(word))
            && self.begins_argument(word);
        if !is_lambda {
            return None;
        }
        let body = (self.closing_of(self.at)).and_then(|close| {
            let returns = usize::from(self.kind(1) == Some(Kind::KwReturn));
            self.value_between(self.at + returns, close)
        });
        Some(SyntaxError::new(
            self.span_of(word, word)?,
            foreign::unknown_keyword(
                self.text_at(word),
                fixes::write_lambda(self.code(open + 1, last - 1), body.as_deref()),
            ),
        ))
    }

    /// `lambda x, y: x + y` or `fn x -> x + 1`, whose first parameter is the
    /// token.
    pub(crate) fn python_lambda(&self) -> Option<SyntaxError> {
        let word = self.at.checked_sub(1)?;
        let end = (self.at..self.row_end(self.at))
            .find(|&at| !matches!(self.kind_at(at), Kind::Ident | Kind::Wild | Kind::Comma))?;
        let is_lambda = FUNCTION_KEYWORDS.contains(&self.text_at(word))
            && matches!(
                self.kind_at(end),
                Kind::Colon | Kind::Arrow | Kind::FatArrow
            )
            && self.begins_argument(word);
        if !is_lambda {
            return None;
        }
        let body = self
            .expression_end(end + 1)
            .and_then(|last| self.translated(end + 1, last));
        Some(SyntaxError::new(
            self.span(-1, -1),
            foreign::unknown_keyword(
                self.text_at(word),
                fixes::write_lambda(self.code(self.at, end - 1), body.as_deref()),
            ),
        ))
    }
}

/// Whether `inner` needs no parentheses on the right of `outer`.
fn binds_tighter(inner: Kind, outer: &str) -> bool {
    let is_product = matches!(inner, Kind::Star | Kind::Slash | Kind::Percent);
    match outer {
        "+" => is_product || matches!(inner, Kind::Plus | Kind::Minus),
        "-" => is_product,
        _ => false,
    }
}

/// `x` for `(x)`.
fn bare(value: &str) -> &str {
    match value
        .strip_prefix('(')
        .and_then(|inner| inner.strip_suffix(')'))
    {
        Some(inner) if !inner.contains([',', '(', ')']) => inner,
        _ => value,
    }
}
