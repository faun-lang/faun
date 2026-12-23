//! Recognises what is written as another language would write it.
//!
//! A suggestion is made only where the tokens leave no doubt what was meant,
//! since a wrong one costs the reader more than none.

use super::error::SyntaxError;
use super::grammar::is_name;
use super::lex::{Kind, Token};
use super::unexpected::Unexpected;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// What other languages call to write a line.
pub(crate) const PRINTERS: [&str; 5] = ["print", "println", "printf", "puts", "echo"];

/// The types that C and its descendants write before a name, except `double`,
/// which is as likely a function.
const C_TYPES: [&str; 7] = ["int", "float", "bool", "string", "char", "auto", "long"];

impl Unexpected<'_> {
    /// Reports a keyword, operator or comment that Faun does not have.
    pub(crate) fn foreign(&self) -> Option<SyntaxError> {
        self.comment()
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
            "def" | "fn" | "func" | "fun" | "function" if is_value => {
                fixes::start_with_function(name)
            }
            "let" | "const" | "var" | "val"
                if name == "mut" && self.kind(1) == Some(Kind::Ident) =>
            {
                fixes::start_with_name(self.text(1))
            }
            "let" | "const" | "var" | "val"
                if is_value && matches!(self.kind(1), Some(Kind::Eq | Kind::Colon)) =>
            {
                fixes::start_with_name(name)
            }
            "let" | "const" if self.kind(0) == Some(Kind::LParen) => fixes::start_with_pattern(),
            "type" if is_type => fixes::start_with_type(name),
            "data" | "enum" if is_type => fixes::start_with_tags(name),
            "struct" | "class" | "record" if is_type => fixes::start_with_record(name),
            "from" | "use" | "using" if is_value => fixes::import_names(),
            "pub" | "public" if self.kind(0).is_some_and(is_name) => fixes::export_names(),
            _ => return None,
        })
    }

    fn expression_keyword(&self, word: &str) -> Option<Fix> {
        if !self.begins_operand(0) {
            return None;
        }
        let open = self.opener().map(|open| self.tokens[open].kind);
        let in_list = matches!(open, Some(Kind::CallParen | Kind::LBracket | Kind::LBrace));
        Some(match word {
            "match" | "case" | "switch" if !in_list => fixes::match_with_is(),
            "not" if self.at > self.line + 1 && self.kind(-2) == Some(Kind::KwIs) => {
                fixes::negate_test()
            }
            "not" => fixes::write_not(),
            "lambda" if open == Some(Kind::CallParen) => fixes::write_parameters_in_bars(),
            "for" if !in_list => fixes::map_or_fold(),
            "while" if !in_list => fixes::write_recursion(),
            "elif" | "elsif" | "elseif" if self.begins_line(-1) => fixes::write_another_if(),
            _ => return None,
        })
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
        let is_loop = self.tokens[header].kind == Kind::CallParen
            && matches!(self.tokens[word].text(self.source), "for" | "while")
            && self.is_first_on_line(self.tokens[word]);
        is_loop.then(|| {
            let word = self.tokens[word];
            let fix = fixes::call_method_or_write_recursion();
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
        let next = self.tokens[self.at + usize::from(is_after)..]
            .iter()
            .take_while(|token| !self.is_first_on_line(**token))
            .find(|token| matches!(token.kind, Kind::KwThen | Kind::KwElse))?;
        (is_after && next.kind == Kind::KwElse)
            .then(|| SyntaxError::new(self.span(0, 0), foreign::condition_after_value()))
    }

    fn word_operator(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::Ident) || !self.follows_operand() {
            return None;
        }
        let word = self.text(0);
        let message = match word {
            "and" if self.begins_operand(1) => {
                foreign::unknown_operator(word, Some(fixes::write_and()))
            }
            "or" if self.begins_operand(1) => {
                foreign::unknown_operator(word, Some(fixes::write_or()))
            }
            "elif" | "elsif" | "elseif" if self.expects("`else`") => {
                foreign::unknown_keyword(word, fixes::write_another_if())
            }
            "for" if self.text(2) == "in" => foreign::unknown_keyword(word, fixes::map_list()),
            _ => return None,
        };
        Some(SyntaxError::new(self.span(0, 0), message))
    }

    fn ternary(&self) -> Option<SyntaxError> {
        let after_question = self.kind(-1) == Some(Kind::Question);
        let has_colon = || {
            self.tokens[self.at..]
                .iter()
                .take_while(|token| {
                    !matches!(token.kind, Kind::Eof | Kind::Arrow)
                        && !self.is_first_on_line(**token)
                })
                .any(|token| token.kind == Kind::Colon)
        };
        (after_question && self.begins_operand(0) && has_colon())
            .then(|| SyntaxError::new(self.span(-1, -1), foreign::ternary()))
    }

    /// `(a, b)` for a block's line that binds `a, b = …`, whose names end by
    /// `end`.
    fn bare_tuple(&self, end: usize) -> Option<String> {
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

    fn operator(&self, at: isize) -> Option<SyntaxError> {
        let operator = self.pair(at)?;
        let before = self.text(at - 1);
        let fix = match operator {
            "&&" => Some(fixes::write_and()),
            "||" if !matches!(self.kind(at - 1), Some(Kind::CallParen | Kind::Comma)) => {
                Some(fixes::write_or())
            }
            "//" => Some(fixes::divide_or_comment()),
            "**" => Some(fixes::call_pow()),
            "++" if self.begins_operand(at + 2) && !self.ends_line_after(at + 1) => {
                Some(fixes::call_concat())
            }
            "++" => (self.kind(at - 1) == Some(Kind::Ident) && self.begins_line(at - 1))
                .then(|| fixes::bind_incremented(before)),
            "<>" | "!==" => Some(fixes::compare_unequal()),
            "===" => Some(fixes::compare_equal()),
            "+=" | "-=" | "*=" | "/=" | "%=" => self.assignment(operator, at),
            "|>" => Some(fixes::pass_as_argument()),
            ":=" => self
                .bare_tuple(self.at.checked_add_signed(at)?)
                .or_else(|| (self.kind(at - 1) == Some(Kind::Ident)).then(|| before.to_owned()))
                .map(|bound| fixes::bind_with_equals(&bound)),
            "::" => self.double_colon(at),
            _ => return None,
        };
        Some(SyntaxError::new(
            self.span(at, at + 1),
            foreign::unknown_operator(operator, fix),
        ))
    }

    /// `/=` is another language's `!=` where it does not begin by naming what
    /// it assigns.
    fn assignment(&self, operator: &str, at: isize) -> Option<Fix> {
        let name = self.text(at - 1);
        let names_first = self.kind(at - 1) == Some(Kind::Ident) && self.begins_line(at - 1);
        if names_first {
            return Some(fixes::bind_again(name, operator.trim_end_matches('=')));
        }
        (operator == "/=").then(fixes::compare_unequal)
    }

    fn double_colon(&self, at: isize) -> Option<Fix> {
        let (before, after) = (self.text(at - 1), self.text(at + 2));
        let begins_item = self.at.checked_add_signed(at - 1) == Some(self.line);
        if self.tokens[self.line].kind != Kind::KwImport && begins_item {
            return Some(fixes::write_one_colon(before));
        }
        let joins_names = [at - 1, at + 2]
            .into_iter()
            .all(|side| self.kind(side).is_some_and(is_name));
        if joins_names && self.touches(at - 1) && self.touches(at + 1) {
            return Some(fixes::write_dot(before, after));
        }
        self.kind(at - 1)
            .is_some_and(Kind::ends_operand)
            .then(fixes::write_list_with_rest)
    }

    fn fat_arrow(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::FatArrow) {
            return None;
        }
        Some(SyntaxError::new(
            self.span(0, 0),
            foreign::fat_arrow(self.fat_arrow_fix()),
        ))
    }

    fn fat_arrow_fix(&self) -> Option<Fix> {
        let Some(open) = self.opener() else {
            return Some(fixes::write_arrow());
        };
        match self.tokens[open].kind {
            Kind::CallParen => self.arrow_lambda(0),
            Kind::LParen if open > 0 && self.tokens[open - 1].kind == Kind::KwIs => {
                Some(fixes::write_then_in_arm())
            }
            _ => None,
        }
    }

    /// Suggests a lambda for an argument written `x -> …` or `(x, y) -> …`,
    /// whose arrow is at `at`.
    fn arrow_lambda(&self, at: isize) -> Option<Fix> {
        let begins_argument =
            |before: Option<Kind>| matches!(before, Some(Kind::CallParen | Kind::Comma));
        if matches!(self.kind(at - 1), Some(Kind::Ident | Kind::Wild)) {
            return begins_argument(self.kind(at - 2))
                .then(|| fixes::write_bars(self.text(at - 1)));
        }
        if self.kind(at - 1) != Some(Kind::RParen) {
            return None;
        }
        let open = (self.line..self.at)
            .rev()
            .find(|&open| self.tokens[open].kind.is_opening())?;
        let parameters = self.tokens[open]
            .span()
            .through(self.span(at - 1, at - 1))
            .text(self.source);
        let is_lambda = self.tokens[open].kind == Kind::LParen
            && begins_argument(Some(self.tokens[open - 1].kind))
            && parameters.len() > 2;
        let parameters = parameters.strip_prefix('(')?.strip_suffix(')')?;
        (is_lambda && !parameters.contains(')')).then(|| fixes::write_bars(parameters))
    }

    /// The fix for a token that Faun has, but not here.
    pub(crate) fn likely_fix(&self) -> Option<Fix> {
        let kind = self.kind(0)?;
        let open = self.opener();
        self.import_fix(kind)
            .or_else(|| self.binding_fix(kind))
            .or_else(|| self.definition_fix(kind, open))
            .or_else(|| self.branch_fix(kind, open))
            .or_else(|| self.type_fix(kind))
            .or_else(|| self.value_fix(kind, open))
    }

    fn import_fix(&self, kind: Kind) -> Option<Fix> {
        let begins = self.at == self.line + 1;
        Some(match self.tokens[self.line].kind {
            Kind::KwImport if kind == Kind::LBrace && begins => fixes::name_module_first(),
            Kind::KwImport if kind == Kind::LBrace && self.kind(-1) == Some(Kind::Dot) => {
                let module = self.tokens[self.line + 1]
                    .span()
                    .through(self.span(-2, -2))
                    .text(self.source);
                fixes::separate_module(module)
            }
            Kind::KwImport if matches!(kind, Kind::LParen | Kind::CallParen) => {
                fixes::brace_imports()
            }
            Kind::KwExport if begins && is_name(kind) => fixes::brace_exports(),
            _ => return None,
        })
    }

    fn binding_fix(&self, kind: Kind) -> Option<Fix> {
        let has_type = match self.kind(-1) {
            Some(Kind::TypeIdent) => true,
            Some(Kind::Ident) => C_TYPES.contains(&self.text(-1)),
            _ => false,
        };
        match kind {
            Kind::Ident if has_type && self.begins_line(-1) && self.kind(1) == Some(Kind::Eq) => {
                Some(fixes::remove_type(self.text(0)))
            }
            Kind::Eq | Kind::Comma => self
                .bare_tuple(self.at)
                .map(|grouped| fixes::group_names(&grouped)),
            _ => None,
        }
    }

    fn definition_fix(&self, kind: Kind, open: Option<usize>) -> Option<Fix> {
        let first = self.tokens[self.line];
        let name = first.text(self.source);
        let follows_name = self.at == self.line + 1 && self.expects("`=`");
        match kind {
            Kind::Colon
                if open == Some(self.line + 1)
                    && self.tokens[self.line + 1].kind == Kind::CallParen =>
            {
                Some(fixes::write_signature(name))
            }
            Kind::LBrace if self.expects("`->`") && self.expects("`=`") => {
                Some(fixes::write_arrow_and_body())
            }
            Kind::EqEq if follows_name => Some(fixes::define_with_one_equals(name)),
            Kind::Ident | Kind::Wild if follows_name && first.kind != Kind::TypeIdent => {
                self.curried_parameters()
            }
            Kind::Arrow if self.expects("a new line") => self.curried_signature(),
            _ => None,
        }
    }

    fn branch_fix(&self, kind: Kind, open: Option<usize>) -> Option<Fix> {
        let is_match = open
            .and_then(|open| open.checked_sub(1))
            .is_some_and(|before| self.tokens[before].kind == Kind::KwIs);
        Some(match kind {
            Kind::LBrace | Kind::Colon if self.expects("`return`") => fixes::write_then_or_return(),
            Kind::LBrace | Kind::Colon if self.expected == ["`then`"] => {
                fixes::write_then_and_else()
            }
            Kind::Colon if is_match && self.expects("`then`") => fixes::write_then_in_arm(),
            Kind::Eq if self.expects("`then`") && !self.expects("`)`") => fixes::compare_equal(),
            Kind::KwThen if self.expects("a new line") && self.follows_bare_is() => {
                fixes::group_arms()
            }
            Kind::Comma if is_match && self.expects("a new line") => {
                fixes::separate_arms_by_lines()
            }
            _ => return None,
        })
    }

    fn type_fix(&self, kind: Kind) -> Option<Fix> {
        match kind {
            Kind::Lt if self.kind(-1) == Some(Kind::TypeIdent) && self.touches(-1) => {
                Some(fixes::group_type_arguments(self.text(-1)))
            }
            Kind::Bar
                if self.expects("`=>`")
                    || self.kind(-1) == Some(Kind::TypeIdent) && self.expects("`]`") =>
            {
                Some(fixes::write_tag_row())
            }
            _ => None,
        }
    }

    fn value_fix(&self, kind: Kind, open: Option<usize>) -> Option<Fix> {
        let open_kind = open.map(|open| self.tokens[open].kind);
        match kind {
            Kind::LBracket if self.follows_operand() && self.touches(-1) => {
                let is_name =
                    self.kind(-1) == Some(Kind::Ident) && self.kind(-2) != Some(Kind::Dot);
                Some(fixes::call_get(is_name.then(|| self.text(-1))))
            }
            Kind::Arrow if open_kind == Some(Kind::CallParen) => self.arrow_lambda(0),
            Kind::Bar if open_kind == Some(Kind::LBrace) => self.bar_in_braces(),
            Kind::Eq if open_kind == Some(Kind::LBrace) && self.kind(-1) == Some(Kind::Ident) => {
                Some(fixes::write_field_colon(self.text(-1)))
            }
            Kind::Plus if !self.follows_operand() && self.begins_operand(1) => {
                Some(fixes::remove_plus())
            }
            Kind::Number | Kind::Decimal if self.kind(-1) == Some(Kind::Dot) => {
                Some(fixes::destructure_tuple())
            }
            Kind::Dot if self.kind(1) == Some(Kind::Dot) && self.expects("`*`") => {
                Some(if open_kind == Some(Kind::LBrace) {
                    fixes::copy_record()
                } else {
                    fixes::copy_list()
                })
            }
            Kind::LParen => self.spaced_call(),
            _ => self.spaced_argument(),
        }
    }

    /// `{ |x| … }` and `{ record | field = … }`.
    fn bar_in_braces(&self) -> Option<Fix> {
        if self.kind(-1) == Some(Kind::LBrace) {
            return Some(fixes::remove_lambda_braces());
        }
        let updates = self.kind(-2) == Some(Kind::LBrace) && self.kind(1) == Some(Kind::Ident);
        updates.then(|| fixes::write_update(self.text(1), self.text(-1)))
    }

    /// Suggests `f(…)` for `f (`.
    fn spaced_call(&self) -> Option<Fix> {
        let follows_name = self.kind(-1).is_some_and(is_name) && !self.ends_line_after(-1);
        follows_name.then(|| fixes::close_up_call(self.text(-1)))
    }

    /// Suggests `add(a, b) -> …` for `add a b = …`.
    fn curried_parameters(&self) -> Option<Fix> {
        let parameters: Vec<&str> = self.tokens[self.at..]
            .iter()
            .take_while(|token| matches!(token.kind, Kind::Ident | Kind::Wild))
            .map(|token| token.text(self.source))
            .collect();
        let after = self.tokens.get(self.at + parameters.len())?;
        matches!(after.kind, Kind::Eq | Kind::Arrow)
            .then(|| fixes::group_parameters(self.text(-1), &parameters))
    }

    /// Suggests `(a, b) -> c` for a signature written `a -> b -> c`.
    fn curried_signature(&self) -> Option<Fix> {
        if self.tokens[self.line + 1].kind != Kind::Colon {
            return None;
        }
        let types: Vec<Token> = self.tokens[self.line + 2..]
            .iter()
            .take_while(|token| {
                matches!(token.kind, Kind::TypeIdent | Kind::Ident | Kind::Arrow)
                    && !self.is_first_on_line(**token)
            })
            .copied()
            .collect();
        let alternate = types
            .iter()
            .enumerate()
            .all(|(at, token)| (token.kind == Kind::Arrow) == (at % 2 == 1));
        let names: Vec<&str> = types
            .iter()
            .step_by(2)
            .map(|token| token.text(self.source))
            .collect();
        Some(match names.split_last() {
            Some((result, parameters)) if alternate && self.at < self.line + 2 + types.len() => {
                fixes::group_parameter_types(parameters, result)
            }
            _ => fixes::group_other_parameter_types(),
        })
    }

    /// Whether the pattern before the token follows an `is` that is no
    /// condition of an `if`.
    fn follows_bare_is(&self) -> bool {
        let mut at = self.at;
        while at > self.line {
            at -= 1;
            match self.tokens[at].kind {
                Kind::KwIs => return true,
                Kind::KwIf | Kind::KwThen | Kind::Arrow | Kind::Eq => return false,
                kind if kind.is_opening() => return false,
                kind if kind.is_closing() => match self.opening_of(at) {
                    Some(open) => at = open,
                    None => return false,
                },
                _ => {}
            }
        }
        false
    }

    /// The bracket that the closing one at `close` ends.
    fn opening_of(&self, close: usize) -> Option<usize> {
        let mut depth = 0_usize;
        (self.line..=close).rev().find(|&at| {
            let kind = self.tokens[at].kind;
            if kind.is_closing() {
                depth += 1;
            } else if kind.is_opening() {
                depth = depth.saturating_sub(1);
                return depth == 0;
            }
            false
        })
    }

    /// Suggests `f(x, y)` for `f x y`, where `y` ends the line.
    fn spaced_argument(&self) -> Option<Fix> {
        if !matches!(self.kind(-1), Some(Kind::Ident | Kind::EffectIdent))
            || !self.expects("a new line")
        {
            return None;
        }
        let function = self.text(-1);
        let arguments = match self.kind(0)? {
            Kind::StrStart => vec![self.whole_string()?],
            _ => self.names_to_line_end()?,
        };
        if self.kind(0) == Some(Kind::StrStart) && self.touches(-1) {
            return (function == "f").then(fixes::write_splice);
        }
        let start = self.member_chain()?;
        // Between two members of a tuple, a comma is as likely missing.
        if self.expects("`,`") && !self.is_first_on_line(self.tokens[start]) {
            return None;
        }
        if start + 1 == self.at && PRINTERS.contains(&function) {
            return Some(fixes::print_a_line());
        }
        let function = self.tokens[start]
            .span()
            .through(self.span(-1, -1))
            .text(self.source);
        Some(fixes::group_arguments(function, &arguments))
    }

    /// The names and numerals from the token to the end of its line, or to a
    /// `)`, where nothing else is there.
    fn names_to_line_end(&self) -> Option<Vec<&str>> {
        let row = self.tokens[self.at..].iter().take_while(|token| {
            !matches!(token.kind, Kind::Eof | Kind::RParen) && !self.is_first_on_line(**token)
        });
        let names = row
            .map(|token| {
                matches!(token.kind, Kind::Ident | Kind::Number).then(|| token.text(self.source))
            })
            .collect::<Option<Vec<_>>>()?;
        (!names.is_empty()).then_some(names)
    }

    /// The string that begins at the token, where it is short and ends its
    /// line.
    fn whole_string(&self) -> Option<&str> {
        let length = self.tokens[self.at..]
            .iter()
            .position(|token| token.kind == Kind::StrEnd)
            .and_then(|length| isize::try_from(length).ok())?;
        let text = self.span(0, length).text(self.source);
        (self.ends_line_after(length) && !text.contains('\n') && text.len() <= 40).then_some(text)
    }

    /// The first token of the chain of names, `a.b.c`, before the token.
    fn member_chain(&self) -> Option<usize> {
        let mut start = self.at.checked_sub(1)?;
        while start >= self.line + 2
            && self.tokens[start - 1].kind == Kind::Dot
            && self.tokens[start - 2].kind == Kind::Ident
        {
            start -= 2;
        }
        (start == self.line || self.tokens[start - 1].kind != Kind::Dot).then_some(start)
    }

    fn begins_line(&self, offset: isize) -> bool {
        let Some(at) = self.at.checked_add_signed(offset) else {
            return false;
        };
        at == self.line
            || at > self.line
                && (self.tokens[at - 1].kind == Kind::LParen
                    || self.is_first_on_line(self.tokens[at]))
    }
}
