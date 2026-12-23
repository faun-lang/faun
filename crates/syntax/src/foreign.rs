//! Recognises what is written as another language would write it.
//!
//! A suggestion is made only where the tokens leave no doubt what was meant,
//! since a wrong one costs the reader more than none.

use super::error::SyntaxError;
use super::grammar::is_name;
use super::lex::{Kind, Token};
use super::unexpected::Unexpected;
use faun_diagnostics::diagnostic::Advised;

/// What other languages call to write a line.
pub(crate) const PRINTERS: [&str; 5] = ["print", "println", "printf", "puts", "echo"];

pub(crate) const PRINT_A_LINE: &str = "print a line with the host: `host.println!(…)`";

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
            let help = if pair == "/*" {
                "start each line of the comment with `#`"
            } else {
                "start the comment with `#`"
            };
            begins.then(|| {
                SyntaxError::new(
                    self.span(at, at + 1),
                    format!("`{pair}` cannot start a comment"),
                )
                .help(help)
            })
        })
    }

    /// The unexpected token follows the keyword, which was read as a name.
    fn keyword(&self) -> Option<SyntaxError> {
        if self.at == self.line || self.kind(-1) != Some(Kind::Ident) {
            return None;
        }
        let word = self.text(-1);
        let help = if self.begins_line(-1) {
            self.declaration_keyword(word)
                .or_else(|| self.expression_keyword(word))
        } else {
            self.expression_keyword(word)
        }?;
        let kind = if word == "not" { "operator" } else { "keyword" };
        let error = SyntaxError::new(self.span(-1, -1), format!("unknown {kind} `{word}`"));
        Some(if matches!(word, "for" | "while") {
            error.note("there are no loops in Faun").help(help)
        } else {
            error.help(help)
        })
    }

    fn declaration_keyword(&self, word: &str) -> Option<String> {
        let name = self.text(0);
        let is_value = matches!(self.kind(0), Some(Kind::Ident | Kind::EffectIdent));
        let is_type = self.kind(0) == Some(Kind::TypeIdent);
        Some(match word {
            "def" | "fn" | "func" | "fun" | "function" if is_value => {
                format!("start with the function's name: `{name}(…) -> …`")
            }
            "let" | "const" | "var" | "val"
                if name == "mut" && self.kind(1) == Some(Kind::Ident) =>
            {
                format!("start with the name: `{} = …`", self.text(1))
            }
            "let" | "const" | "var" | "val"
                if is_value && matches!(self.kind(1), Some(Kind::Eq | Kind::Colon)) =>
            {
                format!("start with the name: `{name} = …`")
            }
            "let" | "const" if self.kind(0) == Some(Kind::LParen) => {
                "start with the pattern: `(a, b) = …`".to_owned()
            }
            "type" if is_type => {
                format!("start with the type's name: `{name} : …`, or `{name} = …` for an alias")
            }
            "data" | "enum" if is_type => {
                format!("start with the type's name: `{name} : [A, B]`")
            }
            "struct" | "class" | "record" if is_type => {
                format!("start with the type's name: `{name} : {{field: Type}}`")
            }
            "from" | "use" | "using" if is_value => {
                "import names from a module: `import module {a, b}`".to_owned()
            }
            "pub" | "public" if self.kind(0).is_some_and(is_name) => {
                "list what the module exports: `export {a, b}`".to_owned()
            }
            _ => return None,
        })
    }

    fn expression_keyword(&self, word: &str) -> Option<String> {
        if !self.begins_operand(0) {
            return None;
        }
        let open = self.opener().map(|open| self.tokens[open].kind);
        let in_list = matches!(open, Some(Kind::CallParen | Kind::LBracket | Kind::LBrace));
        Some(match word {
            "match" | "case" | "switch" if !in_list => {
                "match the value with `is`: `value is (pattern then result …)`".to_owned()
            }
            "not" if self.at > self.line + 1 && self.kind(-2) == Some(Kind::KwIs) => {
                "negate the whole test: `!(a is b)`".to_owned()
            }
            "not" => "write `!` before the value: `!a`".to_owned(),
            "lambda" if open == Some(Kind::CallParen) => {
                "write the parameters between bars: `|x| …`".to_owned()
            }
            "for" if !in_list => {
                "call a list's method: `xs.map(|x| …)` or `xs.fold(start, |total, x| …)`".to_owned()
            }
            "while" if !in_list => "write a function that calls itself".to_owned(),
            "elif" | "elsif" | "elseif" if self.begins_line(-1) => {
                "write `if`: conditions are tried in order".to_owned()
            }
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
            SyntaxError::new(
                word.span(),
                format!("unknown keyword `{}`", word.text(self.source)),
            )
            .note("there are no loops in Faun")
            .help("call a list's method, or write a function that calls itself")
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
        (is_after && next.kind == Kind::KwElse).then(|| {
            SyntaxError::new(self.span(0, 0), "this condition is after its value")
                .help("write the condition first: `if condition then a else b`")
        })
    }

    fn word_operator(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::Ident) || !self.follows_operand() {
            return None;
        }
        let word = self.text(0);
        let (kind, help) = match word {
            "and" if self.begins_operand(1) => ("operator", "write `&`: `a & b`"),
            "or" if self.begins_operand(1) => ("operator", "write `|`: `a | b`"),
            "elif" | "elsif" | "elseif" if self.expects("`else`") => {
                ("keyword", "write `if`: conditions are tried in order")
            }
            "for" if self.text(2) == "in" => ("keyword", "call a list's method: `xs.map(|x| …)`"),
            _ => return None,
        };
        Some(SyntaxError::new(self.span(0, 0), format!("unknown {kind} `{word}`")).help(help))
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
        (after_question && self.begins_operand(0) && has_colon()).then(|| {
            SyntaxError::new(self.span(-1, -1), "`?` cannot choose between two values")
                .help("write an `if`: `if condition then a else b`")
        })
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
        let help = match operator {
            "&&" => Some("write `&`: `a & b`".to_owned()),
            "||" if !matches!(self.kind(at - 1), Some(Kind::CallParen | Kind::Comma)) => {
                Some("write `|`: `a | b`".to_owned())
            }
            "//" => Some("divide with `/`, or start a comment with `#`".to_owned()),
            "**" => Some("call `pow`: `a.pow(b)`".to_owned()),
            "++" if self.begins_operand(at + 2) && !self.ends_line_after(at + 1) => {
                Some("join two lists or strings with `concat`: `a.concat(b)`".to_owned())
            }
            "++" => (self.kind(at - 1) == Some(Kind::Ident) && self.begins_line(at - 1))
                .then(|| format!("bind the name again: `{before} = {before} + 1`")),
            "<>" | "!==" => Some("compare with `!=`: `a != b`".to_owned()),
            "===" => Some("compare with `==`: `a == b`".to_owned()),
            "+=" | "-=" | "*=" | "/=" | "%=" => self.assignment(operator, at),
            "|>" => Some("pass the value as an argument: `f(a)`".to_owned()),
            ":=" => self
                .bare_tuple(self.at.checked_add_signed(at)?)
                .or_else(|| (self.kind(at - 1) == Some(Kind::Ident)).then(|| before.to_owned()))
                .map(|bound| format!("write `=`: `{bound} = …`")),
            "::" => self.double_colon(at),
            _ => return None,
        };
        let error = SyntaxError::new(
            self.span(at, at + 1),
            format!("unknown operator `{operator}`"),
        );
        Some(match help {
            Some(help) => error.help(help),
            None => error,
        })
    }

    /// `/=` is another language's `!=` where it does not begin by naming what
    /// it assigns.
    fn assignment(&self, operator: &str, at: isize) -> Option<String> {
        let name = self.text(at - 1);
        let names_first = self.kind(at - 1) == Some(Kind::Ident) && self.begins_line(at - 1);
        if names_first {
            let operator = operator.trim_end_matches('=');
            return Some(format!(
                "bind the name again: `{name} = {name} {operator} …`"
            ));
        }
        (operator == "/=").then(|| "compare with `!=`: `a != b`".to_owned())
    }

    fn double_colon(&self, at: isize) -> Option<String> {
        let (before, after) = (self.text(at - 1), self.text(at + 2));
        let begins_item = self.at.checked_add_signed(at - 1) == Some(self.line);
        if self.tokens[self.line].kind != Kind::KwImport && begins_item {
            return Some(format!("write one `:`: `{before} : …`"));
        }
        let joins_names = [at - 1, at + 2]
            .into_iter()
            .all(|side| self.kind(side).is_some_and(is_name));
        if joins_names && self.touches(at - 1) && self.touches(at + 1) {
            return Some(format!("write `.`: `{before}.{after}`"));
        }
        self.kind(at - 1)
            .is_some_and(Kind::ends_operand)
            .then(|| "write a list with its first elements: `[x, *rest]`".to_owned())
    }

    fn fat_arrow(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::FatArrow) {
            return None;
        }
        let error = SyntaxError::new(self.span(0, 0), "`=>` can only be in a type");
        Some(match self.fat_arrow_fix() {
            Some(help) => error.help(help),
            None => error,
        })
    }

    fn fat_arrow_fix(&self) -> Option<String> {
        let Some(open) = self.opener() else {
            return Some("write `->` before a function's body: `f(x) -> …`".to_owned());
        };
        match self.tokens[open].kind {
            Kind::CallParen => self.arrow_lambda(0),
            Kind::LParen if open > 0 && self.tokens[open - 1].kind == Kind::KwIs => {
                Some("write `then` before an arm's result: `pattern then …`".to_owned())
            }
            _ => None,
        }
    }

    /// Suggests a lambda for an argument written `x -> …` or `(x, y) -> …`,
    /// whose arrow is at `at`.
    fn arrow_lambda(&self, at: isize) -> Option<String> {
        let begins_argument =
            |before: Option<Kind>| matches!(before, Some(Kind::CallParen | Kind::Comma));
        if matches!(self.kind(at - 1), Some(Kind::Ident | Kind::Wild)) {
            let parameter = self.text(at - 1);
            return begins_argument(self.kind(at - 2))
                .then(|| format!("write a lambda between bars: `|{parameter}| …`"));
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
        (is_lambda && !parameters.contains(')'))
            .then(|| format!("write a lambda between bars: `|{parameters}| …`"))
    }

    /// The fix for a token that Faun has, but not here.
    pub(crate) fn likely_fix(&self) -> Option<String> {
        let kind = self.kind(0)?;
        let open = self.opener();
        self.import_fix(kind)
            .or_else(|| self.binding_fix(kind))
            .or_else(|| self.definition_fix(kind, open))
            .or_else(|| self.branch_fix(kind, open))
            .or_else(|| self.type_fix(kind))
            .or_else(|| self.value_fix(kind, open))
    }

    fn import_fix(&self, kind: Kind) -> Option<String> {
        let begins = self.at == self.line + 1;
        Some(match self.tokens[self.line].kind {
            Kind::KwImport if kind == Kind::LBrace && begins => {
                "write the module before the braces: `import module {a, b}`".to_owned()
            }
            Kind::KwImport if kind == Kind::LBrace && self.kind(-1) == Some(Kind::Dot) => {
                let module = self.tokens[self.line + 1]
                    .span()
                    .through(self.span(-2, -2))
                    .text(self.source);
                format!("write a space in place of the `.`: `import {module} {{…}}`")
            }
            Kind::KwImport if matches!(kind, Kind::LParen | Kind::CallParen) => {
                "write the names in braces: `import module {a, b}`".to_owned()
            }
            Kind::KwExport if begins && is_name(kind) => {
                "write the names in braces: `export {a, b}`".to_owned()
            }
            _ => return None,
        })
    }

    fn binding_fix(&self, kind: Kind) -> Option<String> {
        let has_type = match self.kind(-1) {
            Some(Kind::TypeIdent) => true,
            Some(Kind::Ident) => C_TYPES.contains(&self.text(-1)),
            _ => false,
        };
        match kind {
            Kind::Ident if has_type && self.begins_line(-1) && self.kind(1) == Some(Kind::Eq) => {
                Some(format!("remove the type: `{} = …`", self.text(0)))
            }
            Kind::Eq | Kind::Comma => self
                .bare_tuple(self.at)
                .map(|names| format!("write the names in parentheses: `{names} = …`")),
            _ => None,
        }
    }

    fn definition_fix(&self, kind: Kind, open: Option<usize>) -> Option<String> {
        let first = self.tokens[self.line];
        let name = first.text(self.source);
        let follows_name = self.at == self.line + 1 && self.expects("`=`");
        match kind {
            Kind::Colon
                if open == Some(self.line + 1)
                    && self.tokens[self.line + 1].kind == Kind::CallParen =>
            {
                Some(format!(
                    "write the types in a signature above the function: `{name} : (…) -> …`"
                ))
            }
            Kind::LBrace if self.expects("`->`") && self.expects("`=`") => {
                Some("write `->`, and the body in parentheses: `-> ( … )`".to_owned())
            }
            Kind::EqEq if follows_name => {
                Some(format!("define a value with one `=`: `{name} = …`"))
            }
            Kind::Ident | Kind::Wild if follows_name && first.kind != Kind::TypeIdent => {
                self.curried_parameters()
            }
            Kind::Arrow if self.expects("a new line") => self.curried_signature(),
            _ => None,
        }
    }

    fn branch_fix(&self, kind: Kind, open: Option<usize>) -> Option<String> {
        let is_match = open
            .and_then(|open| open.checked_sub(1))
            .is_some_and(|before| self.tokens[before].kind == Kind::KwIs);
        let help = match kind {
            Kind::LBrace | Kind::Colon if self.expects("`return`") => {
                "write `if a then b else c`, or return early with `if a return b`"
            }
            Kind::LBrace | Kind::Colon if self.expected == ["`then`"] => {
                "write `if a then b else c`"
            }
            Kind::Colon if is_match && self.expects("`then`") => {
                "write `then` before an arm's result: `pattern then …`"
            }
            Kind::Eq if self.expects("`then`") && !self.expects("`)`") => {
                "compare with `==`: `a == b`"
            }
            Kind::KwThen if self.expects("a new line") && self.follows_bare_is() => {
                "write the arms after `is` in parentheses: `value is (pattern then result …)`"
            }
            Kind::Comma if is_match && self.expects("a new line") => {
                "remove the comma, and write each arm on its own line"
            }
            _ => return None,
        };
        Some(help.to_owned())
    }

    fn type_fix(&self, kind: Kind) -> Option<String> {
        match kind {
            Kind::Lt if self.kind(-1) == Some(Kind::TypeIdent) && self.touches(-1) => {
                Some(format!(
                    "write a type's arguments in parentheses: `{}(…)`",
                    self.text(-1)
                ))
            }
            Kind::Bar
                if self.expects("`=>`")
                    || self.kind(-1) == Some(Kind::TypeIdent) && self.expects("`]`") =>
            {
                Some("write alternatives as a row of tags: `[A, B]`".to_owned())
            }
            _ => None,
        }
    }

    fn value_fix(&self, kind: Kind, open: Option<usize>) -> Option<String> {
        let open_kind = open.map(|open| self.tokens[open].kind);
        match kind {
            Kind::LBracket if self.follows_operand() && self.touches(-1) => {
                let is_name =
                    self.kind(-1) == Some(Kind::Ident) && self.kind(-2) != Some(Kind::Dot);
                let list = if is_name { self.text(-1) } else { "list" };
                Some(format!("call `get` to read an element: `{list}.get(…)`"))
            }
            Kind::Arrow if open_kind == Some(Kind::CallParen) => self.arrow_lambda(0),
            Kind::Bar if open_kind == Some(Kind::LBrace) => self.bar_in_braces(),
            Kind::Eq if open_kind == Some(Kind::LBrace) && self.kind(-1) == Some(Kind::Ident) => {
                Some(format!(
                    "write a field's value after `:`: `{}: …`",
                    self.text(-1)
                ))
            }
            Kind::Plus if !self.follows_operand() && self.begins_operand(1) => {
                Some("remove the `+`".to_owned())
            }
            Kind::Number | Kind::Decimal if self.kind(-1) == Some(Kind::Dot) => {
                Some("destructure a tuple with a pattern: `(first, _) = …`".to_owned())
            }
            Kind::Dot if self.kind(1) == Some(Kind::Dot) && self.expects("`*`") => {
                let copied = if open_kind == Some(Kind::LBrace) {
                    "{x: 1, *record}"
                } else {
                    "[x, *list]"
                };
                Some(format!("write `*` to copy the rest: `{copied}`"))
            }
            Kind::LParen => self.spaced_call(),
            _ => self.spaced_argument(),
        }
    }

    /// `{ |x| … }` and `{ record | field = … }`.
    fn bar_in_braces(&self) -> Option<String> {
        if self.kind(-1) == Some(Kind::LBrace) {
            return Some("write a lambda without braces: `|x| …`".to_owned());
        }
        let updates = self.kind(-2) == Some(Kind::LBrace) && self.kind(1) == Some(Kind::Ident);
        updates.then(|| {
            format!(
                "write the new fields, then the record: `{{{}: …, *{}}}`",
                self.text(1),
                self.text(-1)
            )
        })
    }

    /// Suggests `f(…)` for `f (`.
    fn spaced_call(&self) -> Option<String> {
        let follows_name = self.kind(-1).is_some_and(is_name) && !self.ends_line_after(-1);
        follows_name.then(|| {
            format!(
                "write the `(` straight after the name: `{}(…)`",
                self.text(-1)
            )
        })
    }

    /// Suggests `add(a, b) -> …` for `add a b = …`.
    fn curried_parameters(&self) -> Option<String> {
        let parameters: Vec<&str> = self.tokens[self.at..]
            .iter()
            .take_while(|token| matches!(token.kind, Kind::Ident | Kind::Wild))
            .map(|token| token.text(self.source))
            .collect();
        let after = self.tokens.get(self.at + parameters.len())?;
        matches!(after.kind, Kind::Eq | Kind::Arrow).then(|| {
            format!(
                "write the parameters in parentheses: `{}({}) -> …`",
                self.text(-1),
                parameters.join(", ")
            )
        })
    }

    /// Suggests `(a, b) -> c` for a signature written `a -> b -> c`.
    fn curried_signature(&self) -> Option<String> {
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
        let written = match names.split_last() {
            Some((result, parameters)) if alternate && self.at < self.line + 2 + types.len() => {
                format!("({}) -> {result}", parameters.join(", "))
            }
            _ => "(a, b) -> c".to_owned(),
        };
        Some(format!("write the parameters in parentheses: `{written}`"))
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
    fn spaced_argument(&self) -> Option<String> {
        if !matches!(self.kind(-1), Some(Kind::Ident | Kind::EffectIdent))
            || !self.expects("a new line")
        {
            return None;
        }
        let function = self.text(-1);
        let arguments = match self.kind(0)? {
            Kind::StrStart => self.whole_string()?.to_owned(),
            _ => self.names_to_line_end()?.join(", "),
        };
        if self.kind(0) == Some(Kind::StrStart) && self.touches(-1) {
            return (function == "f")
                .then(|| "remove the `f`, and write a value as `${…}`".to_owned());
        }
        let start = self.member_chain()?;
        // Between two members of a tuple, a comma is as likely missing.
        if self.expects("`,`") && !self.is_first_on_line(self.tokens[start]) {
            return None;
        }
        if start + 1 == self.at && PRINTERS.contains(&function) {
            return Some(PRINT_A_LINE.to_owned());
        }
        let function = self.tokens[start]
            .span()
            .through(self.span(-1, -1))
            .text(self.source);
        Some(format!(
            "write a call's arguments in parentheses: `{function}({arguments})`"
        ))
    }

    /// The names and numerals from the token to the end of its line, where
    /// nothing else is there.
    fn names_to_line_end(&self) -> Option<Vec<&str>> {
        let row = self.tokens[self.at..]
            .iter()
            .take_while(|token| token.kind != Kind::Eof && !self.is_first_on_line(**token));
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
