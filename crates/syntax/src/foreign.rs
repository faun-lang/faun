//! Recognises what is written as another language would write it.
//!
//! A suggestion is made only where the tokens leave no doubt what was meant,
//! since a wrong one costs the reader more than none.

use super::error::{Advised, SyntaxError};
use super::grammar::is_name;
use super::lex::Kind;
use super::unexpected::Unexpected;

impl Unexpected<'_> {
    /// Reports a keyword, operator or comment that Faun does not have.
    pub(crate) fn foreign(&self) -> Option<SyntaxError> {
        self.comment()
            .or_else(|| self.keyword())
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
            _ => return None,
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
            "++" => self
                .begins_operand(at + 2)
                .then(|| "join two lists or strings with `concat`: `a.concat(b)`".to_owned()),
            "<>" | "!==" => Some("compare with `!=`: `a != b`".to_owned()),
            "===" => Some("compare with `==`: `a == b`".to_owned()),
            "+=" | "-=" | "*=" | "/=" | "%=" => self.assignment(operator, at),
            "|>" => Some("pass the value as an argument: `f(a)`".to_owned()),
            ":=" => (self.kind(at - 1) == Some(Kind::Ident))
                .then(|| format!("write `=`: `{before} = …`")),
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
        if self.tokens[self.line].kind != Kind::KwImport && self.begins_line(at - 1) {
            return Some(format!("write one `:`: `{before} : …`"));
        }
        let joins_names = [at - 1, at + 2]
            .into_iter()
            .all(|side| self.kind(side).is_some_and(is_name));
        joins_names.then(|| format!("write `.`: `{before}.{after}`"))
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
            Kind::EqEq if follows_name => {
                Some(format!("define a value with one `=`: `{name} = …`"))
            }
            Kind::Ident | Kind::Wild if follows_name => self.curried_parameters(),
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
            Kind::Bar if !self.expects("an expression") && !self.expects("`=`") => {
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
            Kind::Eq if open_kind == Some(Kind::LBrace) && self.kind(-1) == Some(Kind::Ident) => {
                let is_body = open
                    .and_then(|open| open.checked_sub(1))
                    .is_some_and(|before| self.tokens[before].kind == Kind::Arrow);
                Some(if is_body {
                    "write a body of several lines in parentheses: `-> ( … )`".to_owned()
                } else {
                    format!("write a field's value after `:`: `{}: …`", self.text(-1))
                })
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

    /// Suggests `f(x, y)` for `f x y`, where `y` ends the line.
    fn spaced_argument(&self) -> Option<String> {
        let is_call = matches!(self.kind(-1), Some(Kind::Ident | Kind::EffectIdent))
            && self.kind(-2) != Some(Kind::Dot)
            && !self.expects("`,`")
            && self.expects("a new line");
        if !is_call {
            return None;
        }
        let row = self.tokens[self.at..]
            .iter()
            .take_while(|token| token.kind != Kind::Eof && !self.is_first_on_line(**token));
        let arguments = row
            .map(|token| {
                matches!(token.kind, Kind::Ident | Kind::Number).then(|| token.text(self.source))
            })
            .collect::<Option<Vec<_>>>()?;
        (!arguments.is_empty()).then(|| {
            format!(
                "write a call's arguments in parentheses: `{}({})`",
                self.text(-1),
                arguments.join(", ")
            )
        })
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
