//! Recognizes other languages' habits at a token that Faun has, but not there.

use super::ast::Span;
use super::error::SyntaxError;
use super::foreign::{C_TYPES, PRINTERS};
use super::lex::Kind;
use super::nearby::is_short;
use super::unexpected::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::foreign::{self, ArmComma, Chosen, Index};
use faun_diagnostics::syntax::{conditions, definitions, literals};

/// What a help names the members of a tuple that has no names for them.
const MEMBERS: [&str; 3] = ["first", "second", "third"];

impl Unexpected<'_> {
    /// A mistake at a token that Faun has, but not here.
    pub(crate) fn likely_mistake(&self) -> Option<SyntaxError> {
        let kind = self.kind(0)?;
        let open = self.opener();
        if let Some(error) = self.string_mistake(kind) {
            return Some(error);
        }
        if let Some(error) = self.unnamed_import().or_else(|| self.binding_after_where()) {
            return Some(error);
        }
        if let Some(error) = self.variable_with_arguments(kind) {
            return Some(error);
        }
        self.import_mistake(kind)
            .or_else(|| self.binding_mistake(kind))
            .or_else(|| self.definition_mistake(kind, open))
            .or_else(|| self.type_mistake(kind))
            .map(|message| SyntaxError::new(self.span(0, 0), message))
            .or_else(|| self.branch_mistake(kind, open))
            .or_else(|| self.value_mistake(kind, open))
    }

    /// `f"text"`, `import "module"` or code against a string's closing quote.
    fn string_mistake(&self, kind: Kind) -> Option<SyntaxError> {
        if self.touches(-1) && self.kind(-1) == Some(Kind::StrEnd) {
            let is_code = kind.is_name() || matches!(kind, Kind::Number | Kind::StrStart);
            return is_code.then(|| {
                self.unclosed_above().unwrap_or_else(|| {
                    SyntaxError::new(
                        self.span(-1, -1),
                        literals::quote_ends_string(self.string_has_open_brace()),
                    )
                })
            });
        }
        if kind != Kind::StrStart {
            return None;
        }
        let string = self
            .closing_of(self.at)
            .and_then(|close| self.code(self.at, close));
        if self.kind(-1) == Some(Kind::Ident) && self.text(-1) == "f" && self.touches(-1) {
            let written = string.and_then(with_interpolations);
            return Some(SyntaxError::new(
                self.span(-1, -1),
                foreign::string_with_prefix(written.as_deref()),
            ));
        }
        if self.at == self.line + 1 && self.tokens[self.line].kind == Kind::KwImport {
            let end = self.closing_of(self.at).unwrap_or(self.at);
            return Some(SyntaxError::new(
                self.tokens[self.at].span().through(self.tokens[end].span()),
                foreign::import_of_string(string.and_then(module_of_path).as_deref()),
            ));
        }
        None
    }

    /// The quote that begins a string of several rows whose closing quote has
    /// code against it: the string was most likely meant to end on its first
    /// row.
    fn unclosed_above(&self) -> Option<SyntaxError> {
        let end = self.at.checked_sub(1)?;
        let start = self.opening_of(end)?;
        let string = self.span_of(start, end)?.text(self.source);
        string
            .contains('\n')
            .then(|| SyntaxError::new(self.tokens[start].span(), literals::unclosed_string()))
    }

    /// Whether the string before the token ends inside a `{` of its text.
    fn string_has_open_brace(&self) -> bool {
        let text = self
            .at
            .checked_sub(1)
            .and_then(|end| Some((self.opening_of(end)?, end)))
            .map_or("", |(start, end)| {
                self.tokens[start]
                    .span()
                    .through(self.tokens[end].span())
                    .text(self.source)
            });
        text.rfind('{') > text.rfind('}')
    }

    fn import_mistake(&self, kind: Kind) -> Option<Message> {
        let begins = self.at == self.line + 1;
        let names = |open: usize| {
            let close = self.closing_of(open)?;
            self.names_from(open + 1, close)
        };
        let module = |last: usize| self.code(self.line + 1, last).unwrap_or("module");
        Some(match self.tokens[self.line].kind {
            Kind::KwImport if kind == Kind::LBrace && begins => {
                let from = self.closing_of(self.at).map_or(self.at, |close| close + 1);
                let module = (self.text_at(from) == "from")
                    .then(|| self.rest_of_row(from + 1))
                    .flatten()
                    .and_then(module_of_path);
                foreign::import_without_module(module.as_deref(), names(self.at).as_deref())
            }
            Kind::KwImport if kind == Kind::LBrace && self.kind(-1) == Some(Kind::Dot) => {
                foreign::import_with_dot(module(self.at - 2), names(self.at).as_deref())
            }
            Kind::KwImport if matches!(kind, Kind::LParen | Kind::CallParen) => {
                foreign::import_in_parentheses(module(self.at - 1), names(self.at).as_deref())
            }
            Kind::KwImport if kind == Kind::Ident && self.text(0) == "as" => {
                let alias = self
                    .kind(1)
                    .is_some_and(Kind::is_name)
                    .then(|| self.text(1))?;
                match self.opener() {
                    Some(_) => foreign::imported_name_with_as(self.text(-1), alias),
                    None => foreign::import_with_as(module(self.at - 1)),
                }
            }
            Kind::KwExport if begins && kind.is_name() => {
                let names = self.names_from(self.at, self.row_end(self.at));
                match names {
                    Some(names) => foreign::export_without_braces(Some(&names)),
                    None => foreign::export_of_definition(self.declared_name(self.at)?),
                }
            }
            _ => return None,
        })
    }

    fn binding_mistake(&self, kind: Kind) -> Option<Message> {
        let has_type = match self.kind(-1) {
            Some(Kind::TypeIdent) => true,
            Some(Kind::Ident) => C_TYPES.contains(&self.text(-1)),
            _ => false,
        };
        // `Maybe a = Just a | Nothing`
        let is_type = self.kind(-1) == Some(Kind::TypeIdent)
            && self.at == self.line + 1
            && self.kind(2) == Some(Kind::TypeIdent)
            && matches!(
                self.kind(3),
                Some(Kind::Bar | Kind::Ident | Kind::TypeIdent)
            );
        if kind == Kind::Ident && is_type && self.kind(1) == Some(Kind::Eq) {
            return Some(foreign::type_arguments_without_parentheses(
                self.text(-1),
                Some(&format!("{}({})", self.text(-1), self.text(0))),
            ));
        }
        match kind {
            Kind::Ident if has_type && self.begins_line(-1) && self.kind(1) == Some(Kind::Eq) => {
                Some(foreign::type_before_name(
                    self.text(-1),
                    self.text(0),
                    self.value_after(self.at + 1).as_deref(),
                ))
            }
            Kind::Eq | Kind::Comma => self.bare_tuple(self.at).map(|grouped| {
                let equals =
                    (self.at..self.row_end(self.at)).find(|&at| self.kind_at(at) == Kind::Eq);
                let value = equals.and_then(|equals| self.grouped_value(equals));
                foreign::names_without_parentheses(&grouped, value.as_deref())
            }),
            _ => None,
        }
    }

    /// `(1, 2)` for `1, 2` after the `=` at `equals`.
    fn grouped_value(&self, equals: usize) -> Option<String> {
        if let Some(value) = self.value_after(equals) {
            return Some(value);
        }
        let end = self.row_end(equals);
        let last = end.checked_sub(1)?;
        let end = if self.kind_at(last) == Kind::RParen && self.opening_of(last)? < equals {
            last
        } else {
            end
        };
        let values = self.split(equals + 1, end, Kind::Comma);
        let are_values = values.iter().all(|&(first, end)| {
            self.expression_end(first)
                .is_some_and(|last| last + 1 == end)
        });
        let written = self.code(equals + 1, end.checked_sub(1)?)?;
        (are_values && values.len() > 1).then(|| format!("({written})"))
    }

    fn definition_mistake(&self, kind: Kind, open: Option<usize>) -> Option<Message> {
        let first = self.tokens[self.line];
        let name = first.text(self.source);
        let follows_name = self.at == self.line + 1 && self.expects("`=`");
        match kind {
            Kind::Colon => self.typed_name(open?),
            Kind::LBrace if self.expects("`->`") && self.expects("`=`") => {
                let head = self.at.checked_sub(1);
                let head = head.and_then(|last| self.code(self.line, last));
                Some(foreign::function_in_braces(head.unwrap_or(name)))
            }
            Kind::Bar | Kind::Ident | Kind::KwWhere if self.expects("`->`") => self
                .guard()
                .or_else(|| self.curried_after(first.kind, follows_name)),
            Kind::EqEq if follows_name => Some(foreign::definition_with_two_equals(
                name,
                self.value_after(self.at).as_deref(),
            )),
            Kind::Ident | Kind::Wild => self.curried_after(first.kind, follows_name),
            Kind::LParen | Kind::LBrace
                if open.is_none()
                    && first.kind == Kind::TypeIdent
                    && (self.expects("a new line") || self.expects("`(`")) =>
            {
                let is_after_dot = self.kind(-1) == Some(Kind::Dot);
                let found = if is_after_dot { -1 } else { 0 };
                let found = self.span(found, 0).text(self.source);
                Some(foreign::method_block_with_mark(found))
            }
            Kind::Arrow | Kind::Comma if self.expects("a new line") && open.is_none() => {
                self.ungrouped_signature()
            }
            _ => None,
        }
    }

    fn curried_after(&self, first: Kind, follows_name: bool) -> Option<Message> {
        (follows_name && first != Kind::TypeIdent)
            .then(|| self.curried_parameters())
            .flatten()
    }

    /// `List(Nat)` for `xs: List<Nat>`.
    fn typed_parameter(&self, first: usize, end: usize) -> Option<String> {
        if self.kind_at(first) != Kind::Ident || self.kind_at(first + 1) != Kind::Colon {
            return None;
        }
        let written = self.code(first + 2, end.checked_sub(1)?)?;
        if C_TYPES.contains(&written) {
            return None;
        }
        Some(if written.contains("->") {
            written.to_owned()
        } else {
            written.replace('<', "(").replace('>', ")")
        })
    }

    /// `a: A` in the head of a function, or in its signature, whose bracket is
    /// at `open`.
    fn typed_name(&self, open: usize) -> Option<Message> {
        let name = self.text_at(self.line);
        let first = self.line + 1;
        if open == first && self.kind_at(first) == Kind::CallParen {
            let signature = self
                .written_signature()
                .unwrap_or_else(|| format!("{name} : (…) -> …"));
            return Some(foreign::parameter_with_type(self.text(-1), &signature));
        }
        let is_signature = matches!(self.kind_at(self.line), Kind::Ident | Kind::EffectIdent)
            && self.kind_at(first) == Kind::Colon
            && self.kind_at(open) == Kind::LParen;
        (is_signature && open == first + 1 && self.kind(-1) == Some(Kind::Ident))
            .then(|| self.named_types(open))
    }

    /// `f : (a: A, b: B) -> C`, whose `(` is at `open`.
    fn named_types(&self, open: usize) -> Message {
        let arrow = self
            .closing_of(open)
            .map(|close| close + 1)
            .filter(|&at| matches!(self.kind_at(at), Kind::Arrow | Kind::FatArrow));
        let result = arrow.and_then(|arrow| self.rest_of_row(arrow + 1));
        let types = || {
            let parameters = self.typed_parameters(open)?;
            Some(format!("{parameters} {} {}", self.text_at(arrow?), result?))
        };
        definitions::signature_with_parameters(self.text_at(self.line), types().as_deref(), result)
    }

    /// `(A, B)` for `(a: A, b: B)`, which begins at `open`.
    fn typed_parameters(&self, open: usize) -> Option<String> {
        let types = self
            .split(open + 1, self.closing_of(open)?, Kind::Comma)
            .into_iter()
            .filter(|&(first, end)| first < end)
            .map(|(first, end)| self.typed_parameter(first, end))
            .collect::<Option<Vec<_>>>()?;
        Some(match &types[..] {
            [only] if !only.contains("->") => only.clone(),
            _ => format!("({})", types.join(", ")),
        })
    }

    /// `f : (A, B) -> C` for `f(a: A, b: B) -> C {`, or with `…` for a result
    /// that is not written.
    fn written_signature(&self) -> Option<String> {
        let open = self.line + 1;
        let close = self.closing_of(open)?;
        let grouped = self.typed_parameters(open)?;
        let row_end = self.row_end(close);
        let is_result = matches!(self.kind_at(close + 1), Kind::Arrow | Kind::Colon)
            && self.kind_at(close + 2) == Kind::TypeIdent;
        let result = is_result
            .then(|| self.operand_end(close + 2))
            .flatten()
            .filter(|&last| {
                last + 1 == row_end || matches!(self.kind_at(last + 1), Kind::LBrace | Kind::Eq)
            })
            .and_then(|last| self.code(close + 2, last));
        let written = format!(
            "{} : {grouped} -> {}",
            self.text_at(self.line),
            result.unwrap_or("…")
        );
        is_short(&written).then_some(written)
    }

    fn branch_mistake(&self, kind: Kind, open: Option<usize>) -> Option<SyntaxError> {
        let is_match = open
            .and_then(|open| open.checked_sub(1))
            .is_some_and(|before| self.kind_at(before) == Kind::KwIs);
        let here = |message| SyntaxError::new(self.span(0, 0), message);
        Some(match kind {
            Kind::LBrace | Kind::Colon
                if self.expects("`return`") || self.expected == ["`then`"] =>
            {
                let chosen = self.chosen(self.expects("`return`"));
                here(foreign::condition_without_then(
                    self.text(0),
                    chosen.shown(),
                ))
            }
            Kind::Colon if is_match && self.expects("`then`") => self.arm_without_then(),
            _ if self.expects("`then`")
                && !is_match
                && self.follows_operand()
                && self.begins_operand(0)
                && self.keyword_if().is_some()
                && !self.expression_like(self.at, Kind::KwThen) =>
            {
                here(self.condition_before_value())
            }
            Kind::KwElse
                if self.kind(1) == Some(Kind::KwReturn)
                    && open.is_none()
                    && self.expects("a new line") =>
            {
                here(conditions::early_return_outside_block())
            }
            Kind::Eq if self.expects("`then`") && !self.expects("`)`") => {
                here(self.condition_with_equals()?)
            }
            Kind::KwThen if self.expects("a new line") => here(self.arms_without_parentheses()?),
            Kind::Comma if is_match && self.expects("a new line") => here(self.arm_with_comma()),
            _ => return None,
        })
    }

    fn arm_with_comma(&self) -> Message {
        foreign::arm_with_comma(if self.ends_line_after(0) {
            ArmComma::EndsLine
        } else {
            ArmComma::BeforeArm
        })
    }

    /// `if a b`, whose `b` is the token.
    fn condition_before_value(&self) -> Message {
        let written = || {
            let condition = self.condition_before()?;
            let written = format!("if {condition} then {}", self.rest_of_row(self.at)?);
            is_short(&written).then_some(written)
        };
        foreign::condition_before_value(written().as_deref())
    }

    /// `if a = b` or `if Ok(a) = b`, whose `=` is the token.
    fn condition_with_equals(&self) -> Option<Message> {
        let left = self.operand_before(self.at);
        let sides = left.zip(self.operand_from(self.at + 1));
        let first = self.expression_start(self.at.checked_sub(1)?)?;
        let is_pattern =
            self.kind_at(first) == Kind::TypeIdent && self.kind_at(first + 1) == Kind::CallParen;
        Some(if is_pattern {
            let tested = sides.map(|(pattern, value)| format!("{value} is {pattern}"));
            foreign::condition_with_pattern(tested.as_deref())
        } else {
            let compared = sides.map(|(left, right)| format!("{left} == {right}"));
            foreign::condition_with_equals(compared.as_deref())
        })
    }

    /// `x is A then b`, whose `then` is the token.
    fn arms_without_parentheses(&self) -> Option<Message> {
        let is = self.bare_is()?;
        let value = self
            .expression_start(is.checked_sub(1)?)
            .and_then(|first| self.code(first, is - 1));
        Some(foreign::arms_without_parentheses(value))
    }

    /// The condition of an `if` that ends before the token.
    fn condition_before(&self) -> Option<String> {
        let last = self.at.checked_sub(1)?;
        let first = self.expression_start(last)?;
        (self.kind_at(first.checked_sub(1)?) == Kind::KwIf)
            .then(|| self.translated(first, last))
            .flatten()
    }

    /// What a condition before the token, a `{` or a `:`, chooses.
    /// `can_return` where the `if` begins a block's line.
    fn chosen(&self, can_return: bool) -> WrittenChoice {
        let is_braced = self.kind(0) == Some(Kind::LBrace);
        let returns = self.kind(1) == Some(Kind::KwReturn);
        let close = if is_braced {
            self.closing_of(self.at)
        } else {
            Some(self.row_end(self.at))
        };
        if returns {
            let written = || {
                let result = if is_braced {
                    self.value_between(self.at + 1, close?)?
                } else {
                    let first = self.at + 2;
                    self.translated(first, self.expression_end(first)?)?
                };
                Some(format!("if {} return {result}", self.condition_before()?))
            };
            return WrittenChoice::Return(written());
        }
        let written = || {
            let close = close?;
            if !is_braced || self.kind_at(close + 1) != Kind::KwElse {
                return None;
            }
            let value = self.value_between(self.at, close)?;
            let open = close + 2;
            if self.kind_at(open) != Kind::LBrace {
                return None;
            }
            let otherwise = self.value_between(open, self.closing_of(open)?)?;
            let written = format!(
                "if {} then {value} else {otherwise}",
                self.condition_before()?
            );
            is_short(&written).then_some(written)
        };
        match written() {
            None if can_return => WrittenChoice::Either,
            written => WrittenChoice::Value(written),
        }
    }

    fn type_mistake(&self, kind: Kind) -> Option<Message> {
        let follows_type = self.kind(-1) == Some(Kind::TypeIdent);
        let in_type = self.expects("`=>`") || self.expects("`]`") && self.follows_colon();
        match kind {
            Kind::Amp | Kind::Star if self.expects("a type") => {
                Some(foreign::type_with_sign(self.text(0)))
            }
            Kind::RParen if self.expects("a type") && self.kind(-1) == Some(Kind::LParen) => {
                if matches!(self.kind(1), Some(Kind::Arrow | Kind::FatArrow)) {
                    let result = self.rest_of_row(self.at + 2);
                    return Some(foreign::function_type_without_parameters(result));
                }
                Some(foreign::empty_parentheses_as_type())
            }
            Kind::Lt if follows_type && self.touches(-1) => {
                Some(foreign::type_arguments_without_parentheses(
                    self.text(-1),
                    self.angled_type().as_deref(),
                ))
            }
            Kind::LBracket if follows_type && self.touches(-1) && in_type => {
                let arguments = self
                    .inside(self.at)
                    .map(|arguments| format!("{}({arguments})", self.text(-1)));
                Some(foreign::type_arguments_without_parentheses(
                    self.text(-1),
                    arguments.as_deref(),
                ))
            }
            Kind::TypeIdent | Kind::Ident
                if follows_type && in_type && !self.is_first_on_line(self.tokens[self.at]) =>
            {
                self.spaced_type_arguments()
            }
            Kind::Bar if self.expects("`=>`") || follows_type && self.expects("`]`") => {
                Some(foreign::alternatives_with_bars(self.tag_row().as_deref()))
            }
            _ => None,
        }
    }

    /// `Map Str Nat`, whose `Str` is the token.
    fn spaced_type_arguments(&self) -> Option<Message> {
        let end = (self.at..self.row_end(self.at))
            .take_while(|&at| matches!(self.kind_at(at), Kind::TypeIdent | Kind::Ident))
            .last()?;
        // `(A B(c))` more likely has two types than one of the other.
        if self.kind_at(end + 1) == Kind::CallParen {
            return None;
        }
        let arguments: Vec<&str> = (self.at..=end).map(|at| self.text_at(at)).collect();
        let written = format!("{}({})", self.text(-1), arguments.join(", "));
        Some(foreign::type_arguments_without_parentheses(
            self.text(-1),
            is_short(&written).then_some(&written),
        ))
    }

    /// `list(Nat)`, whose bracket is the token.
    fn variable_with_arguments(&self, kind: Kind) -> Option<SyntaxError> {
        let in_type = self.expects("`=>`") && self.kind(-1) == Some(Kind::Ident);
        if kind != Kind::CallParen || !in_type {
            return None;
        }
        let name = self.text(-1);
        let mut capitalized = name.to_owned();
        capitalized.get_mut(..1)?.make_ascii_uppercase();
        if let Some(arguments) = self.inside(self.at) {
            capitalized = format!("{capitalized}({arguments})");
        }
        Some(SyntaxError::new(
            self.span(-1, -1),
            foreign::variable_with_arguments(name, &capitalized),
        ))
    }

    /// Whether the token is in a signature or a type's declaration rather than
    /// in a value.
    fn follows_colon(&self) -> bool {
        (self.line..self.at)
            .find(|&at| matches!(self.kind_at(at), Kind::Colon | Kind::Eq | Kind::Arrow))
            .is_some_and(|at| self.kind_at(at) == Kind::Colon)
    }

    /// `List(Nat)` for `List<Nat>`, whose `<` is the token.
    fn angled_type(&self) -> Option<String> {
        let mut depth = 0_usize;
        let mut written = self.text(-1).to_owned();
        for at in self.at..self.row_end(self.at) {
            let text = self.text_at(at);
            if self.kind_at(at) != Kind::Comma && self.kind_at(at - 1) == Kind::Comma {
                written.push(' ');
            }
            match self.kind_at(at) {
                Kind::Lt => {
                    depth += 1;
                    written.push('(');
                }
                kind @ (Kind::Gt | Kind::Shr) => {
                    let closed = 1 + usize::from(kind == Kind::Shr);
                    depth = depth.checked_sub(closed)?;
                    written.push_str(&")".repeat(closed));
                }
                Kind::TypeIdent | Kind::Ident | Kind::Comma => written.push_str(text),
                _ => return None,
            }
            if depth == 0 {
                return is_short(&written).then_some(written);
            }
        }
        None
    }

    /// `[A, B]` for `A | B` around the token, or for `[A | B]`.
    fn tag_row(&self) -> Option<String> {
        let is_part = |at: usize| {
            matches!(self.kind_at(at), Kind::Bar | Kind::TypeIdent)
                || self.kind_at(at) == Kind::RParen
        };
        let mut first = self.at.checked_sub(1)?;
        while is_part(first) {
            if self.kind_at(first) == Kind::RParen {
                first = self.opening_of(first)?;
            }
            first = first.checked_sub(1).filter(|&at| at >= self.line)?;
        }
        let first = first + 1;
        let mut end = self.at;
        let row_end = self.row_end(self.at);
        while end < row_end {
            end = match self.kind_at(end) {
                Kind::Bar | Kind::TypeIdent => end + 1,
                Kind::CallParen => self.closing_of(end)? + 1,
                _ => break,
            };
        }
        let tags = self
            .split(first, end, Kind::Bar)
            .into_iter()
            .map(|(first, end)| (first < end).then(|| self.tag(first, end)).flatten())
            .collect::<Option<Vec<_>>>()?
            .join(", ");
        is_short(&tags).then(|| format!("[{tags}]"))
    }

    fn value_mistake(&self, kind: Kind, open: Option<usize>) -> Option<SyntaxError> {
        let open_kind = open.map(|open| self.tokens[open].kind);
        let here = |message| SyntaxError::new(self.span(0, 0), message);
        if open_kind == Some(Kind::LBrace)
            && let Some(error) = self.record_mistake(kind, open?)
        {
            return Some(error);
        }
        match kind {
            Kind::LBracket if self.follows_operand() && self.touches(-1) => {
                Some(self.index_in_brackets())
            }
            Kind::Arrow if open_kind == Some(Kind::CallParen) => self.arrow_lambda(),
            Kind::Eq
                if open_kind == Some(Kind::CallParen)
                    && self.name_bound_in_lambda(self.at).is_some() =>
            {
                self.binding_in_lambda().map(here)
            }
            Kind::Eq | Kind::Colon if open_kind == Some(Kind::CallParen) => {
                self.named_argument(open?)
            }
            Kind::Plus | Kind::Amp if !self.follows_operand() && self.begins_operand(1) => {
                Some(here(self.sign_without_value()))
            }
            // In a block the record is a line of its own, which the types report.
            Kind::LBrace
                if self.kind(-1) == Some(Kind::TypeIdent) && open_kind != Some(Kind::LParen) =>
            {
                Some(self.tag_with_record())
            }
            Kind::LBrace => self.braced_lambda(),
            Kind::Number | Kind::Decimal if self.kind(-1) == Some(Kind::Dot) => {
                self.tuple_position()
            }
            Kind::Dot if self.kind(1) == Some(Kind::Dot) && self.expects("`*`") => {
                self.copy_with_dots(open?)
            }
            Kind::LParen => self.spaced_call().map(here),
            _ => self.python_lambda().or_else(|| self.spaced_argument()),
        }
    }

    /// `&x` or `&mut x`, whose sign is the token.
    fn sign_without_value(&self) -> Message {
        let operand = self.at + 1 + usize::from(self.text(1) == "mut");
        foreign::sign_without_value(self.text(0), self.operand_from(operand))
    }

    /// `Circle {r: 1}`, whose `{` is the token.
    fn tag_with_record(&self) -> SyntaxError {
        let tag = self.text(-1);
        let record = self
            .closing_of(self.at)
            .and_then(|close| self.code(self.at, close))
            .unwrap_or("{…}");
        SyntaxError::new(
            self.span(-1, -1),
            foreign::call_without_parentheses(&format!("{tag}({record})")),
        )
    }

    fn record_mistake(&self, kind: Kind, open: usize) -> Option<SyntaxError> {
        let here = |message| SyntaxError::new(self.span(0, 0), message);
        match kind {
            Kind::Bar => self.bar_in_braces().map(here),
            Kind::Ident if self.text(0) == "with" => self.bar_in_braces().map(here),
            Kind::Ident if self.kind(-1) == Some(Kind::Comma) => self.field_after_copy(open),
            Kind::Eq if self.kind(-1) == Some(Kind::Ident) => Some(here(self.field_with_equals())),
            Kind::StrStart | Kind::Number | Kind::Char if self.is_key() => {
                self.record_with_keys(open)
            }
            _ => None,
        }
    }

    fn field_with_equals(&self) -> Message {
        let value = self
            .expression_end(self.at + 1)
            .and_then(|last| self.translated(self.at + 1, last));
        foreign::field_with_equals(self.text(-1), value.as_deref())
    }

    /// `|x| total = total + x`. A name that its own value does not read is
    /// bound in the lambda, not changed.
    fn binding_in_lambda(&self) -> Option<Message> {
        let name = self.name_bound_in_lambda(self.at)?;
        let last = self.expression_end(self.at + 1)?;
        let value = self.translated(self.at + 1, last)?;
        let reads_itself = (self.at + 1..=last)
            .any(|at| self.kind_at(at) == Kind::Ident && self.text_at(at) == name);
        reads_itself.then(|| self.lambda_changes(name, self.at, &value))
    }

    /// `f(name: a)` or `f(name = a)`, whose bracket is at `open`.
    fn named_argument(&self, open: usize) -> Option<SyntaxError> {
        let name = self.at.checked_sub(1)?;
        let is_argument = self.kind_at(name) == Kind::Ident && self.begins_argument(name);
        // A clause's parameters, a signature or a type's definition.
        let is_declared = open == self.line + 1
            || self.tokens[self.line].kind == Kind::TypeIdent
            || self.kind_at(self.line + 1) == Kind::Colon;
        if !is_argument || is_declared {
            return None;
        }
        let called = open.checked_sub(1)?;
        if self.kind_at(called) == Kind::TypeIdent && self.takes_record(self.text_at(called)) {
            let call = self.inside(open).map(|fields| {
                let fields = fields.replace(" = ", ": ");
                format!("{}({{{fields}}})", self.text_at(called))
            });
            return Some(SyntaxError::new(
                self.span(-1, 0),
                foreign::named_field_of_tag(self.text(-1), call.as_deref()),
            ));
        }
        let written = || {
            let close = self.closing_of(open)?;
            let values = self
                .split(open + 1, close, Kind::Comma)
                .into_iter()
                .filter(|&(first, end)| first < end)
                .map(|(first, end)| {
                    let is_named = self.kind_at(first) == Kind::Ident
                        && matches!(self.kind_at(first + 1), Kind::Eq | Kind::Colon);
                    self.code(first + 2 * usize::from(is_named), end - 1)
                })
                .collect::<Option<Vec<_>>>()?
                .join(", ");
            let called = self.code(self.operand_start(open.checked_sub(1)?)?, open - 1)?;
            let written = format!("{called}({values})");
            is_short(&written).then_some(written)
        };
        Some(SyntaxError::new(
            self.span(-1, 0),
            foreign::named_argument(self.text(-1), written().as_deref()),
        ))
    }

    /// Whether the file writes `Tag({…` somewhere, as its type does.
    fn takes_record(&self, tag: &str) -> bool {
        self.tokens.windows(3).any(|written| {
            written[0].text(self.source) == tag
                && written[1].kind == Kind::CallParen
                && written[2].kind == Kind::LBrace
        })
    }

    fn is_key(&self) -> bool {
        self.expects("a name")
            && self
                .key_end()
                .is_some_and(|end| self.kind_at(end + 1) == Kind::Colon)
    }

    /// The last token of the key that begins at the token.
    fn key_end(&self) -> Option<usize> {
        match self.kind(0)? {
            Kind::StrStart => self.closing_of(self.at),
            _ => Some(self.at),
        }
    }

    /// `{"a": 1}`, whose brace is at `open`.
    fn record_with_keys(&self, open: usize) -> Option<SyntaxError> {
        let entries = || {
            let close = self.closing_of(open)?;
            let entries = self
                .split(open + 1, close, Kind::Comma)
                .into_iter()
                .filter(|&(first, end)| first < end)
                .map(|(first, end)| {
                    let colon = (first..end).find(|&at| self.kind_at(at) == Kind::Colon)?;
                    Some((
                        self.code(first, colon.checked_sub(1)?)?,
                        self.value_between(colon, end)?,
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(entries)
        };
        let entries = entries();
        let pairs = entries.as_ref().map(|entries| {
            let pairs = entries
                .iter()
                .map(|(key, value)| format!("({key}, {value})"));
            pairs.collect::<Vec<_>>().join(", ")
        });
        let fields = entries.as_ref().and_then(|entries| {
            let fields = entries
                .iter()
                .map(|(key, value)| Some(format!("{}: {value}", field_name(key)?)));
            Some(fields.collect::<Option<Vec<_>>>()?.join(", "))
        });
        let shown = |code: &Option<String>| code.clone().filter(|code| is_short(code));
        let key = self.key_end()?;
        Some(SyntaxError::new(
            self.tokens[self.at].span().through(self.tokens[key].span()),
            foreign::record_with_keys(
                self.code(self.at, key)?,
                shown(&pairs).as_deref(),
                shown(&fields).as_deref(),
            ),
        ))
    }

    /// `xs[0]`, `xs[-1]`, `xs[1:3]` or `value["key"]`, and each as what a line
    /// changes, whose `[` is the token.
    fn index_in_brackets(&self) -> SyntaxError {
        let last = self.at.checked_sub(1);
        let start = last
            .and_then(|last| self.operand_start(last))
            .unwrap_or(self.at);
        let value = last.and_then(|last| self.list_from(start, last));
        let value = value.as_deref();
        if self.kind(1) == Some(Kind::Nested) {
            return self.key_in_interpolation(value);
        }
        let Some(close) = self.closing_of(self.at) else {
            return SyntaxError::new(
                self.span(0, 0),
                foreign::index_in_brackets(None, value, Index::Unknown),
            );
        };
        let inside = self.inside(self.at);
        let new = self.value_bound_to(start, close);
        let is_key = matches!(self.kind(1), Some(Kind::StrStart | Kind::Char));
        let slice = self.slice(close);
        let index = match (inside.as_deref(), new.as_deref()) {
            _ if slice.is_some() => slice.as_ref().map_or(Index::Unknown, Slice::shown),
            (None, _) => Index::Unknown,
            (Some(key), Some(new)) if is_key => Index::AssignedKey { key, new },
            (Some(index), Some(new)) => Index::Assigned { index, new },
            (Some(key), None) if is_key => Index::Key {
                key,
                field: field_name(key),
            },
            (Some("-1"), None) => Index::Last,
            (Some(index), None) => Index::Position(index),
        };
        SyntaxError::new(
            self.tokens[self.at]
                .span()
                .through(self.tokens[close].span()),
            foreign::index_in_brackets(self.code(start, close), value, index),
        )
    }

    /// The value from `start` to `last`, or the bytes of a string, which has
    /// no positions of its own.
    fn list_from(&self, start: usize, last: usize) -> Option<String> {
        let value = self.code(start, last)?;
        Some(if self.kind_at(start) == Kind::StrStart {
            format!("{value}.to_utf8()")
        } else {
            value.to_owned()
        })
    }

    /// `1` in a line `xs[0] = 1`, where `xs[0]` is from `start` to `close`.
    fn value_bound_to(&self, start: usize, close: usize) -> Option<String> {
        let is_bound = self.kind_at(close + 1) == Kind::Eq
            && start + 1 == self.at
            && self.is_first_on_line(self.tokens[start]);
        is_bound.then(|| {
            self.value_after(close + 1)
                .unwrap_or_else(|| "…".to_owned())
        })
    }

    /// `"${value["key"]}"`: a string's `${…}` ends at its first quote, so the
    /// key is read from the text.
    fn key_in_interpolation(&self, value: Option<&str>) -> SyntaxError {
        let key = self.interpolated_key();
        let written = value
            .zip(key)
            .map(|(value, key)| format!("{value}[\"{key}\"]"));
        let field = key.filter(|key| is_field_name(key));
        SyntaxError::new(
            self.span(0, 0),
            foreign::index_in_brackets(written.as_deref(), value, Index::InterpolatedKey { field }),
        )
    }

    /// The text of a string that begins after the token, in a string's `${…}`.
    fn interpolated_key(&self) -> Option<&str> {
        let quote = self.token(1)?;
        let after = self.source.get(usize::try_from(quote.end).ok()?..)?;
        let (key, _) = after.split_once('"')?;
        (is_short(key) && after[key.len() + 1..].starts_with(']')).then_some(key)
    }

    /// `[from:to]` that ends at `close`.
    fn slice(&self, close: usize) -> Option<Slice> {
        let parts = self.split(self.at + 1, close, Kind::Colon);
        let [(from, colon), (to, end)] = parts[..] else {
            return None;
        };
        let part = |first: usize, end: usize| {
            (first < end)
                .then(|| self.code(first, end - 1))
                .flatten()
                .map(str::to_owned)
        };
        let is_operand = |first: usize, end: usize| {
            first == end
                || self.operand_end(first) == Some(end - 1) && self.kind_at(first) != Kind::Minus
        };
        if !is_operand(from, colon) || !is_operand(to, end) {
            return None;
        }
        let (from, to) = (part(from, colon), part(to, end));
        let count = from.as_ref().zip(to.as_ref()).map(|(from, to)| {
            match (from.parse::<usize>(), to.parse::<usize>()) {
                (Ok(from), Ok(to)) => to.saturating_sub(from).to_string(),
                _ => format!("{to} - {from}"),
            }
        });
        Some(Slice { from, to, count })
    }

    /// `pair.0`, whose number is the token.
    fn tuple_position(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(2)?;
        if self.kind_at(last) == Kind::Ident
            && self.operand_start(last) == Some(last)
            && let Some(bars) = self.lambda_with(self.text_at(last), last)
            && let Some(lambda) = self.lambda_with_members(self.text_at(last), bars)
        {
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::tuple_position_in_lambda(self.code(last, self.at)?, &lambda),
            ));
        }
        if self.kind_at(last) == Kind::Ident
            && let Some(clause) = self.clause_with_members(self.text_at(last))
        {
            let written = self.code(last, self.at)?;
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::tuple_position_in_clause(written, &clause),
            ));
        }
        if let Some((written, test)) = self.expectation_of_member(last) {
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::tuple_position_in_expectation(written, test.as_deref()),
            ));
        }
        let tuple = self
            .operand_start(last)
            .and_then(|first| self.code(first, last));
        let written = self
            .operand_start(last)
            .and_then(|first| self.code(first, self.at));
        Some(SyntaxError::new(
            self.span(0, 0),
            foreign::tuple_position(written, tuple, self.text(0)),
        ))
    }

    /// `|(_, second)| second` for `|p| p.1`, whose bars are at `bars` and
    /// where `tuple` is read only by position.
    fn lambda_with_members(&self, tuple: &str, bars: (usize, usize)) -> Option<String> {
        let (_, close) = bars;
        let (parameters, body) = self.parameters_with_members(tuple, bars, close + 1)?;
        let written = format!("|{parameters}| {body}");
        is_short(&written).then_some(written)
    }

    /// `f((_, second)) -> second` for `f(p) -> p.1`, where the clause is on
    /// one row and `tuple` is read only by position.
    fn clause_with_members(&self, tuple: &str) -> Option<String> {
        let name = self.line;
        let open = name + 1;
        let is_clause = self.kind_at(name) == Kind::Ident && self.kind_at(open) == Kind::CallParen;
        let close = is_clause.then(|| self.closing_of(open)).flatten()?;
        if self.kind_at(close + 1) != Kind::Arrow || self.kind_at(close + 2) == Kind::LParen {
            return None;
        }
        let (parameters, body) = self.parameters_with_members(tuple, (open, close), close + 2)?;
        let written = format!("{}({parameters}) -> {body}", self.text_at(name));
        is_short(&written).then_some(written)
    }

    /// `expect f(x) is (_, 3)` for `expect f(x).1 == 3`, whose tuple ends at
    /// `last`, and the member as written.
    fn expectation_of_member(&self, last: usize) -> Option<(&str, Option<String>)> {
        let first = self.operand_start(last)?;
        let expect = first.checked_sub(1)?;
        if self.kind_at(expect) != Kind::KwExpect {
            return None;
        }
        let written = self.code(first, self.at)?;
        let test = || {
            let tuple = self.code(first, last)?;
            let rest = self.at + 1;
            let end = self.expression_end(rest)?;
            let compares_number = self.kind_at(rest) == Kind::EqEq
                && end == rest + 1
                && matches!(self.kind_at(end), Kind::Number | Kind::Decimal);
            let test = match (compares_number, self.text(0)) {
                (true, "0") => format!("expect {tuple} is ({}, _)", self.text_at(end)),
                (true, "1") => format!("expect {tuple} is (_, {})", self.text_at(end)),
                (_, position) => {
                    let (pattern, name) = foreign::position_pattern(position);
                    let rest = self.code(rest, end)?;
                    format!("expect {tuple} is {pattern} & {name} {rest}")
                }
            };
            is_short(&test).then_some(test)
        };
        Some((written, test()))
    }

    /// The code between `brackets` and the code from `first`, with each
    /// member of `tuple` named in the brackets.
    fn parameters_with_members(
        &self,
        tuple: &str,
        brackets: (usize, usize),
        first: usize,
    ) -> Option<(String, String)> {
        let (open, close) = brackets;
        let last = self.expression_end(first)?;
        if (open..=last).any(|at| MEMBERS.contains(&self.text_at(at)))
            || !(open + 1..close).any(|at| self.text_at(at) == tuple)
        {
            return None;
        }
        let (pattern, body) = self.named_members(tuple, first, last)?;
        let parameters: Vec<&str> = (open + 1..close)
            .filter(|&at| self.kind_at(at) != Kind::Comma)
            .map(|at| match self.text_at(at) {
                name if name == tuple => pattern.as_str(),
                other => other,
            })
            .collect();
        Some((parameters.join(", "), body))
    }

    /// The pattern `(first, second)` and the code from `first` to `last` with
    /// those names for `tuple.0` and `tuple.1`.
    fn named_members(&self, tuple: &str, first: usize, last: usize) -> Option<(String, String)> {
        let mut names = ["_"; MEMBERS.len()];
        let mut body = String::new();
        let mut end = self.tokens[first].span().start;
        let mut at = first;
        while at <= last {
            let start = self.tokens[at].span().start;
            body.push_str(
                Span {
                    start: end,
                    end: start,
                }
                .text(self.source),
            );
            if self.text_at(at) == tuple && self.kind_at(at - 1) != Kind::Dot {
                let position: usize = self.text_at(at + 2).parse().ok()?;
                let is_member = self.kind_at(at + 1) == Kind::Dot;
                let name = MEMBERS.get(position).filter(|_| is_member)?;
                names[position] = name;
                body.push_str(name);
                at += 2;
            } else {
                body.push_str(self.text_at(at));
            }
            end = self.tokens[at].span().end;
            at += 1;
        }
        let count = names.iter().rposition(|name| *name != "_")? + 1;
        let pattern = format!("({})", names[..count.max(2)].join(", "));
        Some((pattern, body))
    }

    /// `[…, ...xs]` or `{...record, x: 1}`, whose first `.` is the token.
    fn copy_with_dots(&self, open: usize) -> Option<SyntaxError> {
        let dots = 2 + usize::from(self.kind(2) == Some(Kind::Dot));
        let copied = self.at + dots;
        let end = self
            .expression_end(copied)
            .filter(|_| self.begins_operand(isize::try_from(dots).unwrap_or(2)));
        let written = || {
            let copied = self.code(copied, end?)?;
            let close = self.closing_of(open)?;
            let before = self.code(open + 1, self.at.checked_sub(1)?).unwrap_or("");
            let after = if end? + 1 == close {
                None
            } else {
                Some(self.code(end? + 2, close - 1)?)
            };
            // What a record pattern does not name has no name of its own.
            let copied = if self.kind_at(open) == Kind::LBrace && self.is_in_pattern(open) {
                ""
            } else {
                copied
            };
            // A record's copy is last, and wins over no field before it.
            let written = if self.kind_at(open) == Kind::LBrace {
                let after = after.map_or_else(String::new, |fields| format!("{fields}, "));
                format!("{{{before} {after}*{copied}}}")
            } else {
                let after = after.map_or_else(String::new, |rest| format!(", {rest}"));
                format!("[{before} *{copied}{after}]")
            };
            let written = written.replace("{ ", "{").replace("[ ", "[");
            (is_short(&written) && !written.contains("..")).then_some(written)
        };
        Some(SyntaxError::new(
            self.span(0, isize::try_from(dots - 1).ok()?),
            foreign::copy_with_dots(&".".repeat(dots), written().as_deref()),
        ))
    }

    /// `{*record, x: 1}`, whose `x` is the token.
    fn field_after_copy(&self, open: usize) -> Option<SyntaxError> {
        let fields = |from: usize, to: usize| {
            self.split(from, to, Kind::Comma)
                .into_iter()
                .filter(|(first, end)| first < end)
        };
        let (star, end) = fields(open + 1, self.at).next_back()?;
        if self.kind_at(star) != Kind::Star {
            return None;
        }
        let copied = self.span_of(star, end - 1)?;
        let written = || {
            let others = fields(open + 1, star).chain(fields(self.at, self.closing_of(open)?));
            let mut written = others
                .map(|(first, end)| self.code(first, end - 1))
                .collect::<Option<Vec<_>>>()?;
            // What a record pattern does not name has no name of its own.
            written.push(if self.is_in_pattern(open) {
                "*"
            } else {
                copied.text(self.source)
            });
            let written = format!("{{{}}}", written.join(", "));
            is_short(&written).then_some(written)
        };
        let message = foreign::field_after_copy(copied.text(self.source), written().as_deref());
        Some(SyntaxError::new(copied, message))
    }

    /// Whether the brackets at `open` are in a clause's parameters or bound by
    /// `=`.
    fn is_in_pattern(&self, open: usize) -> bool {
        let head_ends =
            |last: usize| matches!(self.kind_at(last + 1), Kind::Arrow | Kind::KwIf | Kind::Eq);
        let parameters = self.line + 1;
        if self.kind_at(parameters) == Kind::CallParen
            && let Some(close) = self.closing_of(parameters)
            && open < close
        {
            return head_ends(close);
        }
        self.closing_of(open)
            .is_some_and(|close| self.kind_at(close + 1) == Kind::Eq)
    }

    /// `{ |x| … }` and `{ record | field = … }`.
    fn bar_in_braces(&self) -> Option<Message> {
        let close = self.opener().and_then(|open| self.closing_of(open));
        if self.kind(-1) == Some(Kind::LBrace) {
            let lambda = close.and_then(|close| self.code(self.at, close - 1));
            return Some(foreign::lambda_in_braces(lambda));
        }
        let updates = self.kind(-2) == Some(Kind::LBrace) && self.kind(1) == Some(Kind::Ident);
        let fields = || {
            let fields = self
                .split(self.at + 1, close?, Kind::Comma)
                .into_iter()
                .map(|(field, end)| {
                    let is_field = self.kind_at(field) == Kind::Ident
                        && matches!(self.kind_at(field + 1), Kind::Eq | Kind::Colon);
                    let value = self.value_between(field + 1, end)?;
                    is_field.then(|| format!("{}: {value}", self.text_at(field)))
                })
                .collect::<Option<Vec<_>>>()?
                .join(", ");
            is_short(&fields).then_some(fields)
        };
        updates.then(|| foreign::update_with(self.text(0), self.text(-1), fields().as_deref()))
    }

    /// `f (x)`.
    fn spaced_call(&self) -> Option<Message> {
        let follows_name = self.kind(-1).is_some_and(Kind::is_name) && !self.ends_line_after(-1);
        let arguments = self
            .closing_of(self.at)
            .and_then(|close| self.code(self.at, close));
        let written = arguments.map(|arguments| format!("{}{arguments}", self.text(-1)));
        follows_name.then(|| foreign::space_before_parenthesis(written.as_deref(), self.text(-1)))
    }

    /// `add a b = …`.
    fn curried_parameters(&self) -> Option<Message> {
        let parameters: Vec<&str> = self.tokens[self.at..]
            .iter()
            .take_while(|token| matches!(token.kind, Kind::Ident | Kind::Wild))
            .map(|token| token.text(self.source))
            .collect();
        let after = self.at + parameters.len();
        matches!(self.kind_at(after), Kind::Eq | Kind::Arrow | Kind::Bar).then(|| {
            foreign::parameters_without_parentheses(
                self.text(-1),
                &parameters,
                self.value_after(after).as_deref(),
            )
        })
    }

    /// `f : (a, b) -> c` for a signature written `f : a -> b -> c` or
    /// `f : a, b -> c`.
    fn ungrouped_signature(&self) -> Option<Message> {
        if self.kind_at(self.line + 1) != Kind::Colon
            || !matches!(self.kind_at(self.line), Kind::Ident | Kind::EffectIdent)
        {
            return None;
        }
        let first = self.line + 2;
        let row_end = self.row_end(self.line);
        let end = (first..row_end)
            .find(|&at| self.kind_at(at) == Kind::KwWhere)
            .unwrap_or(row_end);
        let mut parts: Vec<(usize, usize)> = self
            .split(first, end, Kind::Arrow)
            .into_iter()
            .flat_map(|(first, end)| self.split(first, end, Kind::Comma))
            .collect();
        let has_arrow = (first..end).any(|at| self.kind_at(at) == Kind::Arrow);
        let result = parts.pop()?;
        if !has_arrow || self.kind_at(result.0.checked_sub(1)?) != Kind::Arrow {
            return None;
        }
        let written = || {
            let types = parts
                .iter()
                .map(|&(first, end)| self.parameter_type(first, end))
                .collect::<Option<Vec<_>>>()?;
            let written = format!(
                "{} : ({}) -> {}",
                self.text_at(self.line),
                types.join(", "),
                self.rest_of_row(result.0)?
            );
            is_short(&written).then_some(written)
        };
        Some(foreign::parameter_types_without_parentheses(
            written().as_deref(),
        ))
    }

    /// A type, without parentheses that only group it.
    fn parameter_type(&self, first: usize, end: usize) -> Option<&str> {
        let last = end.checked_sub(1)?;
        let is_grouped = self.kind_at(first) == Kind::LParen
            && self.closing_of(first) == Some(last)
            && self.split(first + 1, last, Kind::Comma).len() == 1;
        if is_grouped {
            self.code(first + 1, last - 1)
        } else {
            self.code(first, last)
        }
    }

    /// The `is` before the token that is no condition of an `if`.
    fn bare_is(&self) -> Option<usize> {
        let mut at = self.at;
        while at > self.line {
            at -= 1;
            match self.kind_at(at) {
                Kind::KwIs => return Some(at),
                Kind::KwIf | Kind::KwThen | Kind::Arrow | Kind::Eq => return None,
                kind if kind.is_opening() => return None,
                kind if kind.is_closing() => at = self.opening_of(at)?,
                _ => {}
            }
        }
        None
    }

    /// `f x y`, where `y` ends the line.
    fn spaced_argument(&self) -> Option<SyntaxError> {
        // An infix word or `x as T` is no call.
        if !matches!(self.kind(-1), Some(Kind::Ident | Kind::EffectIdent))
            || !self.expects("a new line")
            || matches!(self.text(0), "as" | "xor")
        {
            return None;
        }
        let function = self.text(-1);
        let arguments = match self.kind(0)? {
            Kind::StrStart => vec![self.whole_string()?],
            _ => self.names_to_line_end()?,
        };
        if self.kind(0) == Some(Kind::StrStart) && self.touches(-1) {
            return None;
        }
        let start = self.member_chain()?;
        // Between two members of a tuple, a comma is as likely missing.
        if self.expects("`,`") && !self.is_first_on_line(self.tokens[start]) {
            return None;
        }
        let arguments = arguments.join(", ");
        if start + 1 == self.at && PRINTERS.contains(&function) {
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::print_without_parentheses(&arguments),
            ));
        }
        let function = self.code(start, self.at - 1)?;
        Some(SyntaxError::new(
            self.span(0, 0),
            foreign::call_without_parentheses(&format!("{function}({arguments})")),
        ))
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
            && matches!(self.tokens[start - 2].kind, Kind::Ident | Kind::TypeIdent)
        {
            start -= 2;
        }
        (start == self.line || self.tokens[start - 1].kind != Kind::Dot).then_some(start)
    }
}

/// [`Chosen`] with the text it shows.
enum WrittenChoice {
    Value(Option<String>),
    Return(Option<String>),
    Either,
}

impl WrittenChoice {
    fn shown(&self) -> Chosen<'_> {
        match self {
            Self::Value(written) => Chosen::Value(written.as_deref()),
            Self::Return(written) => Chosen::Return(written.as_deref()),
            Self::Either => Chosen::Either,
        }
    }
}

struct Slice {
    from: Option<String>,
    to: Option<String>,
    count: Option<String>,
}

impl Slice {
    fn shown(&self) -> Index<'_> {
        Index::Slice {
            from: self.from.as_deref(),
            to: self.to.as_deref(),
            count: self.count.as_deref(),
        }
    }
}

/// `a.b` for `"./a/b.fn"`.
fn module_of_path(string: &str) -> Option<String> {
    let path = string.trim_matches('"');
    let path = path.strip_prefix("./").unwrap_or(path);
    let module = path.strip_suffix(".fn").unwrap_or(path).replace('/', ".");
    module.split('.').all(is_field_name).then_some(module)
}

fn is_field_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_lowercase())
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// `key` for `"key"`, where a field could have the name.
fn field_name(key: &str) -> Option<&str> {
    let name = key.strip_prefix('"')?.strip_suffix('"')?;
    is_field_name(name).then_some(name)
}

/// `"text ${name}"` for `"text {name}"`, where each brace is around a name.
fn with_interpolations(string: &str) -> Option<String> {
    let mut parts = string.split('{');
    let mut written = parts.next()?.to_owned();
    for part in parts {
        let (name, _) = part.split_once('}')?;
        let is_path = !name.is_empty() && name.split('.').all(is_field_name);
        if !is_path {
            return None;
        }
        written.push_str("${");
        written.push_str(part);
    }
    Some(written)
}
