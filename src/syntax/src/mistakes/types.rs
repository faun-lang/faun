use crate::code::is_short;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    pub(super) fn type_mistake(&self, kind: Kind) -> Option<Message> {
        let follows_type = self.kind(-1) == Some(Kind::TypeIdent);
        let in_type = self.expects("`=>`") || self.expects("`]`") && self.follows_colon();
        match kind {
            Kind::Amp | Kind::Star if self.expects("a type") => {
                Some(foreign::type_with_sign(self.text(0)))
            }
            Kind::RParen if self.expects("a type") && self.kind(-1) == Some(Kind::LParen) => {
                if matches!(self.kind(1), Some(Kind::Arrow | Kind::FatArrow)) {
                    let result = self.code.rest_of_row(self.at + 2);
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
                    .code
                    .inside(self.at)
                    .map(|arguments| format!("{}({arguments})", self.text(-1)));
                Some(foreign::type_arguments_without_parentheses(
                    self.text(-1),
                    arguments.as_deref(),
                ))
            }
            Kind::TypeIdent | Kind::Ident
                if follows_type
                    && in_type
                    && !self.code.is_first_on_line(self.code.tokens[self.at]) =>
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
        let end = (self.at..self.code.row_end(self.at))
            .take_while(|&at| matches!(self.code.kind_at(at), Kind::TypeIdent | Kind::Ident))
            .last()?;
        // `(A B(c))` more likely has two types than one of the other.
        if self.code.kind_at(end + 1) == Kind::CallParen {
            return None;
        }
        let arguments: Vec<&str> = (self.at..=end).map(|at| self.code.text_at(at)).collect();
        let written = format!("{}({})", self.text(-1), arguments.join(", "));
        Some(foreign::type_arguments_without_parentheses(
            self.text(-1),
            is_short(&written).then_some(&written),
        ))
    }

    /// `list(Nat)`, whose bracket is the token.
    pub(super) fn variable_with_arguments(&self, kind: Kind) -> Option<SyntaxError> {
        let in_type = self.expects("`=>`") && self.kind(-1) == Some(Kind::Ident);
        if kind != Kind::CallParen || !in_type {
            return None;
        }
        let name = self.text(-1);
        let mut capitalized = name.to_owned();
        capitalized.get_mut(..1)?.make_ascii_uppercase();
        if let Some(arguments) = self.code.inside(self.at) {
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
        (self.code.line..self.at)
            .find(|&at| matches!(self.code.kind_at(at), Kind::Colon | Kind::Eq | Kind::Arrow))
            .is_some_and(|at| self.code.kind_at(at) == Kind::Colon)
    }

    /// `List(Nat)` for `List<Nat>`, whose `<` is the token.
    fn angled_type(&self) -> Option<String> {
        let mut depth = 0_usize;
        let mut written = self.text(-1).to_owned();
        for at in self.at..self.code.row_end(self.at) {
            let text = self.code.text_at(at);
            if self.code.kind_at(at) != Kind::Comma && self.code.kind_at(at - 1) == Kind::Comma {
                written.push(' ');
            }
            match self.code.kind_at(at) {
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
            matches!(self.code.kind_at(at), Kind::Bar | Kind::TypeIdent)
                || self.code.kind_at(at) == Kind::RParen
        };
        let mut first = self.at.checked_sub(1)?;
        while is_part(first) {
            if self.code.kind_at(first) == Kind::RParen {
                first = self.code.opening_of(first)?;
            }
            first = first.checked_sub(1).filter(|&at| at >= self.code.line)?;
        }
        let first = first + 1;
        let mut end = self.at;
        let row_end = self.code.row_end(self.at);
        while end < row_end {
            end = match self.code.kind_at(end) {
                Kind::Bar | Kind::TypeIdent => end + 1,
                Kind::CallParen => self.code.closing_of(end)? + 1,
                _ => break,
            };
        }
        let tags = self
            .code
            .split(first, end, Kind::Bar)
            .into_iter()
            .map(|(first, end)| (first < end).then(|| self.tag(first, end)).flatten())
            .collect::<Option<Vec<_>>>()?
            .join(", ");
        is_short(&tags).then(|| format!("[{tags}]"))
    }
}
