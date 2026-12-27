//! Explains types that are written as in other languages, such as `List<Nat>`
//! and `A | B`.

use super::{Kind, Message, Part, SyntaxError, Unexpected, is_short, require, suggestion};
use crate::lex::Kind::{
    Amp, Arrow, Bar, CallParen, Colon, Comma, Eq, FatArrow, Gt, Ident, LBracket, LParen, Lt,
    RParen, Shr, Star, TypeIdent,
};
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    pub(super) fn type_mistake(&self, kind: Kind) -> Option<Message> {
        let follows_type = self.kind(-1) == TypeIdent;
        let touches_type = follows_type && self.touches_previous();
        let in_type = self.expects("`=>`") || self.expects("`]`") && self.follows_colon();
        let name = self.text(-1);
        Some(match kind {
            Amp | Star if self.expects("a type") => foreign::type_with_sign(self.text(0)),
            RParen if self.expects("a type") && self.kind(-1) == LParen => {
                if matches!(self.kind(1), Arrow | FatArrow) {
                    let result = self.rest_of_row(self.at + 2);
                    foreign::function_type_without_parameters(result)
                } else {
                    foreign::empty_parentheses_as_type()
                }
            }
            Lt if touches_type => {
                let written = self.angled_type();
                foreign::type_arguments_without_parentheses(name, written.as_deref())
            }
            LBracket if touches_type && in_type => {
                let arguments = self.inside(self.at);
                let written = arguments
                    .and_then(|arguments| Some(format!("{name}({})", arguments.translated()?)));
                foreign::type_arguments_without_parentheses(name, written.as_deref())
            }
            TypeIdent | Ident if follows_type && in_type && !self.begins_row(self.at) => {
                self.spaced_type_arguments()?
            }
            Bar if self.expects("`=>`") || follows_type && self.expects("`]`") => {
                foreign::alternatives_with_bars(self.tag_row().as_deref())
            }
            _ => return None,
        })
    }

    /// Explains `Map Str Nat`, whose `Str` is the token.
    fn spaced_type_arguments(&self) -> Option<Message> {
        let row = self.row();
        let end = (self.at..row.end)
            .find(|&at| !matches!(self.kind_at(at), TypeIdent | Ident))
            .unwrap_or(row.end);
        // `(A B(c))` is more likely missing a comma.
        require(self.kind_at(end) != CallParen)?;
        let name = self.text(-1);
        let arguments: Vec<&str> = (self.at..end).map(|at| self.text_at(at)).collect();
        let written = format!("{name}({})", arguments.join(", "));
        Some(foreign::type_arguments_without_parentheses(
            name,
            is_short(&written).then_some(&written),
        ))
    }

    /// Explains `list(Nat)`, whose `(` is the token.
    pub(super) fn variable_with_arguments(&self, kind: Kind) -> Option<SyntaxError> {
        require(kind == CallParen && self.kind(-1) == Ident && self.expects("`=>`"))?;
        let name = self.text(-1);
        let mut written = name.to_owned();
        written.get_mut(..1)?.make_ascii_uppercase();
        let arguments = self.inside(self.at);
        if let Some(arguments) = arguments.and_then(Part::translated) {
            written = format!("{written}({arguments})");
        }
        let message = foreign::variable_with_arguments(name, &written);
        Some(self.error_at(-1, -1, message))
    }

    /// Whether the token is in the type of `f : …` or `T : …`, and not in a
    /// value.
    fn follows_colon(&self) -> bool {
        (self.line..self.at)
            .map(|at| self.kind_at(at))
            .find(|kind| matches!(kind, Colon | Eq | Arrow))
            == Some(Colon)
    }

    /// Returns `Map(Str, List(Nat))` for `Map<Str, List<Nat>>`, whose first `<`
    /// is the token.
    fn angled_type(&self) -> Option<String> {
        let mut depth = 0_usize;
        let mut written = self.text(-1).to_owned();
        for at in self.at..self.row().end {
            match self.kind_at(at) {
                Lt => {
                    depth += 1;
                    written.push('(');
                }
                kind @ (Gt | Shr) => {
                    // The lexer reads `>>` as one token.
                    let closed = if kind == Shr { 2 } else { 1 };
                    depth = depth.checked_sub(closed)?;
                    written.push_str(&")".repeat(closed));
                }
                Comma => written.push_str(", "),
                TypeIdent | Ident => written.push_str(self.text_at(at)),
                _ => return None,
            }
            if depth == 0 {
                return suggestion(written);
            }
        }
        None
    }

    /// Returns `[A, B(b)]` for `A | B(b)`, one of whose bars is the token.
    fn tag_row(&self) -> Option<String> {
        let mut first = self.at;
        loop {
            let last = first.checked_sub(1).filter(|&at| at >= self.line)?;
            first = match self.kind_at(last) {
                Bar | TypeIdent => last,
                RParen => self.opening_of(last)?,
                _ => break,
            };
        }
        let row_end = self.row().end;
        let mut end = self.at;
        while end < row_end {
            end = match self.kind_at(end) {
                Bar | TypeIdent => end + 1,
                CallParen => self.closing_of(end)? + 1,
                _ => break,
            };
        }
        // A type variable, as in `A | B b`, or more tags on the next row.
        let continues =
            end < row_end && !self.kind_at(end).is_closing() || self.kind_at(row_end) == Bar;
        require(!continues)?;
        let tags = self.tags(self.part(first..end).split(Bar))?;
        Some(format!("[{tags}]"))
    }
}
