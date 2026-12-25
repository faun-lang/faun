//! Recognises another language's declaration by the words its line begins with.

use super::error::SyntaxError;
use super::grammar::{is_name, snake_case};
use super::lex::Kind;
use super::nearby::is_short;
use super::unexpected::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// The words before a declaration's name.
const DECLARATORS: [&str; 18] = [
    "alias",
    "async",
    "class",
    "const",
    "data",
    "def",
    "enum",
    "fn",
    "func",
    "fun",
    "function",
    "interface",
    "let",
    "record",
    "static",
    "struct",
    "trait",
    "type",
];

/// The types that need no import.
const BUILT_IN: [&str; 12] = [
    "Bool", "Char", "F32", "F64", "Int", "List", "Nat", "Option", "Result", "Str", "String", "U8",
];

impl Unexpected<'_> {
    /// Reports a declaration by the keyword it begins with, where the parser
    /// read that keyword as a name.
    pub(crate) fn declaration(&self) -> Option<SyntaxError> {
        if self.at > self.line + 1 || !self.is_first_on_line(self.tokens[self.line]) {
            return None;
        }
        let first = self.line;
        let word = self.text_at(first);
        if self.kind_at(first) != Kind::Ident {
            return None;
        }
        let mut last = first;
        let next = self.text_at(first + 1);
        let fix = match word {
            // `let` on a line of its own ends at this line.
            "in" if self.is_first_on_line(self.tokens[first]) => fixes::bind_in_block(None),
            _ if self.at == first => return None,
            "type" if next == "alias" => {
                last = first + 1;
                self.type_named(first + 2)?
            }
            "pub" | "public" => fixes::export_names(self.declared_name(first + 1)?),
            "impl" | "instance" | "extend" | "extension" => {
                fixes::define_methods(self.extended_type(first + 1)?)
            }
            "trait" | "interface" | "protocol" if self.kind_at(first + 1) == Kind::TypeIdent => {
                fixes::name_bounds(next)
            }
            "module" | "mod" | "namespace" if is_name(self.kind_at(first + 1)) => {
                fixes::remove_module_name()
            }
            _ => return None,
        };
        Some(SyntaxError::new(
            self.span_of(first, last)?,
            foreign::unknown_keyword(&self.source_of(first, last)?, fix),
        ))
    }

    fn source_of(&self, first: usize, last: usize) -> Option<String> {
        Some(self.span_of(first, last)?.text(self.source).to_owned())
    }

    /// `T = meaning`, whose name is at `name`.
    pub(crate) fn type_named(&self, name: usize) -> Option<Fix> {
        if self.kind_at(name) != Kind::TypeIdent {
            return None;
        }
        let meaning = (self.kind_at(name + 1) == Kind::Eq)
            .then(|| self.rest_of_row(name + 2))
            .flatten();
        Some(fixes::start_with_type(self.text_at(name), meaning))
    }

    /// The name that a declaration at `first` declares, past its keywords.
    pub(crate) fn declared_name(&self, first: usize) -> Option<&str> {
        let name = (first..self.row_end(first)).find(|&at| {
            !DECLARATORS.contains(&self.text_at(at)) || !is_name(self.kind_at(at + 1))
        })?;
        is_name(self.kind_at(name)).then(|| self.text_at(name))
    }

    /// `T` of `impl T` and of `impl Trait for T`.
    fn extended_type(&self, first: usize) -> Option<&str> {
        let named = (first..self.row_end(first))
            .find(|&at| self.text_at(at) == "for")
            .map_or(first, |keyword| keyword + 1);
        (self.kind_at(named) == Kind::TypeIdent).then(|| self.text_at(named))
    }

    /// `f(x) | condition = result` and `f(x) when condition -> result`, whose
    /// mark is the token.
    pub(crate) fn guard(&self) -> Option<Message> {
        let mark = self.text(0);
        let is_mark = self.kind(0) == Some(Kind::Bar) || matches!(mark, "when" | "where");
        let follows_head = self.kind(-1) == Some(Kind::RParen)
            && self.kind_at(self.line + 1) == Kind::CallParen
            && self.closing_of(self.line + 1) == self.at.checked_sub(1);
        if !is_mark || !follows_head || !self.begins_operand(1) {
            return None;
        }
        let written = || {
            let last = self.expression_end(self.at + 1)?;
            let condition = self.translated(self.at + 1, last)?;
            let result = matches!(self.kind_at(last + 1), Kind::Eq | Kind::Arrow)
                .then(|| self.value_after(last + 1))
                .flatten()?;
            let head = self.code(self.line, self.at - 1)?;
            let written = format!("{head} if {condition} then {result}");
            is_short(&written).then_some(written)
        };
        Some(foreign::guard_with_mark(mark, written().as_deref()))
    }

    /// `y * 2 where y = x + 1`, whose `where` is the token.
    pub(crate) fn binding_after_where(&self) -> Option<SyntaxError> {
        let binds = self.kind(0) == Some(Kind::KwWhere)
            && self.kind(1) == Some(Kind::Ident)
            && matches!(self.kind(2), Some(Kind::Eq | Kind::CallParen));
        binds.then(|| {
            SyntaxError::new(
                self.span(0, 0),
                foreign::unknown_keyword("where", fixes::bind_in_block(self.bound_at(self.at + 1))),
            )
        })
    }

    /// `y = x + 1` at `name`, without the `in` of `let y = x + 1 in …`.
    pub(crate) fn bound_at(&self, name: usize) -> Option<&str> {
        let end = self.expression_end(name + 2)?;
        let last = (name + 2..=end)
            .find(|&at| self.text_at(at) == "in")
            .map_or(end, |keyword| keyword - 1);
        (self.kind_at(name + 1) == Kind::Eq)
            .then(|| self.code(name, last))
            .flatten()
    }

    /// An import of what is no module's name.
    pub(crate) fn unnamed_import(&self) -> Option<SyntaxError> {
        if self.tokens[self.line].kind != Kind::KwImport || self.opener().is_some() {
            return None;
        }
        let first = self.line + 1;
        let end = self.row_end(self.line);
        match self.kind(0)? {
            Kind::TypeIdent if self.at == first => Some(self.import_of_type()),
            Kind::Star if self.kind(-1) == Some(Kind::Dot) => Some(SyntaxError::new(
                self.span(0, 0),
                foreign::import_of_everything(self.code(first, self.at.checked_sub(2)?)?),
            )),
            Kind::Dot | Kind::Slash if self.at == first || self.touches(-1) => {
                self.import_of_path(first, end)
            }
            kind if is_name(kind)
                && self.at > first
                && !self.is_first_on_line(self.tokens[self.at]) =>
            {
                self.import_in_parentheses(first, end)
            }
            _ => None,
        }
    }

    fn import_of_type(&self) -> SyntaxError {
        let name = self.text(0);
        let message = if BUILT_IN.contains(&name) {
            foreign::import_of_built_in(name)
        } else {
            foreign::import_of_type(name, &snake_case(name))
        };
        SyntaxError::new(self.span(0, 0), message)
    }

    /// `import ./a/b.fn {c}`, whose path begins at `first` and whose row
    /// ends before `end`.
    fn import_of_path(&self, first: usize, end: usize) -> Option<SyntaxError> {
        let path_end = (first..end).find(|&at| {
            self.kind_at(at) == Kind::LBrace
                || at > first && self.tokens[at - 1].end < self.tokens[at].start
        });
        let path = self
            .span_of(first, path_end.unwrap_or(end) - 1)
            .or_else(|| self.span_of(first, end - 1))?;
        let module = path
            .text(self.source)
            .trim_start_matches(['.', '/'])
            .trim_end_matches(".fn")
            .replace('/', ".");
        let is_module = module.split('.').all(|name| {
            name.starts_with(|first: char| first.is_ascii_lowercase())
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        });
        let names = path_end
            .filter(|&open| self.kind_at(open) == Kind::LBrace)
            .and_then(|open| self.inside(open));
        Some(SyntaxError::new(
            path,
            foreign::import_of_path(is_module.then_some(&module), names.as_deref()),
        ))
    }

    /// `import a.b (c)` or `import a.b c`, whose path begins at `first` and
    /// whose row ends before `end`.
    fn import_in_parentheses(&self, first: usize, end: usize) -> Option<SyntaxError> {
        if self.text(0) == "as" {
            return None;
        }
        let module = self.code(first, self.at - 1)?;
        let open = self.at + 1;
        let names = if self.kind_at(open).is_opening() {
            self.names_from(open + 1, self.closing_of(open)?)
        } else {
            self.names_from(self.at, end)
        };
        Some(SyntaxError::new(
            self.span(0, 0),
            foreign::import_in_parentheses(module, names.as_deref()),
        ))
    }
}
