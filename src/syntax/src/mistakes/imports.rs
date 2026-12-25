use crate::code::snake_case;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use crate::mistakes::records::is_field_name;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// The types that need no import.
const BUILT_IN: [&str; 12] = [
    "Bool", "Char", "F32", "F64", "Int", "List", "Nat", "Option", "Result", "Str", "String", "U8",
];

impl Unexpected<'_> {
    pub(super) fn import_mistake(&self, kind: Kind) -> Option<Message> {
        let begins = self.at == self.code.line + 1;
        let names = |open: usize| {
            let close = self.code.closing_of(open)?;
            self.code.names_from(open + 1, close)
        };
        let module = |last: usize| {
            self.code
                .shown(self.code.line + 1, last)
                .unwrap_or("module")
        };
        Some(match self.code.tokens[self.code.line].kind {
            Kind::KwImport if kind == Kind::LBrace && begins => {
                let from = self
                    .code
                    .closing_of(self.at)
                    .map_or(self.at, |close| close + 1);
                let module = (self.code.text_at(from) == "from")
                    .then(|| self.code.rest_of_row(from + 1))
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
                let names = self.code.names_from(self.at, self.code.row_end(self.at));
                match names {
                    Some(names) => foreign::export_without_braces(Some(&names)),
                    None => foreign::export_of_definition(self.declared_name(self.at)?),
                }
            }
            _ => return None,
        })
    }

    /// `from module import a, b`.
    pub(super) fn import_after(&self, first: usize) -> Fix {
        let mut last = first;
        while self.code.kind_at(last + 1) == Kind::Dot && self.code.kind_at(last + 2) == Kind::Ident
        {
            last += 2;
        }
        // Rust's `std` is Faun's `faun`.
        let module = match self.code.shown(first, last) {
            Some("std") => "faun",
            module => module.unwrap_or("module"),
        };
        let names = (self.code.kind_at(last + 1) == Kind::KwImport)
            .then(|| self.code.names_from(last + 2, self.code.row_end(last + 1)))
            .flatten();
        fixes::import_names(module, names.as_deref())
    }

    /// An import of what is no module's name.
    pub(super) fn unnamed_import(&self) -> Option<SyntaxError> {
        if self.code.tokens[self.code.line].kind != Kind::KwImport || self.opener().is_some() {
            return None;
        }
        let first = self.code.line + 1;
        let end = self.code.row_end(self.code.line);
        match self.kind(0)? {
            Kind::TypeIdent if self.at == first => Some(self.import_of_type()),
            Kind::Star if self.kind(-1) == Some(Kind::Dot) => Some(SyntaxError::new(
                self.span(0, 0),
                foreign::import_of_everything(self.code.shown(first, self.at.checked_sub(2)?)?),
            )),
            Kind::Dot | Kind::Slash if self.at == first || self.touches(-1) => {
                self.import_of_path(first, end)
            }
            kind if kind.is_name()
                && self.at > first
                && !self.code.is_first_on_line(self.code.tokens[self.at]) =>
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
            self.code.kind_at(at) == Kind::LBrace
                || at > first && self.code.tokens[at - 1].end < self.code.tokens[at].start
        });
        let path = self
            .code
            .span_of(first, path_end.unwrap_or(end) - 1)
            .or_else(|| self.code.span_of(first, end - 1))?;
        let module = path
            .text(self.code.source)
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
            .filter(|&open| self.code.kind_at(open) == Kind::LBrace)
            .and_then(|open| self.code.inside(open));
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
        let module = self.code.shown(first, self.at - 1)?;
        let open = self.at + 1;
        let names = if self.code.kind_at(open).is_opening() {
            self.code.names_from(open + 1, self.code.closing_of(open)?)
        } else {
            self.code.names_from(self.at, end)
        };
        Some(SyntaxError::new(
            self.span(0, 0),
            foreign::import_in_parentheses(module, names.as_deref()),
        ))
    }
}

/// `a.b` for `"./a/b.fn"`.
pub(super) fn module_of_path(string: &str) -> Option<String> {
    let path = string.trim_matches('"');
    let path = path.strip_prefix("./").unwrap_or(path);
    let module = path.strip_suffix(".fn").unwrap_or(path).replace('/', ".");
    module.split('.').all(is_field_name).then_some(module)
}
