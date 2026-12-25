//! Explains imports and exports that are written as in other languages, such
//! as `import {a} from "./b"` and `use std::list`.

use super::Unexpected;
use super::records::is_field_name;
use crate::ast::Span;
use crate::code::{Part, snake_case};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// The types that every file can use without an import.
const BUILT_IN: [&str; 12] = [
    "Bool", "Char", "F32", "F64", "Int", "List", "Nat", "Option", "Result", "Str", "String", "U8",
];

impl Unexpected<'_> {
    pub(super) fn import_mistake(&self, kind: Kind) -> Option<Message> {
        let follows_keyword = self.at == self.code.line + 1;
        match self.code.kind_at(self.code.line) {
            Kind::KwImport => self.imported_names(kind, follows_keyword),
            Kind::KwExport if follows_keyword && kind.is_name() => {
                let names = self.code.row_from(self.at).names();
                Some(match names {
                    Some(names) => foreign::export_without_braces(Some(names)),
                    None => foreign::export_of_definition(self.declared_name(self.at)?),
                })
            }
            _ => None,
        }
    }

    /// Explains `import {a} from "./b"`, `import b.{a}`, `import b(a)`,
    /// `import b as c` and `import b {a as c}`.
    fn imported_names(&self, kind: Kind, follows_keyword: bool) -> Option<Message> {
        let names = || self.code.inside(self.at).and_then(Part::names);
        let module = |end: usize| self.module_before(end).unwrap_or("module");
        Some(match kind {
            Kind::LBrace if follows_keyword => {
                let module = self
                    .code
                    .group(self.at)
                    .filter(|names| self.code.text_at(names.end) == "from")
                    .and_then(|names| self.code.rest_of_row(names.end + 1))
                    .and_then(module_of_path);
                foreign::import_without_module(module.as_deref(), names())
            }
            Kind::LBrace if self.kind(-1) == Kind::Dot => {
                foreign::import_with_dot(module(self.at - 1), names())
            }
            Kind::LParen | Kind::CallParen => {
                foreign::import_in_parentheses(module(self.at), names())
            }
            Kind::Ident if self.text(0) == "as" && self.kind(1).is_name() => {
                if self.opener().is_some() {
                    foreign::imported_name_with_as(self.text(-1), self.text(1))
                } else {
                    foreign::import_with_as(module(self.at))
                }
            }
            _ => return None,
        })
    }

    fn module_before(&self, end: usize) -> Option<&str> {
        self.code.part(self.code.line + 1..end).shown()
    }

    /// Returns the fix for `from a.b import c, d` and `use a`, whose `a` is at
    /// `first`.
    pub(super) fn import_after(&self, first: usize) -> Fix {
        let mut end = first + 1;
        while self.code.kind_at(end) == Kind::Dot && self.code.kind_at(end + 1) == Kind::Ident {
            end += 2;
        }
        let module = match self.code.part(first..end).shown() {
            // Rust's standard library.
            Some("std") => "faun",
            module => module.unwrap_or("module"),
        };
        let names = (self.code.kind_at(end) == Kind::KwImport)
            .then(|| self.code.row_from(end))
            .and_then(|row| self.code.part(end + 1..row.end).names());
        fixes::import_names(module, names)
    }

    /// Explains `import Foo`, `import a.*`, `import ./a/b` and `import a b`.
    pub(super) fn unnamed_import(&self) -> Option<SyntaxError> {
        if self.code.kind_at(self.code.line) != Kind::KwImport || self.opener().is_some() {
            return None;
        }
        let first = self.code.line + 1;
        match self.kind(0) {
            Kind::TypeIdent if self.at == first => Some(self.import_of_type()),
            Kind::Star if self.kind(-1) == Kind::Dot => {
                let module = self.module_before(self.at - 1)?;
                Some(self.here(foreign::import_of_everything(module)))
            }
            Kind::Dot | Kind::Slash if self.at == first || self.touches_previous() => {
                self.import_of_path()
            }
            kind if kind.is_name() && self.at > first && !self.code.begins_row(self.at) => {
                self.names_without_braces()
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
        self.here(message)
    }

    /// Explains `import "./a/b.fn"`, whose string begins at the token.
    pub(super) fn import_of_string(&self) -> SyntaxError {
        let string = self.code.group(self.at);
        let module = string.and_then(Part::shown).and_then(module_of_path);
        SyntaxError::new(
            string
                .and_then(Part::span)
                .unwrap_or_else(|| self.span(0, 0)),
            foreign::import_of_string(module.as_deref()),
        )
    }

    /// Explains `import ./a/b.fn {c}`.
    fn import_of_path(&self) -> Option<SyntaxError> {
        let first = self.code.line + 1;
        let row = self.code.row_from(self.code.line);
        let end = (first + 1..row.end)
            .find(|&at| self.code.kind_at(at) == Kind::LBrace || !self.code.touches_next(at - 1));
        let path: Span = self.code.part(first..end.unwrap_or(row.end)).span()?;
        let module = path
            .text(self.code.source)
            .trim_start_matches(['.', '/'])
            .trim_end_matches(".fn")
            .replace('/', ".");
        let is_module = module.split('.').all(is_field_name);
        let names = end
            .filter(|&open| self.code.kind_at(open) == Kind::LBrace)
            .and_then(|open| self.code.inside(open)?.translated());
        let message = foreign::import_of_path(is_module.then_some(&module), names.as_deref());
        Some(SyntaxError::new(path, message))
    }

    /// Explains `import a.b c`, `import a.b.C` and `import a.b exposing (c)`.
    fn names_without_braces(&self) -> Option<SyntaxError> {
        if self.text(0) == "as" {
            return None;
        }
        if self.kind(-1) == Kind::Dot {
            let names = self.code.row_from(self.at).names();
            let module = self.module_before(self.at - 1)?;
            return Some(self.here(foreign::import_in_parentheses(module, names)));
        }
        let module = self.module_before(self.at)?;
        let names = if self.text(0) == "hiding" {
            None
        } else if self.kind(1).is_opening() {
            self.code.inside(self.at + 1)?.names()
        } else {
            let row = self.code.row_from(self.code.line);
            self.code.part(self.at..row.end).names()
        };
        Some(self.here(foreign::import_in_parentheses(module, names)))
    }
}

/// Returns `a.b` for `"./a/b.fn"`.
fn module_of_path(string: &str) -> Option<String> {
    let path = string.trim_matches('"');
    let path = path.strip_prefix("./").unwrap_or(path);
    let module = path.strip_suffix(".fn").unwrap_or(path).replace('/', ".");
    module.split('.').all(is_field_name).then_some(module)
}
