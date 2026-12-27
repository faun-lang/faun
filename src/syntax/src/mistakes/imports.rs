//! Explains imports and exports that are written as in other languages, such
//! as `import {a} from "./b"` and `use std::list`.

use super::records::is_field_name;
use super::{Kind, Message, Part, Span, SyntaxError, Unexpected, require, snake_case};
use crate::lex::Kind::{
    CallParen, Dot, Ident, KwExport, KwImport, LBrace, LParen, Slash, Star, TypeIdent,
};
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// The types that every file can use without an import.
const BUILT_IN: [&str; 12] = [
    "Bool", "Char", "F32", "F64", "Int", "List", "Nat", "Option", "Result", "Str", "String", "U8",
];

impl Unexpected<'_> {
    pub(super) fn import_mistake(&self, kind: Kind) -> Option<Message> {
        let follows_keyword = self.at == self.line + 1;
        match self.kind_at(self.line) {
            KwImport => self.imported_names(kind, follows_keyword),
            KwExport if follows_keyword && kind.is_name() => {
                let names = self.row().names();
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
        let names = || self.inside(self.at).and_then(Part::names);
        let module = |end: usize| self.module_before(end).unwrap_or("module");
        Some(match kind {
            LBrace if follows_keyword => {
                let module = self
                    .group(self.at)
                    .filter(|names| self.text_at(names.end) == "from")
                    .and_then(|names| self.rest_of_row(names.end + 1))
                    .and_then(module_of_path);
                foreign::import_without_module(module.as_deref(), names())
            }
            LBrace if self.kind(-1) == Dot => {
                foreign::import_with_dot(module(self.at - 1), names())
            }
            LParen | CallParen => foreign::import_in_parentheses(module(self.at), names()),
            Ident if self.text(0) == "as" && self.kind(1).is_name() => {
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
        self.part(self.line + 1..end).shown()
    }

    /// Returns the fix for `from a.b import c, d` and `use a`, whose `a` is at
    /// `first`.
    pub(super) fn import_after(&self, first: usize) -> Fix {
        let end = self.path_end(first);
        let module = match self.part(first..end).shown() {
            // Rust's standard library.
            Some("std") => "faun",
            module => module.unwrap_or("module"),
        };
        let names = (self.kind_at(end) == KwImport)
            .then(|| self.row_from(end))
            .and_then(|row| self.part(end + 1..row.end).names());
        fixes::import_names(module, names)
    }

    /// Explains `import Foo`, `import a.*`, `import ./a/b` and `import a b`.
    pub(super) fn unnamed_import(&self) -> Option<SyntaxError> {
        require(self.kind_at(self.line) == KwImport && self.opener().is_none())?;
        let first = self.line + 1;
        match self.kind(0) {
            TypeIdent if self.at == first => Some(self.import_of_type()),
            Star if self.kind(-1) == Dot => {
                let module = self.module_before(self.at - 1)?;
                Some(self.here(foreign::import_of_everything(module)))
            }
            Dot | Slash if self.at == first || self.touches_previous() => self.import_of_path(),
            kind if kind.is_name() && self.at > first && !self.begins_row(self.at) => {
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
        let string = self.group(self.at);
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
        let first = self.line + 1;
        let row = self.row_from(self.line);
        let end = (first + 1..row.end)
            .find(|&at| self.kind_at(at) == LBrace || !self.touches_next(at - 1));
        let path: Span = self.part(first..end.unwrap_or(row.end)).span()?;
        let module = path
            .text(self.source)
            .trim_start_matches(['.', '/'])
            .trim_end_matches(".fn")
            .replace('/', ".");
        let is_module = module.split('.').all(is_field_name);
        let names = end
            .filter(|&open| self.kind_at(open) == LBrace)
            .and_then(|open| self.inside(open)?.translated());
        let message = foreign::import_of_path(is_module.then_some(&module), names.as_deref());
        Some(SyntaxError::new(path, message))
    }

    /// Explains `import a.b c`, `import a.b.C` and `import a.b exposing (c)`.
    fn names_without_braces(&self) -> Option<SyntaxError> {
        require(self.text(0) != "as")?;
        if self.kind(-1) == Dot {
            let names = self.row().names();
            let module = self.module_before(self.at - 1)?;
            return Some(self.here(foreign::import_in_parentheses(module, names)));
        }
        let module = self.module_before(self.at)?;
        let names = if self.text(0) == "hiding" {
            None
        } else if self.kind(1).is_opening() {
            self.inside(self.at + 1)?.names()
        } else {
            let row = self.row_from(self.line);
            self.part(self.at..row.end).names()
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
