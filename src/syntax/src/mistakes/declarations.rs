//! Explains declarations that begin with a keyword of another language, such
//! as `let x = 1` and `struct Point {x: Nat}`.

use super::Unexpected;
use crate::code::{Part, is_short, snake_case};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// Keywords that can be between an `export` or a `pub` and a name.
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

impl Unexpected<'_> {
    /// Explains a line such as `pub fn f(x)`, whose first word the parser read
    /// as a name. The token is that word or the one after it.
    pub(crate) fn declaration(&self) -> Option<SyntaxError> {
        let first = self.code.line;
        if self.at > first + 1
            || !self.code.begins_row(first)
            || self.code.kind_at(first) != Kind::Ident
        {
            return None;
        }
        let next = first + 1;
        let word = self.code.text_at(first);
        let is_alias = word == "type" && self.code.text_at(next) == "alias";
        let fix = match word {
            // In `let x = 1`, a newline and `in x`, the `in` begins a line of
            // its own.
            "in" => fixes::bind_in_block(None),
            _ if self.at == first => return None,
            _ if is_alias => self.type_named(next + 1)?,
            "pub" | "public" => fixes::export_names(self.declared_name(next)?),
            "impl" | "instance" | "extend" | "extension" => {
                fixes::define_methods(self.extended_type(next)?)
            }
            "trait" | "interface" | "protocol" if self.code.kind_at(next) == Kind::TypeIdent => {
                fixes::name_bounds(self.code.text_at(next))
            }
            "module" | "mod" | "namespace" if self.code.kind_at(next).is_name() => {
                fixes::remove_module_name()
            }
            _ => return None,
        };
        let end = if is_alias { next + 1 } else { next };
        let keyword = self.code.part(first..end).span()?;
        let message = foreign::unknown_keyword(keyword.text(self.code.source), fix);
        Some(SyntaxError::new(keyword, message))
    }

    /// Returns the fix for `word` at the beginning of a line, where the token
    /// is after it.
    pub(super) fn declaration_keyword(&self, word: &str) -> Option<Fix> {
        let name = self.text(0);
        let is_value = matches!(self.kind(0), Kind::Ident | Kind::EffectIdent);
        let is_type = self.kind(0) == Kind::TypeIdent;
        let after = self.at + 1;
        Some(match word {
            "def" | "fn" | "func" | "fun" | "function" if is_value => self.function_at(self.at),
            "let" | "const" | "var" | "val" | "mut" => return self.binding_after_keyword(),
            "type" if is_type && !self.code.row_from(after).contains(Kind::Bar) => {
                return self.type_named(self.at);
            }
            "type" | "data" | "enum" if is_type => {
                fixes::start_with_tags(name, self.tags_from(after).as_deref())
            }
            "struct" | "class" | "record" if is_type => {
                fixes::start_with_record(name, self.fields_in(after).as_deref())
            }
            "from" | "use" | "using" if is_value => self.import_after(self.at),
            "test" | "assert" | "it" if self.begins_test() => {
                fixes::write_expect(self.tested_condition().as_deref())
            }
            _ => return None,
        })
    }

    /// Returns the fix for `let x = …`, `let mut x = …`, `let x: T = …` and
    /// `let (a, b) = …`, whose `let` is before the token.
    fn binding_after_keyword(&self) -> Option<Fix> {
        let is_mutable = self.text(0) == "mut" && self.kind(1) == Kind::Ident;
        let first = self.at + usize::from(is_mutable);
        let bound = match self.code.kind_at(first) {
            Kind::Ident | Kind::EffectIdent => self.code.part(first..first + 1),
            Kind::LParen => self.code.group(first)?,
            Kind::TypeIdent if self.code.text_at(first + 1) != "(" => {
                self.code.part(first..first + 1)
            }
            _ => return None,
        };
        let is_name = bound.end == first + 1;
        let equals = match self.code.kind_at(bound.end) {
            Kind::Eq => Some(bound.end),
            Kind::Colon => self.code.row_from(bound.end - 1).find(Kind::Eq),
            _ if is_name && !is_mutable => return None,
            _ => None,
        };
        let lowercase;
        let written = if self.code.kind_at(first) == Kind::TypeIdent {
            lowercase = snake_case(self.code.text_at(first));
            &lowercase
        } else {
            bound.shown()?
        };
        let value = equals.and_then(|equals| self.code.value_after(equals));
        if let Some(fix) = equals.and_then(|equals| self.binding_with_in(first, equals)) {
            return Some(fix);
        }
        if value.is_none()
            && let Some(function) = equals.and_then(|equals| self.arrow_function(written, equals))
        {
            return Some(function);
        }
        Some(if is_name {
            fixes::start_with_name(written, value.as_deref())
        } else {
            fixes::start_with_pattern(written, value.as_deref())
        })
    }

    /// Returns the fix for `let y = x + 1 in y * 2`, where `name` is the index of
    /// the `y`.
    fn binding_with_in(&self, name: usize, equals: usize) -> Option<Fix> {
        let has_in =
            (equals..self.code.row_from(equals).end).any(|at| self.code.text_at(at) == "in");
        (has_in && self.code.kind_at(name) == Kind::Ident)
            .then(|| fixes::bind_in_block(self.bound_at(name)))
    }

    /// Returns the fix for `const f = (x) => x + 1`. `name` is `f`.
    fn arrow_function(&self, name: &str, equals: usize) -> Option<Fix> {
        let arrow = self.code.row_from(equals).find(Kind::FatArrow)?;
        let first = equals + 1;
        let parameters = match self.code.kind_at(first) {
            Kind::LParen if self.code.closing_of(first) == Some(arrow - 1) => {
                self.parameter_names(&self.code.members(first)?)?
            }
            Kind::Ident if first + 1 == arrow => self.code.text_at(first).to_owned(),
            _ => return None,
        };
        let body = self.body_from(arrow + 1);
        Some(fixes::start_with_function(
            &format!("{name}({parameters})"),
            body.as_deref(),
        ))
    }

    /// Returns the fix `f(x) -> x + 1` for the `f` of
    /// `fn f(x: Nat) -> Nat { x + 1 }`.
    fn function_at(&self, name: usize) -> Fix {
        let function = self.code.text_at(name);
        if function == "main" {
            return fixes::start_with_function("main!(host)", None);
        }
        let open = name + 1;
        let is_call = self.code.kind_at(open) == Kind::CallParen;
        let Some(parameters) = is_call.then(|| self.code.members(open)).flatten() else {
            return fixes::start_with_function(&format!("{function}(…)"), None);
        };
        let names = self.parameter_names(&parameters);
        let head = format!("{function}({})", names.as_deref().unwrap_or("…"));
        fixes::start_with_function(&head, self.braced_body(open).as_deref())
    }

    /// Returns `x, y` for the parameters `x: Nat, y: Nat`, and `None` if one is a
    /// pattern.
    fn parameter_names(&self, parameters: &[Part<'_>]) -> Option<String> {
        let names = parameters.iter().map(|parameter| {
            let is_name = matches!(self.code.kind_at(parameter.first), Kind::Ident | Kind::Wild);
            is_name.then(|| self.code.text_at(parameter.first))
        });
        Some(names.collect::<Option<Vec<_>>>()?.join(", "))
    }

    /// Returns `x + 1` for the `(` of `f(x) { x + 1 }`.
    fn braced_body(&self, open: usize) -> Option<String> {
        let row = self.code.row_from(self.code.closing_of(open)?);
        (row.first..row.end)
            .filter(|&at| self.code.kind_at(at) == Kind::LBrace)
            .find(|&at| self.code.closing_of(at) == Some(row.end - 1))
            .and_then(|brace| self.code.inside(brace)?.value())
    }

    /// Returns `A, B(b)` for `{A, B(b)}` and `= A | B b`, which begin at
    /// `first`.
    fn tags_from(&self, first: usize) -> Option<String> {
        let mut tags = match self.code.kind_at(first) {
            Kind::LBrace => self.code.members(first)?,
            Kind::Eq => {
                let row = self.code.row_from(first);
                if self.code.kind_at(row.end) == Kind::Bar {
                    return None;
                }
                self.code.part(first + 1..row.end).split(Kind::Bar)
            }
            _ => return None,
        };
        tags.retain(|tag| !tag.is_empty());
        let tags = tags.into_iter().map(|tag| self.tag(tag));
        let tags = tags.collect::<Option<Vec<_>>>()?.join(", ");
        (!tags.is_empty() && is_short(&tags)).then_some(tags)
    }

    /// Returns `Tag(a, b)` for `Tag(a, b)` and for `Tag a b`.
    pub(super) fn tag(&self, tag: Part<'_>) -> Option<String> {
        let after = tag.first + 1;
        let has_rows = (after..tag.end).any(|at| self.code.begins_row(at));
        if tag.is_empty() || has_rows || self.code.kind_at(tag.first) != Kind::TypeIdent {
            return None;
        }
        let is_call = self.code.kind_at(after) == Kind::CallParen
            && self.code.closing_of(after) == Some(tag.end - 1);
        if after == tag.end || is_call {
            return tag.shown().map(str::to_owned);
        }
        let fields = (after..tag.end).map(|at| {
            matches!(self.code.kind_at(at), Kind::TypeIdent | Kind::Ident)
                .then(|| self.code.text_at(at))
        });
        let fields = fields.collect::<Option<Vec<_>>>()?.join(", ");
        Some(format!("{}({fields})", self.code.text_at(tag.first)))
    }

    /// Returns `x: Nat, y: Nat` for the brace of `{x: Nat, y: Nat}`. Each field
    /// can be on its own row.
    fn fields_in(&self, brace: usize) -> Option<String> {
        if self.code.kind_at(brace) != Kind::LBrace {
            return None;
        }
        let fields = self.code.members(brace)?.into_iter().map(|field| {
            let is_field = self.code.kind_at(field.first) == Kind::Ident
                && self.code.kind_at(field.first + 1) == Kind::Colon
                && !field.contains(Kind::Error);
            let field = is_field.then(|| field.shown()).flatten()?;
            Some(field.replace('<', "(").replace('>', ")"))
        });
        let fields = fields.collect::<Option<Vec<_>>>()?.join(", ");
        (!fields.is_empty() && is_short(&fields)).then_some(fields)
    }

    /// Returns the fix `T : [A, B]` for `type T = …`, whose `T` is at `name`.
    fn type_named(&self, name: usize) -> Option<Fix> {
        if self.code.kind_at(name) != Kind::TypeIdent {
            return None;
        }
        let meaning = (self.code.kind_at(name + 1) == Kind::Eq)
            .then(|| self.code.rest_of_row(name + 2))
            .flatten();
        Some(fixes::start_with_type(self.code.text_at(name), meaning))
    }

    /// Returns `f` for `async fn f(x)`, where `first` is the index of the
    /// `async`.
    pub(super) fn declared_name(&self, first: usize) -> Option<&str> {
        let row = self.code.row_from(first);
        let name = (row.first..row.end).find(|&at| {
            !DECLARATORS.contains(&self.code.text_at(at)) || !self.code.kind_at(at + 1).is_name()
        })?;
        self.code
            .kind_at(name)
            .is_name()
            .then(|| self.code.text_at(name))
    }

    /// Returns `T` for the token after the `impl` of `impl T` and
    /// `impl Trait for T`.
    fn extended_type(&self, first: usize) -> Option<&str> {
        let row = self.code.row_from(first);
        let named = (row.first..row.end)
            .find(|&at| self.code.text_at(at) == "for")
            .map_or(first, |keyword| keyword + 1);
        (self.code.kind_at(named) == Kind::TypeIdent).then(|| self.code.text_at(named))
    }

    /// Explains `y * 2 where y = x + 1`, whose `where` is the token.
    pub(crate) fn binding_after_where(&self) -> Option<SyntaxError> {
        let binds = self.kind(0) == Kind::KwWhere
            && self.kind(1) == Kind::Ident
            && matches!(self.kind(2), Kind::Eq | Kind::CallParen);
        binds.then(|| {
            let fix = fixes::bind_in_block(self.bound_at(self.at + 1));
            self.here(foreign::unknown_keyword("where", fix))
        })
    }

    /// Returns `y = x + 1` for the `y` of `let y = x + 1 in y * 2`.
    pub(super) fn bound_at(&self, name: usize) -> Option<&str> {
        if self.code.kind_at(name + 1) != Kind::Eq {
            return None;
        }
        let value = self.code.expression_from(name + 2)?;
        let end = (value.first..value.end)
            .find(|&at| self.code.text_at(at) == "in")
            .unwrap_or(value.end);
        self.code.part(name..end).shown()
    }
}
