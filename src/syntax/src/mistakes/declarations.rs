//! Explains declarations that begin with a keyword of another language, such
//! as `let x = 1` and `struct Point {x: Nat}`.

use super::{Part, SyntaxError, Unexpected, commas, require, snake_case, suggestion};
use crate::lex::Kind::{
    Bar, CallParen, Colon, EffectIdent, Eq, Error, FatArrow, Ident, KwWhere, LBrace, LParen,
    TypeIdent, Wild,
};
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

/// Keywords that can be between an `export` or a `pub` and a name.
fn is_declarator(word: &str) -> bool {
    const TYPES: [&str; 9] = [
        "alias",
        "class",
        "data",
        "enum",
        "interface",
        "record",
        "struct",
        "trait",
        "type",
    ];
    const FUNCTIONS: &[&str] = &["async", "def", "fn", "func", "fun", "function"];
    const BINDINGS: &[&str] = &["const", "let", "static"];
    TYPES.contains(&word) || FUNCTIONS.contains(&word) || BINDINGS.contains(&word)
}

impl Unexpected<'_> {
    /// Explains a line such as `pub fn f(x)`, whose first word the parser read
    /// as a name. The token is that word or the one after it.
    pub(crate) fn declaration(&self) -> Option<SyntaxError> {
        let first = self.line;
        require(self.at <= first + 1 && self.begins_row(first) && self.kind_at(first) == Ident)?;
        let next = first + 1;
        let word = self.text_at(first);
        let is_alias = word == "type" && self.text_at(next) == "alias";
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
            "trait" | "interface" | "protocol" if self.kind_at(next) == TypeIdent => {
                fixes::name_bounds(self.text_at(next))
            }
            "module" | "mod" | "namespace" if self.kind_at(next).is_name() => {
                fixes::remove_module_name()
            }
            _ => return None,
        };
        let end = if is_alias { next + 1 } else { next };
        let keyword = self.part(first..end).span()?;
        let message = foreign::unknown_keyword(keyword.text(self.source), fix);
        Some(SyntaxError::new(keyword, message))
    }

    /// Returns the fix for `word` at the beginning of a line, where the token
    /// is after it.
    pub(super) fn declaration_keyword(&self, word: &str) -> Option<Fix> {
        let name = self.text(0);
        let is_value = matches!(self.kind(0), Ident | EffectIdent);
        let is_type = self.kind(0) == TypeIdent;
        let after = self.at + 1;
        Some(match word {
            "def" | "fn" | "func" | "fun" | "function" if is_value => self.function_at(self.at),
            "let" | "const" | "var" | "val" | "mut" => return self.binding_after_keyword(),
            "type" if is_type && !self.row_from(after).contains(Bar) => {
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
        let is_mutable = self.text(0) == "mut" && self.kind(1) == Ident;
        let first = self.at + usize::from(is_mutable);
        let bound = match self.kind_at(first) {
            Ident | EffectIdent => self.part(first..first + 1),
            LParen => self.group(first)?,
            TypeIdent if self.text_at(first + 1) != "(" => self.part(first..first + 1),
            _ => return None,
        };
        let is_name = bound.end == first + 1;
        let equals = match self.kind_at(bound.end) {
            Eq => Some(bound.end),
            Colon => self.row_from(bound.end - 1).find(Eq),
            _ if is_name && !is_mutable => return None,
            _ => None,
        };
        let lowercase;
        let written = if self.kind_at(first) == TypeIdent {
            lowercase = snake_case(self.text_at(first));
            &lowercase
        } else {
            bound.shown()?
        };
        let value = equals.and_then(|equals| self.value_after(equals));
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
        let has_in = (equals..self.row_from(equals).end).any(|at| self.text_at(at) == "in");
        (has_in && self.kind_at(name) == Ident).then(|| fixes::bind_in_block(self.bound_at(name)))
    }

    /// Returns the fix for `const f = (x) => x + 1`. `name` is `f`.
    fn arrow_function(&self, name: &str, equals: usize) -> Option<Fix> {
        let arrow = self.row_from(equals).find(FatArrow)?;
        let first = equals + 1;
        let parameters = match self.kind_at(first) {
            LParen if self.closing_of(first) == Some(arrow - 1) => {
                self.parameter_names(&self.members(first)?)?
            }
            Ident if first + 1 == arrow => self.text_at(first).to_owned(),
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
        let function = self.text_at(name);
        if function == "main" {
            return fixes::start_with_function("main!(host)", None);
        }
        let open = name + 1;
        let is_call = self.kind_at(open) == CallParen;
        let Some(parameters) = is_call.then(|| self.members(open)).flatten() else {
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
            let is_name = matches!(self.kind_at(parameter.first), Ident | Wild);
            is_name.then(|| self.text_at(parameter.first))
        });
        commas(names)
    }

    /// Returns `x + 1` for the `(` of `f(x) { x + 1 }`.
    fn braced_body(&self, open: usize) -> Option<String> {
        let row = self.row_from(self.closing_of(open)?);
        (row.first..row.end)
            .filter(|&at| self.kind_at(at) == LBrace)
            .find(|&at| self.closing_of(at) == Some(row.end - 1))
            .and_then(|brace| self.inside(brace)?.value())
    }

    /// Returns `A, B(b)` for `{A, B(b)}` and `= A | B b`, which begin at
    /// `first`.
    fn tags_from(&self, first: usize) -> Option<String> {
        let mut tags = match self.kind_at(first) {
            LBrace => self.members(first)?,
            Eq => {
                let row = self.row_from(first);
                require(self.kind_at(row.end) != Bar)?;
                self.part(first + 1..row.end).split(Bar)
            }
            _ => return None,
        };
        tags.retain(|tag| !tag.is_empty());
        require(!tags.is_empty())?;
        self.tags(tags)
    }

    pub(super) fn tags(&self, tags: Vec<Part<'_>>) -> Option<String> {
        suggestion(commas(tags.into_iter().map(|tag| self.tag(tag)))?)
    }

    /// Returns `Tag(a, b)` for `Tag(a, b)` and for `Tag a b`.
    fn tag(&self, tag: Part<'_>) -> Option<String> {
        let after = tag.first + 1;
        let has_rows = (after..tag.end).any(|at| self.begins_row(at));
        require(!tag.is_empty() && !has_rows && self.kind_at(tag.first) == TypeIdent)?;
        let is_call =
            self.kind_at(after) == CallParen && self.closing_of(after) == Some(tag.end - 1);
        if after == tag.end || is_call {
            return tag.shown().map(str::to_owned);
        }
        let fields = (after..tag.end)
            .map(|at| matches!(self.kind_at(at), TypeIdent | Ident).then(|| self.text_at(at)));
        let fields = commas(fields)?;
        Some(format!("{}({fields})", self.text_at(tag.first)))
    }

    /// Returns `x: Nat, y: Nat` for the brace of `{x: Nat, y: Nat}`. Each field
    /// can be on its own row.
    fn fields_in(&self, brace: usize) -> Option<String> {
        require(self.kind_at(brace) == LBrace)?;
        let fields = self.members(brace)?.into_iter().map(|field| {
            require(self.kinds(field.first) == [Ident, Colon] && !field.contains(Error))?;
            Some(field.shown()?.replace('<', "(").replace('>', ")"))
        });
        let fields = commas(fields)?;
        suggestion(fields).filter(|fields| !fields.is_empty())
    }

    /// Returns the fix `T : [A, B]` for `type T = …`, whose `T` is at `name`.
    fn type_named(&self, name: usize) -> Option<Fix> {
        require(self.kind_at(name) == TypeIdent)?;
        let meaning = (self.kind_at(name + 1) == Eq)
            .then(|| self.rest_of_row(name + 2))
            .flatten();
        Some(fixes::start_with_type(self.text_at(name), meaning))
    }

    /// Returns `f` for `async fn f(x)`, where `first` is the index of the
    /// `async`.
    pub(super) fn declared_name(&self, first: usize) -> Option<&str> {
        let row = self.row_from(first);
        let name = (row.first..row.end)
            .find(|&at| !is_declarator(self.text_at(at)) || !self.kind_at(at + 1).is_name())?;
        self.kind_at(name).is_name().then(|| self.text_at(name))
    }

    /// Returns `T` for the token after the `impl` of `impl T` and
    /// `impl Trait for T`.
    fn extended_type(&self, first: usize) -> Option<&str> {
        let row = self.row_from(first);
        let named = (row.first..row.end)
            .find(|&at| self.text_at(at) == "for")
            .map_or(first, |keyword| keyword + 1);
        (self.kind_at(named) == TypeIdent).then(|| self.text_at(named))
    }

    /// Explains `y * 2 where y = x + 1`, whose `where` is the token.
    pub(crate) fn binding_after_where(&self) -> Option<SyntaxError> {
        let binds = self.kind(0) == KwWhere
            && self.kind(1) == Ident
            && matches!(self.kind(2), Eq | CallParen);
        binds.then(|| {
            let fix = fixes::bind_in_block(self.bound_at(self.at + 1));
            self.here(foreign::unknown_keyword("where", fix))
        })
    }

    /// Returns `y = x + 1` for the `y` of `let y = x + 1 in y * 2`.
    pub(super) fn bound_at(&self, name: usize) -> Option<&str> {
        require(self.kind_at(name + 1) == Eq)?;
        let value = self.expression_from(name + 2)?;
        let end = (value.first..value.end)
            .find(|&at| self.text_at(at) == "in")
            .unwrap_or(value.end);
        self.part(name..end).shown()
    }
}
