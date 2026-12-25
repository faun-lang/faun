use crate::code::{is_short, snake_case};
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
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

impl Unexpected<'_> {
    pub(super) fn declaration_keyword(&self, word: &str) -> Option<Fix> {
        let name = self.text(0);
        let is_value = matches!(self.kind(0), Some(Kind::Ident | Kind::EffectIdent));
        let is_type = self.kind(0) == Some(Kind::TypeIdent);
        Some(match word {
            "def" | "fn" | "func" | "fun" | "function" if is_value => self.function_after(self.at),
            "let" | "const" | "var" | "val" | "mut" => return self.binding_after_keyword(),
            "type" if is_type && self.code.expression_like(self.at + 1, Kind::Bar) => {
                fixes::start_with_tags(name, self.tags_after(self.at + 1).as_deref())
            }
            "type" if is_type => return self.type_named(self.at),
            "data" | "enum" if is_type => {
                fixes::start_with_tags(name, self.tags_after(self.at + 1).as_deref())
            }
            "struct" | "class" | "record" if is_type => {
                fixes::start_with_record(name, self.fields_after(self.at + 1).as_deref())
            }
            "from" | "use" | "using" if is_value => self.import_after(self.at),
            "test" | "assert" | "it" if self.begins_test() => {
                fixes::write_expect(self.tested_condition().as_deref())
            }
            _ => return None,
        })
    }

    /// `let x = …`, `let mut x = …`, `let x: T = …` or `let (a, b) = …`.
    fn binding_after_keyword(&self) -> Option<Fix> {
        let skips = usize::from(self.text(0) == "mut" && self.kind(1) == Some(Kind::Ident));
        let name = self.at + skips;
        let end = match self.code.kind_at(name) {
            Kind::Ident | Kind::EffectIdent => name,
            Kind::LParen => self.code.closing_of(name)?,
            Kind::TypeIdent if self.code.text_at(name + 1) != "(" => name,
            _ => return None,
        };
        let equals = match self.code.kind_at(end + 1) {
            Kind::Eq => Some(end + 1),
            Kind::Colon => {
                (end + 1..self.code.row_end(end)).find(|&at| self.code.kind_at(at) == Kind::Eq)
            }
            _ if end > name => None,
            _ if skips == 0 => return None,
            _ => None,
        };
        let value = equals.and_then(|equals| self.code.value_after(equals));
        let lowercase = snake_case(self.code.text_at(name));
        let bound = match self.code.kind_at(name) {
            Kind::TypeIdent => &lowercase,
            _ => self.code.shown(name, end)?,
        };
        if value.is_none()
            && let Some(function) = equals.and_then(|equals| self.arrow_function(bound, equals))
        {
            return Some(function);
        }
        Some(if end == name {
            fixes::start_with_name(bound, value.as_deref())
        } else {
            fixes::start_with_pattern(bound, value.as_deref())
        })
    }

    /// `const f = (x) => x + 1`, where `name` is `f`.
    fn arrow_function(&self, name: &str, equals: usize) -> Option<Fix> {
        let arrow = (equals..self.code.row_end(equals))
            .find(|&at| self.code.kind_at(at) == Kind::FatArrow)?;
        let [(first, _)] = self.code.split(equals + 1, arrow, Kind::Comma)[..] else {
            return None;
        };
        let parameters = match self.code.kind_at(first) {
            Kind::LParen if self.code.closing_of(first) == Some(arrow - 1) => {
                self.code.inside(first)
            }
            Kind::Ident if first + 1 == arrow => Some(self.code.text_at(first).to_owned()),
            _ => None,
        }?;
        let body = self.code.value_after(arrow);
        Some(fixes::start_with_function(
            &format!("{name}({parameters})"),
            body.as_deref(),
        ))
    }

    /// The function that begins at `name`, with only its parameters' names, and
    /// its body where that is on its row.
    fn function_after(&self, name: usize) -> Fix {
        let function = self.code.text_at(name);
        let open = name + 1;
        let end = (self.code.kind_at(open) == Kind::CallParen)
            .then(|| self.code.closing_of(open))
            .flatten();
        if function == "main" {
            return fixes::start_with_function("main!(host)", None);
        }
        let Some(end) = end else {
            return fixes::start_with_function(&format!("{function}(…)"), None);
        };
        let names: Vec<&str> = self
            .code
            .split(open + 1, end, Kind::Comma)
            .into_iter()
            .filter(|&(first, last)| first < last)
            .map(|(first, _)| self.code.text_at(first))
            .collect();
        let head = format!("{function}({})", names.join(", "));
        let row_end = self.code.row_end(end);
        let body = (end..row_end)
            .find(|&at| {
                self.code.kind_at(at) == Kind::LBrace
                    && self.code.closing_of(at) == Some(row_end - 1)
            })
            .and_then(|open| self.code.value_between(open, row_end - 1));
        fixes::start_with_function(&head, body.as_deref())
    }

    /// `A, B` for `{ A, B }`, `= A | B` or `= A of a | B` after a type's name.
    fn tags_after(&self, first: usize) -> Option<String> {
        let (from, to, separator) = match self.code.kind_at(first) {
            Kind::LBrace => (first + 1, self.code.closing_of(first)?, Kind::Comma),
            Kind::Eq => (first + 1, self.code.row_end(first), Kind::Bar),
            _ => return None,
        };
        let tags = self
            .code
            .split(from, to, separator)
            .into_iter()
            .filter(|&(first, end)| first < end)
            .map(|(first, end)| self.tag(first, end))
            .collect::<Option<Vec<_>>>()?;
        let tags = tags.join(", ");
        (!tags.is_empty() && is_short(&tags)).then_some(tags)
    }

    /// A tag as written, or `Tag(a, b)` for `Tag a b`.
    pub(super) fn tag(&self, first: usize, end: usize) -> Option<String> {
        if self.code.kind_at(first) != Kind::TypeIdent {
            return None;
        }
        let name = self.code.text_at(first);
        let is_whole = first + 1 == end
            || self.code.kind_at(first + 1) == Kind::CallParen
                && self.code.closing_of(first + 1) == Some(end - 1);
        if is_whole {
            return self.code.shown(first, end - 1).map(str::to_owned);
        }
        let are_names = (first + 1..end)
            .all(|at| matches!(self.code.kind_at(at), Kind::TypeIdent | Kind::Ident));
        let fields: Vec<&str> = (first + 1..end).map(|at| self.code.text_at(at)).collect();
        are_names.then(|| format!("{name}({})", fields.join(", ")))
    }

    /// The fields in the braces after a type's name, on any number of rows.
    fn fields_after(&self, open: usize) -> Option<String> {
        if self.code.kind_at(open) != Kind::LBrace {
            return None;
        }
        let close = self.code.closing_of(open)?;
        let fields = self
            .code
            .split(open + 1, close, Kind::Comma)
            .into_iter()
            .filter(|&(first, end)| first < end)
            .map(|(first, end)| {
                let is_field = self.code.kind_at(first) == Kind::Ident
                    && self.code.kind_at(first + 1) == Kind::Colon
                    && !(first..end).any(|at| self.code.kind_at(at) == Kind::Error);
                is_field.then(|| self.code.shown(first, end - 1)).flatten()
            })
            .collect::<Option<Vec<_>>>()?
            .join(", ");
        (!fields.is_empty() && is_short(&fields)).then_some(fields)
    }

    /// Reports a declaration by the keyword it begins with, where the parser
    /// read that keyword as a name.
    pub(crate) fn declaration(&self) -> Option<SyntaxError> {
        if self.at > self.code.line + 1
            || !self.code.is_first_on_line(self.code.tokens[self.code.line])
        {
            return None;
        }
        let first = self.code.line;
        let word = self.code.text_at(first);
        if self.code.kind_at(first) != Kind::Ident {
            return None;
        }
        let mut last = first;
        let next = self.code.text_at(first + 1);
        let fix = match word {
            // `let` on a line of its own ends at this line.
            "in" if self.code.is_first_on_line(self.code.tokens[first]) => {
                fixes::bind_in_block(None)
            }
            _ if self.at == first => return None,
            "type" if next == "alias" => {
                last = first + 1;
                self.type_named(first + 2)?
            }
            "pub" | "public" => fixes::export_names(self.declared_name(first + 1)?),
            "impl" | "instance" | "extend" | "extension" => {
                fixes::define_methods(self.extended_type(first + 1)?)
            }
            "trait" | "interface" | "protocol"
                if self.code.kind_at(first + 1) == Kind::TypeIdent =>
            {
                fixes::name_bounds(next)
            }
            "module" | "mod" | "namespace" if self.code.kind_at(first + 1).is_name() => {
                fixes::remove_module_name()
            }
            _ => return None,
        };
        Some(SyntaxError::new(
            self.code.span_of(first, last)?,
            foreign::unknown_keyword(&self.source_of(first, last)?, fix),
        ))
    }

    fn source_of(&self, first: usize, last: usize) -> Option<String> {
        Some(
            self.code
                .span_of(first, last)?
                .text(self.code.source)
                .to_owned(),
        )
    }

    /// `T = meaning`, whose name is at `name`.
    fn type_named(&self, name: usize) -> Option<Fix> {
        if self.code.kind_at(name) != Kind::TypeIdent {
            return None;
        }
        let meaning = (self.code.kind_at(name + 1) == Kind::Eq)
            .then(|| self.code.rest_of_row(name + 2))
            .flatten();
        Some(fixes::start_with_type(self.code.text_at(name), meaning))
    }

    /// The name that a declaration at `first` declares, past its keywords.
    pub(super) fn declared_name(&self, first: usize) -> Option<&str> {
        let name = (first..self.code.row_end(first)).find(|&at| {
            !DECLARATORS.contains(&self.code.text_at(at)) || !self.code.kind_at(at + 1).is_name()
        })?;
        self.code
            .kind_at(name)
            .is_name()
            .then(|| self.code.text_at(name))
    }

    /// `T` of `impl T` and of `impl Trait for T`.
    fn extended_type(&self, first: usize) -> Option<&str> {
        let named = (first..self.code.row_end(first))
            .find(|&at| self.code.text_at(at) == "for")
            .map_or(first, |keyword| keyword + 1);
        (self.code.kind_at(named) == Kind::TypeIdent).then(|| self.code.text_at(named))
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
    pub(super) fn bound_at(&self, name: usize) -> Option<&str> {
        let end = self.code.expression_end(name + 2)?;
        let last = (name + 2..=end)
            .find(|&at| self.code.text_at(at) == "in")
            .map_or(end, |keyword| keyword - 1);
        (self.code.kind_at(name + 1) == Kind::Eq)
            .then(|| self.code.shown(name, last))
            .flatten()
    }
}
