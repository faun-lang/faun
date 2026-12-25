//! Parses the `package`, `import` and `export` lines of a file.

use super::{Empty, Parsed, Parser, Spanned, name};
use crate::ast::{
    Dependency, Export, ExportsDecl, Exposure, HeaderDecl, HeaderField, HeaderKind, HeaderValue,
    ImportDecl, Imported, Run, Span,
};
use crate::lex::Kind;

impl Parser<'_> {
    pub(super) fn package(&mut self) -> Parsed<HeaderDecl> {
        let start = self.bump();
        self.expect(Kind::LBrace, "`{`")?;
        let fields = self
            .separated(
                Empty::Allowed,
                |kind| kind == Kind::Ident,
                "a name",
                Self::header_field,
            )?
            .items;
        let close = self.expect(Kind::RBrace, "`}`")?;
        Ok(HeaderDecl {
            span: start.span().through(close.span()),
            kind: HeaderKind::Package,
            fields: self.tree.run(&fields),
        })
    }

    fn header_field(&mut self) -> Parsed<HeaderField> {
        let named = self.bump();
        self.expect(Kind::Colon, "`:`")?;
        let Spanned { value, span: close } = if self.eat(Kind::LBrace).is_some() {
            let dependencies = self
                .separated(
                    Empty::Allowed,
                    |kind| kind == Kind::Ident,
                    "a name",
                    Self::dependency,
                )?
                .items;
            let close = self.expect(Kind::RBrace, "`}`")?;
            Spanned::new(
                HeaderValue::Packages(self.tree.run(&dependencies)),
                close.span(),
            )
        } else {
            self.note("`{`");
            let Spanned {
                value: text,
                span: close,
            } = self.text("a string")?;
            Spanned::new(HeaderValue::Text(text), close)
        };
        Ok(HeaderField {
            span: named.span().through(close),
            name: name(named),
            value,
        })
    }

    fn dependency(&mut self) -> Parsed<Dependency> {
        let named = self.bump();
        self.expect(Kind::Colon, "`:`")?;
        let Spanned {
            value: path,
            span: close,
        } = self.text("a path")?;
        Ok(Dependency {
            span: named.span().through(close),
            name: name(named),
            path,
        })
    }

    /// Parses a string without interpolations.
    fn text(&mut self, what: &'static str) -> Parsed<Spanned<Run<Span>>> {
        self.expect(Kind::StrStart, what)?;
        let mut text = Vec::new();
        while let Some(part) = self.eat(Kind::StrText) {
            text.push(part.span());
        }
        let close = self.expect(Kind::StrEnd, "the string's closing quote")?;
        Ok(Spanned::new(self.tree.run(&text), close.span()))
    }

    pub(super) fn import(&mut self) -> Parsed<ImportDecl> {
        let start = self.bump();
        let mut path = vec![name(self.expect(Kind::Ident, "a name")?)];
        while self.eat(Kind::Dot).is_some() {
            path.push(name(self.expect(Kind::Ident, "a name")?));
        }
        let Some(_) = self.eat(Kind::LBrace) else {
            let last = *path.last().expect("an import names at least one module");
            return Ok(ImportDecl {
                span: start.span().through(last.0),
                path: self.tree.run(&path),
                imported: Imported::Module,
            });
        };
        let exposures = self
            .separated(Empty::Allowed, Kind::is_name, "a name", |parser| {
                let exported = parser.bump();
                let constructors = parser.constructors()?;
                let local = match parser.eat(Kind::Colon) {
                    Some(_) => parser.any_name()?,
                    None => exported,
                };
                Ok(Exposure {
                    exported: name(exported),
                    local: name(local),
                    constructors,
                })
            })?
            .items;
        let close = self.expect(Kind::RBrace, "`}`")?;
        Ok(ImportDecl {
            span: start.span().through(close.span()),
            path: self.tree.run(&path),
            imported: Imported::Names(self.tree.run(&exposures)),
        })
    }

    pub(super) fn exports(&mut self) -> Parsed<ExportsDecl> {
        let start = self.bump();
        self.expect(Kind::LBrace, "`{`")?;
        let exports = self
            .separated(Empty::Allowed, Kind::is_name, "a name", |parser| {
                let exported = parser.bump();
                Ok(Export {
                    name: name(exported),
                    constructors: parser.constructors()?,
                })
            })?
            .items;
        let close = self.expect(Kind::RBrace, "`}`")?;
        Ok(ExportsDecl {
            span: start.span().through(close.span()),
            exports: self.tree.run(&exports),
        })
    }

    /// Returns whether `.*` follows, as in `import shapes {Shape.*}`. It imports
    /// the type's constructors as well.
    fn constructors(&mut self) -> Parsed<bool> {
        if self.eat(Kind::Dot).is_none() {
            return Ok(false);
        }
        self.expect(Kind::Star, "`*`")?;
        Ok(true)
    }
}
