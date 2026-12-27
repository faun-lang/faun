//! Parses the `package`, `import` and `export` lines of a file.

use super::{Empty, Parsed, Parser, name};
use crate::ast::{
    Dependency, Export, ExportsDecl, Exposure, HeaderDecl, HeaderField, HeaderKind, HeaderValue,
    ImportDecl, Imported, Pooled, Run, Span,
};
use crate::lex::Kind;

impl Parser<'_> {
    fn braced<T: Pooled>(
        &mut self,
        begins: fn(Kind) -> bool,
        item: fn(&mut Self) -> Parsed<T>,
    ) -> Parsed<Run<T>> {
        self.expect(Kind::LBrace, "`{`")?;
        let mut items = Vec::new();
        self.listed(Empty::Allowed, begins, "a name", |parser| {
            items.push(item(parser)?);
            Ok(())
        })?;
        self.expect(Kind::RBrace, "`}`")?;
        Ok(self.tree.run(&items))
    }

    pub(super) fn package(&mut self) -> Parsed<HeaderDecl> {
        let start = self.bump();
        let fields = self.braced(|k| k == Kind::Ident, Self::header_field)?;
        Ok(HeaderDecl {
            span: start.span().through(self.last_span()),
            kind: HeaderKind::Package,
            fields,
        })
    }

    fn header_field(&mut self) -> Parsed<HeaderField> {
        let named = self.bump();
        self.expect(Kind::Colon, "`:`")?;
        let value = if self.peek() == Kind::LBrace {
            HeaderValue::Packages(self.braced(|k| k == Kind::Ident, Self::dependency)?)
        } else {
            self.note("`{`");
            HeaderValue::Text(self.text("a string")?)
        };
        Ok(HeaderField {
            span: named.span().through(self.last_span()),
            name: name(named),
            value,
        })
    }

    fn dependency(&mut self) -> Parsed<Dependency> {
        let named = self.bump();
        self.expect(Kind::Colon, "`:`")?;
        let path = self.text("a path")?;
        Ok(Dependency {
            span: named.span().through(self.last_span()),
            name: name(named),
            path,
        })
    }

    /// Parses a string without interpolations.
    fn text(&mut self, what: &'static str) -> Parsed<Run<Span>> {
        self.expect(Kind::StrStart, what)?;
        let mut text = Vec::new();
        while let Some(part) = self.eat(Kind::StrText) {
            text.push(part.span());
        }
        self.expect(Kind::StrEnd, "the string's closing quote")?;
        Ok(self.tree.run(&text))
    }

    pub(super) fn import(&mut self) -> Parsed<ImportDecl> {
        let start = self.bump();
        let mut path = vec![name(self.expect(Kind::Ident, "a name")?)];
        while self.eat(Kind::Dot).is_some() {
            path.push(name(self.expect(Kind::Ident, "a name")?));
        }
        let imported = if self.peek() == Kind::LBrace {
            Imported::Names(self.braced(Kind::is_name, Self::exposure)?)
        } else {
            Imported::Module
        };
        Ok(ImportDecl {
            span: start.span().through(self.last_span()),
            path: self.tree.run(&path),
            imported,
        })
    }

    fn exposure(&mut self) -> Parsed<Exposure> {
        let Export {
            name: exported,
            constructors,
        } = self.export()?;
        let local = if self.eat(Kind::Colon).is_some() {
            name(self.any_name()?)
        } else {
            exported
        };
        Ok(Exposure {
            exported,
            local,
            constructors,
        })
    }

    pub(super) fn exports(&mut self) -> Parsed<ExportsDecl> {
        let start = self.bump();
        let exports = self.braced(Kind::is_name, Self::export)?;
        Ok(ExportsDecl {
            span: start.span().through(self.last_span()),
            exports,
        })
    }

    fn export(&mut self) -> Parsed<Export> {
        let name = name(self.bump());
        let constructors = self.eat(Kind::Dot).is_some();
        if constructors {
            self.expect(Kind::Star, "`*`")?;
        }
        Ok(Export { name, constructors })
    }
}
