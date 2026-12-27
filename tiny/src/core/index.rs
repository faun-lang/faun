//! Index clause heads, retaining token ranges instead of parsed bodies.
mod signature;

pub(crate) use crate::front::Data;
use faun_syntax::lex::Kind::{
    Arrow, CallParen, Colon, Comma, EffectIdent, Ident, KwIf, Number, RBracket, RParen, TypeIdent,
    Wild,
};
use faun_syntax::{ast::Item, lex::Token};
use rustc_hash::FxHashMap;
pub(crate) use signature::{Signature, Type};
use std::cell::OnceCell;

#[derive(Default)]
pub(crate) struct Index<'a> {
    pub(crate) source: &'a str,
    pub(crate) base: usize,
    pub(crate) tokens: Vec<Token>,
    pub(crate) names: FxHashMap<&'a str, usize>,
    pub(crate) defs: Vec<Def>,
    pub(crate) data: Option<Data<'a>>,
    signatures: Vec<(usize, OnceCell<Option<Signature>>)>,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Def {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) arity: usize,
    pub(crate) second: usize,    // second clause start, or zero
    pub(crate) signature: usize, // signature index plus one, or zero
}

pub(crate) fn index(source: &str, tokens: Vec<Token>, base: usize) -> Result<Index<'_>, String> {
    let capacity = tokens.len() / 16;
    let mut file = Index {
        source,
        base,
        tokens,
        ..Index::default()
    };
    file.names.reserve(capacity);
    file.defs.reserve(capacity);
    let mut signature = None;
    for i in 1..file.tokens.len() {
        let prev = file.tokens[i - 1].kind;
        match file.tokens[i].kind {
            Colon if prev == Ident => signature = Some(i - 1),
            Arrow | KwIf if prev == RParen => {
                // A parenthesized type before an arrow has no clause head.
                if let Some(d) = head(&file.tokens[..i], file.tokens[i].kind == KwIf) {
                    file.declare(d, signature.take())?;
                }
            }
            _ => {}
        }
    }
    if signature.is_some() {
        return Err("signature without a definition".into());
    }
    if file.defs.is_empty() && file.tokens.len() != 1 {
        return Err("unsupported declaration".into());
    }
    Ok(file)
}

// Walk back over the parameter list, including constructor patterns.
fn head(tokens: &[Token], guard: bool) -> Option<Def> {
    let mut arity = 1;
    let mut depth = 0;
    for (i, token) in tokens.iter().enumerate().rev() {
        match token.kind {
            RParen => depth += 1,
            CallParen if depth == 1 => {
                let start = i.checked_sub(1)?;
                // In `then f(x) if ...`, the call belongs to the previous
                // guard. A new head can only follow a complete expression.
                if guard && start > 0 {
                    let prev = tokens[start - 1].kind;
                    matches!(prev, Ident | TypeIdent | Number | RParen | RBracket).then_some(())?;
                }
                (tokens[i + 1].kind != RParen).then_some(())?;
                return matches!(tokens[start].kind, Ident | EffectIdent).then_some(Def {
                    start,
                    arity,
                    ..Def::default()
                });
            }
            Comma if depth == 1 && tokens[i + 1].kind != RParen => arity += 1,
            CallParen if depth > 1 => depth -= 1,
            Ident | TypeIdent | Wild | Comma if depth > 0 => {}
            _ => break,
        }
    }
    None
}

impl<'a> Index<'a> {
    pub(crate) fn text(&self, start: usize, end: usize) -> &'a str {
        let first = self.tokens[start].span();
        first.through(self.tokens[end - 1].span()).text(self.source)
    }

    fn declare(&mut self, mut d: Def, signature: Option<usize>) -> Result<(), String> {
        let name = self.tokens[d.start].text(self.source);
        let first = signature.unwrap_or(d.start);
        if let Some(prev) = self.defs.last_mut() {
            if self.tokens[prev.start].text(self.source) == name {
                (signature.is_none()
                    && prev.second == 0
                    && prev.arity == d.arity
                    && self.tokens[prev.start + 2].kind == TypeIdent)
                    .then_some(())
                    .ok_or_else(|| format!("duplicate or incompatible clause for {name}"))?;
                prev.second = d.start;
                return Ok(());
            }
            prev.end = first;
        } else if first > 0 {
            let text = self.text(0, first);
            let ast = faun_syntax::parse(text).map_err(|_| "unsupported declaration")?;
            let [Item::Data(decl)] = ast.items[..] else {
                return Err("expected one data declaration".into());
            };
            self.data = Some(Data::read(text, &ast.tree, decl)?);
        }
        if let Some(start) = signature {
            (start + 2 < d.start && self.tokens[start].text(self.source) == name)
                .then_some(())
                .ok_or_else(|| format!("signature does not match {name}"))?;
            self.signatures.push((start, OnceCell::new()));
            d.signature = self.signatures.len();
        }
        let id = self.base + self.defs.len();
        if self.names.insert(name, id).is_some() {
            return Err(format!("duplicate definition of {name}"));
        }
        d.end = self.tokens.len() - 1;
        self.defs.push(d);
        Ok(())
    }

    // Check syntax on uncalled bodies, leaving their types unconstrained.
    pub(super) fn check_unused(&self, visited: &[usize]) -> Option<()> {
        let mut i = 0;
        while let Some(first) = self.defs.get(i) {
            if visited[self.base + i] != 0 {
                i += 1;
                continue;
            }
            let begin = i;
            while i < self.defs.len() && visited[self.base + i] == 0 {
                i += 1;
            }
            let group = &self.defs[begin..i];
            let start = if first.signature == 0 {
                first.start
            } else {
                self.signatures[first.signature - 1].0
            };
            let ast = faun_syntax::parse(self.text(start, group.last()?.end)).ok()?;
            let mut items = ast
                .items
                .iter()
                .filter(|i| !matches!(i, Item::Import(_) | Item::Exports(_)));
            for d in group {
                if d.signature != 0 {
                    let Item::Signature(sig) = items.next()? else {
                        return None;
                    };
                    d.check(*sig)?;
                }
                for _ in 0..=usize::from(d.second != 0) {
                    matches!(items.next()?, Item::Clause(_)).then_some(())?;
                }
            }
            items.next().is_none().then_some(())?;
        }
        Some(())
    }
}
