//! Index clause heads, retaining token ranges instead of parsed bodies.
pub(crate) use crate::front::Data;
use faun_syntax::{
    ast::Item,
    lex::{
        self,
        Kind::{Arrow, CallParen, Comma, EffectIdent, Ident, RParen, TypeIdent, Wild},
        Token,
    },
};
use rustc_hash::FxHashMap;

pub(crate) struct Index<'a> {
    pub(crate) tokens: Vec<Token>,
    pub(crate) names: FxHashMap<&'a str, usize>,
    pub(crate) defs: Vec<Def>,
    pub(crate) data: Option<Data<'a>>,
}

#[derive(Clone, Copy)]
pub(crate) struct Def {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) arity: usize,
    pub(crate) second: usize, // second clause start, or zero
    pub(crate) result: usize, // first signature slot, or zero until called
}

pub(crate) fn index(source: &str) -> Option<Index<'_>> {
    let tokens = lex::lex(source).ok()?;
    let mut names = FxHashMap::default();
    let mut defs = Vec::<Def>::with_capacity(tokens.len() / 16);
    names.reserve(defs.capacity());
    let mut previous = "";
    for (i, token) in tokens.iter().enumerate() {
        if token.kind != Arrow {
            continue;
        }
        let next = head(&tokens[..i], tokens.len() - 1)?;
        let name = tokens[next.start].text(source);
        if let Some(def) = defs.last_mut() {
            if name == previous {
                (def.second == 0 && def.arity == next.arity).then_some(())?;
                def.second = next.start;
                continue;
            }
            def.end = next.start;
        }
        if names.insert(name, defs.len()).is_some() {
            return None;
        }
        defs.push(next);
        previous = name;
    }
    let first = defs.first()?.start;
    let data = if first == 0 {
        None
    } else {
        let end = usize::try_from(tokens[first].start).ok()?;
        Some(declaration(&source[..end])?)
    };
    Some(Index {
        tokens,
        names,
        defs,
        data,
    })
}

// The arrow distinguishes a definition from a call. Walk back over its
// parameter list, including any nested constructor patterns.
fn head(tokens: &[Token], end: usize) -> Option<Def> {
    let mut arity = 1;
    let mut depth = 0;
    for (i, token) in tokens.iter().enumerate().rev() {
        match token.kind {
            RParen => depth += 1,
            CallParen if depth == 1 => {
                let start = i.checked_sub(1)?;
                // Ordinary Faun functions need at least one argument.
                (tokens[i + 1].kind != RParen).then_some(())?;
                return matches!(tokens[start].kind, Ident | EffectIdent).then_some(Def {
                    start,
                    end,
                    arity,
                    second: 0,
                    result: 0,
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

fn declaration(source: &str) -> Option<Data<'_>> {
    let ast = faun_syntax::parse(source).ok()?;
    let [Item::Data(d)] = ast.items[..] else {
        return None;
    };
    Data::read(source, &ast.tree, 0, d).ok()
}

impl Index<'_> {
    // Uncalled functions must still parse. Validate just those ranges, without
    // retaining their syntax or introducing constraints for their callees.
    pub(super) fn check_unused(&self, source: &str) -> Option<()> {
        for group in self.defs.split(|d| d.result != 0).filter(|g| !g.is_empty()) {
            let start = usize::try_from(self.tokens[group.first()?.start].start).ok()?;
            let end = usize::try_from(self.tokens[group.last()?.end].start).ok()?;
            let ast = faun_syntax::parse(&source[start..end]).ok()?;
            if ast.items.len() != group.len()
                || !ast.items.iter().all(|item| matches!(item, Item::Clause(_)))
            {
                return None;
            }
        }
        Some(())
    }
}
