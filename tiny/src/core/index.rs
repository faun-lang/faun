//! Index clause heads, retaining token ranges instead of parsed bodies.
use crate::check::Ty;
mod peano;
mod sequence;
mod signature;

pub(crate) use crate::front::Data;
use faun_syntax::lex::Kind::{
    Arrow, CallParen, Colon, Comma, EffectIdent, Eq, Ident, KwExpect, KwIf, KwWhere, LBrace,
    LBracket, Number, RBracket, RParen, TypeIdent, Wild,
};
use faun_syntax::{
    Module,
    ast::{Clause, ExprKind, Item, Pattern, SignatureDecl},
    lex::Token,
};
use rustc_hash::FxHashMap;
pub(crate) use signature::{Signature, Type};
use std::{borrow::Cow, path::Path};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct DefId(u32);

impl DefId {
    pub(crate) fn new(i: usize) -> Option<Self> {
        u32::try_from(i).ok().map(Self)
    }
    pub(crate) const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Default)]
pub(crate) struct Index<'a> {
    pub(crate) source: &'a str,
    pub(crate) base: usize,
    pub(crate) tokens: Cow<'a, [Token]>,
    pub(crate) names: FxHashMap<&'a str, DefId>,
    pub(crate) defs: Vec<Def>,
    pub(crate) data: Option<Data<'a>>,
    pub(crate) natural: Option<peano::Natural<'a>>,
    pub(crate) record: Option<&'a str>,
    pub(crate) fields: Vec<(&'a str, Ty)>,
    signatures: Vec<Type>,
    validated: bool,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Def {
    pub(crate) matched: bool,
    pub(crate) op: Option<crate::facts::Op>,
    start: u32,
    end: u32,
    arity: u16,
    second: u32,               // second constructor clause, or zero
    pub(crate) signature: u32, // signature index plus one, or zero
}

impl Def {
    pub(crate) const fn start(self) -> usize {
        self.start as usize
    }
    pub(crate) const fn end(self) -> usize {
        self.end as usize
    }
    pub(crate) const fn second(self) -> usize {
        self.second as usize
    }
    pub(crate) const fn arity(self) -> usize {
        self.arity as usize
    }
}

// A file with more than simple heads can use the full parser.
pub(crate) fn index<'a>(source: &'a str, tokens: &'a [Token], base: usize) -> Option<Index<'a>> {
    let mut file = Index::new(source, tokens, base);
    let mut signature = None;
    let mut guarded = false;
    for i in 1..file.tokens.len() {
        let prev = file.tokens[i - 1].kind;
        match file.tokens[i].kind {
            Colon if prev == Ident => signature = Some(i - 1),
            Colon if i != 1 => return None,
            Eq | KwExpect | KwWhere | LBrace => return None,
            LBracket if prev == CallParen => return None,
            Arrow | KwIf if prev == RParen => {
                // A parenthesized type before an arrow has no clause head.
                if let Some(d) = head(&file.tokens[..i], file.tokens[i].kind == KwIf) {
                    file.declare(d, signature.take(), guarded).ok()?;
                    guarded = file.tokens[i].kind == KwIf;
                } else if file.tokens[i].kind == Arrow && signature.is_none() {
                    return None;
                }
            }
            _ => {}
        }
    }
    if signature.is_some() || file.defs.is_empty() && file.tokens.len() > 1 {
        return None;
    }
    Some(file)
}

// Walk back over the parameter list, including constructor patterns.
fn head(tokens: &[Token], guard: bool) -> Option<Def> {
    let mut arity = 1u16;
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
                    start: start.try_into().ok()?,
                    arity,
                    ..Def::default()
                });
            }
            Comma if depth == 1 && tokens[i + 1].kind != RParen => arity = arity.checked_add(1)?,
            CallParen | faun_syntax::lex::Kind::LParen if depth > 1 => depth -= 1,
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

    fn new(source: &'a str, tokens: &'a [Token], base: usize) -> Self {
        let mut file = Self {
            source,
            base,
            tokens: tokens.into(),
            ..Self::default()
        };
        file.names.reserve(tokens.len() / 16);
        file.defs.reserve(tokens.len() / 16);
        file
    }

    pub(crate) fn parsed(
        source: &'a str,
        tokens: &'a [Token],
        base: usize,
        module: Option<&Module>,
        path: &Path,
    ) -> Result<Self, String> {
        let mut file = Self::new(source, tokens, base);
        file.validated = true;
        let mut cursor = 0;
        let mut result = Ok(());
        let callbacks = source.contains('|');
        let mut data = 0;
        let mut visit = |m: &Module| {
            if result.is_ok() {
                result = file.add(m, &mut cursor, &mut data);
                if callbacks && result.is_ok() && file.callbacks(m).is_none() {
                    result = Err("too many lambda parameters".into());
                }
            }
        };
        if let Some(m) = module {
            visit(m);
        } else {
            faun_syntax::parse_batches(source, tokens, visit)
                .map_err(|errors| crate::modules::diagnostic(path, &errors))?;
        }
        result?;
        Ok(file)
    }

    fn add(&mut self, module: &Module, cursor: &mut usize, data: &mut usize) -> Result<(), String> {
        let source = self.source;
        let mut continues = false;
        let mut items = module.items.iter();
        while let Some(&item) = items.next() {
            let (clause, sig) = match item {
                Item::Clause(clause) => (clause, None),
                Item::Signature(sig) => {
                    let Some(&Item::Clause(clause)) = items.next() else {
                        return Err("signature without a definition".into());
                    };
                    (clause, Some(sig))
                }
                _ => {
                    if let Item::Alias(alias) = item
                        && alias.params.is_empty()
                        && let faun_syntax::ast::Type::Record {
                            fields,
                            open: false,
                            ..
                        } = module.tree[alias.ty]
                        && self.record.is_none()
                        && fields.len() <= 14
                    {
                        let fields = module.tree[fields]
                            .iter()
                            .map(|f| {
                                let faun_syntax::ast::Type::Named {
                                    name, arguments, ..
                                } = module.tree[f.ty]
                                else {
                                    return None;
                                };
                                let t = self.scalar(name.text(source))?;
                                (arguments.is_empty()
                                    && matches!(
                                        t,
                                        crate::check::INT
                                            | crate::check::U64
                                            | crate::check::BOOL
                                            | crate::check::F64
                                    ))
                                .then_some((f.name.text(source), t))
                            })
                            .collect::<Option<Vec<_>>>();
                        if let Some(fields) = fields {
                            self.record = Some(alias.name.text(source));
                            self.fields = fields;
                        }
                    }
                    if let Item::Data(decl) = item
                        && self.data.is_none()
                    {
                        // Natural recognition requires exactly one data declaration in the file.
                        *data += 1;
                        self.natural = None;
                        if decl.methods.is_empty() {
                            self.data = Data::read(source, &module.tree, decl).ok();
                        } else if *data == 1 {
                            self.natural = peano::Natural::read(source, &module.tree, decl);
                        }
                    }
                    continues = false;
                    continue;
                }
            };
            continues = self.clause(module, cursor, clause, sig, continues)?;
            if continues
                && let Some(&p) = module.tree[clause.patterns].first()
                && matches!(module.tree[p], Pattern::List { .. })
                && let Some(def) = self.defs.last_mut()
                && self.tokens[def.start()].start == clause.span.start
            {
                def.op = sequence::operation(source, &module.tree, sig, clause, items.as_slice());
            }
        }
        Ok(())
    }

    // A closed lambda passed as an argument can use the function work queue.
    // Index its validated span so specialization needs no delimiter scan.
    fn callbacks(&mut self, module: &Module) -> Option<()> {
        let tree = &module.tree;
        let mut stack = Vec::new();
        for item in &module.items {
            if let Item::Clause(c) = item {
                stack.extend(tree.branches(c.results).flat_map(|b| b.exprs()));
            }
        }
        while let Some(id) = stack.pop() {
            tree.for_each_child(id, |child| stack.push(child));
            if let ExprKind::Lambda(params, _) = tree[id].kind {
                let span = tree[id].span;
                self.lambda(span.start, span.end, params.len().try_into().ok()?);
            }
        }
        Some(())
    }

    fn lambda(&mut self, start: u32, end: u32, arity: u16) {
        let at = |byte| self.tokens.partition_point(|t| t.start < byte);
        self.defs.push(Def {
            start: at(start).try_into().unwrap(),
            end: at(end).try_into().unwrap(),
            arity,
            ..Def::default()
        });
    }

    // The build script has already parsed and indexed the library clauses.
    pub(crate) fn library(entry: &crate::standard::Entry, base: usize) -> Option<Self> {
        let source = entry.code().1;
        let tokens = faun_syntax::lex::lex(source).ok()?;
        let def = Def {
            matched: entry.matched,
            arity: entry.arity.into(),
            end: (tokens.len() - 1).try_into().ok()?,
            ..Def::default()
        };
        let mut file = Self {
            base,
            source,
            tokens: tokens.into(),
            validated: true,
            defs: vec![def],
            ..Self::default()
        };
        file.names
            .insert(file.tokens.first()?.text(source), DefId::new(base)?);
        for &(start, end, n) in entry.lambdas {
            file.lambda(start.into(), end.into(), n.into());
        }
        Some(file)
    }

    fn clause(
        &mut self,
        module: &Module,
        cursor: &mut usize,
        clause: Clause,
        sig: Option<SignatureDecl>,
        continues: bool,
    ) -> Result<bool, String> {
        if let Some(sig) = sig
            && (sig.name.text(self.source) != clause.name.text(self.source)
                || sig.ty.parameters.len() != clause.patterns.len())
        {
            return Err(format!(
                "mismatched signature for {}",
                clause.name.text(self.source)
            ));
        }
        if clause.patterns.is_empty() {
            return Ok(false);
        }
        // Items are ordered. Each token is visited at most once.
        let mut token_at = |byte| {
            while self.tokens[*cursor].start < byte {
                *cursor += 1;
            }
            *cursor
        };
        let signature = sig.map(|s| token_at(s.span.start));
        let mut d = Def {
            matched: module.tree[clause.patterns]
                .iter()
                .any(|&p| match module.tree[p] {
                    Pattern::List { .. } | Pattern::Number { .. } => true,
                    Pattern::Constructor { name, .. } => matches!(
                        name.text(self.source),
                        crate::standard::ty::TRUE
                            | crate::standard::ty::FALSE
                            | crate::standard::ty::SUCC
                    ),
                    _ => false,
                }),
            start: token_at(clause.span.start).try_into().unwrap(),
            end: token_at(clause.span.end).try_into().unwrap(),
            arity: clause
                .patterns
                .len()
                .try_into()
                .map_err(|_| "too many parameters")?,
            ..Def::default()
        };
        if let Some(sig) = sig {
            // A signature outside the native subset only matters if called.
            d.signature = self.types(&module.tree, sig).unwrap_or(u32::MAX);
        }
        self.declare(d, signature, continues)?;
        Ok(clause.results.otherwise.is_none()
            || module.tree[clause.patterns]
                .iter()
                .any(|&p| !matches!(module.tree[p], Pattern::Bind(_) | Pattern::Wild(_))))
    }

    fn declare(
        &mut self,
        mut d: Def,
        signature: Option<usize>,
        continues: bool,
    ) -> Result<(), String> {
        if !self.validated {
            d.end = (self.tokens.len() - 1).try_into().unwrap();
        }
        let name = self.tokens[d.start()].text(self.source);
        let first = signature.unwrap_or(d.start());
        if let Some(prev) = self.defs.last_mut() {
            if self.tokens[prev.start()].text(self.source) == name {
                let case = self.tokens[prev.start() + 2].kind == TypeIdent;
                if signature.is_some()
                    || prev.arity != d.arity
                    || !(continues || case && !self.validated && prev.second == 0)
                {
                    return Err(format!("duplicate or incompatible clause for {name}"));
                }
                if case && prev.second == 0 {
                    prev.second = d.start;
                }
                prev.end = d.end;
                return Ok(());
            }
            if !self.validated {
                prev.end = first.try_into().unwrap();
            }
        } else if !self.validated && first > 0 {
            self.data = Some(self.leading_type(first)?);
        }
        if let Some(start) = signature {
            (start + 2 < d.start() && self.tokens[start].text(self.source) == name)
                .then_some(())
                .ok_or_else(|| format!("signature does not match {name}"))?;
            if !self.validated {
                d.signature = self
                    .simple_signature(start, d)
                    .ok_or("expected a simple signature")?;
            }
        }
        let id = DefId::new(self.base + self.defs.len()).ok_or("too many definitions")?;
        if self.names.insert(name, id).is_some() {
            return Err(format!("duplicate definition of {name}"));
        }
        self.defs.push(d);
        Ok(())
    }

    fn leading_type(&self, first: usize) -> Result<Data<'a>, String> {
        let text = self.text(0, first);
        let ast = faun_syntax::parse(text).map_err(|_| "unsupported declaration")?;
        let [Item::Data(decl)] = ast.items[..] else {
            return Err("expected one data declaration".into());
        };
        Data::read(text, &ast.tree, decl)
    }

    // Check syntax on uncalled bodies, leaving their types unconstrained.
    pub(super) fn check_unused(&self, visited: &[u32]) -> Option<()> {
        if !self.validated && visited[self.base..self.base + self.defs.len()].contains(&0) {
            Index::parsed(self.source, &self.tokens, self.base, None, Path::new("")).ok()?;
        }
        Some(())
    }
}
