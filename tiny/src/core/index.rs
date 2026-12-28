//! Index clause heads, retaining token ranges instead of parsed bodies.

#![expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "functions here predate the limits and are still to split"
)]

mod signature;

pub(crate) use crate::front::Data;
use crate::{check::Ty, ssa::narrow, wide};
use faun_syntax::lex::Kind::{
    Arrow, Bar, CallParen, Colon, Comma, EffectIdent, Eq, Ident, KwExpect, KwIf, KwWhere, LBrace,
    LBracket, Number, RBrace, RBracket, RParen, TypeIdent, Wild,
};
use faun_syntax::{
    Module,
    ast::{self, Clause, DataRepresentation, Item, MethodItem, Pattern, SignatureDecl},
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
    pub(crate) fn index(self) -> usize {
        wide(self.0)
    }
}

pub(crate) struct Methods<'a> {
    pub(crate) name: &'a str,
    pub(crate) ty: Ty,
    pub(crate) body: std::ops::Range<usize>,
    pub(crate) names: FxHashMap<&'a str, DefId>,
}

#[derive(Default)]
pub(crate) struct Index<'a> {
    pub(crate) source: &'a str,
    pub(crate) base: usize,
    pub(crate) tokens: Cow<'a, [Token]>,
    pub(crate) names: FxHashMap<&'a str, DefId>,
    pub(crate) defs: Vec<Def>,
    pub(crate) data: Option<Data<'a>>,
    pub(crate) record_base: Ty,
    pub(crate) records: Vec<Vec<(&'a str, Ty)>>,
    pub(crate) methods: Vec<Methods<'a>>,
    pub(crate) constructors: Vec<(&'a str, Ty, Vec<Ty>)>,
    aliases: Vec<(&'a str, Ty)>,
    pub(crate) error_tag: Option<&'a str>,
    signatures: Vec<Type>,
    pub(super) lambda_start: usize,
    pub(super) unchecked: Option<(&'a Path, usize)>,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Def {
    pub(crate) matched: bool,
    start: u32,
    end: u32,
    arity: u16,
    second: u32,               // second constructor clause, or zero
    pub(crate) signature: u32, // signature index plus one, or zero
}

impl Def {
    pub(crate) fn start(self) -> usize {
        wide(self.start)
    }
    pub(crate) fn end(self) -> usize {
        wide(self.end)
    }
    pub(crate) fn second(self) -> usize {
        wide(self.second)
    }
    pub(crate) fn arity(self) -> usize {
        usize::from(self.arity)
    }
}

// Keep deferred definitions first and lambda spans last.
pub(crate) fn index<'a>(
    source: &'a str,
    tokens: &'a [Token],
    base: usize,
    path: &'a Path,
    record_base: Ty,
) -> Option<Index<'a>> {
    use faun_syntax::lex::Kind::{Amp, Caret, KwReturn, Shl, Shr};
    let mut file = Index::new(source, tokens, base, record_base);
    let mut depth = 0usize;
    let mut signature = None;
    let mut guarded = false;
    let mut lambdas: Vec<Def> = vec![];
    // The next argument delimiter at the same depth ends the lambda.
    let mut active: Vec<(usize, usize)> = vec![];
    let mut parameters = false;
    for i in 1..file.tokens.len() {
        let prev = file.tokens[i - 1].kind;
        match file.tokens[i].kind {
            // A final else closes a guard. Let the grammar settle nested cases.
            faun_syntax::lex::Kind::KwElse => guarded = false,
            LBracket if prev == CallParen && depth == 1 => return None,
            LBrace if parameters => depth += 1,
            RBrace if parameters => depth = depth.checked_sub(1)?,
            CallParen | faun_syntax::lex::Kind::LParen | LBracket => depth += 1,
            RBracket => depth = depth.checked_sub(1)?,
            Comma | RParen => {
                if let Some(&(level, id)) = active.last()
                    && level == depth
                {
                    if parameters {
                        if tokens[i].kind == RParen {
                            return None;
                        }
                        lambdas[id].arity = lambdas[id].arity.checked_add(1)?;
                    } else {
                        lambdas[id].end = i.try_into().ok()?;
                        active.pop();
                    }
                }
                if tokens[i].kind == RParen {
                    depth = depth.checked_sub(1)?;
                }
            }
            Colon if depth == 0 && prev == Ident => {
                if signature.replace(i - 1).is_some() {
                    return None;
                }
            }
            Colon | Eq if depth != 0 => {}
            Colon if i != 1 => return None,
            KwExpect | KwWhere => return None,
            Bar if parameters && active.last()?.0 == depth => parameters = false,
            Bar if depth != 0 && !parameters && matches!(prev, CallParen | Comma) => {
                parameters = true;
                active.push((depth, lambdas.len()));
                lambdas.push(Def {
                    start: narrow(i),
                    arity: 1,
                    ..Def::default()
                });
            }
            Eq | LBrace | Bar | KwReturn | Amp | Caret | Shl | Shr => {
                file.defs.last_mut()?.end = 0;
            }
            Arrow | KwIf if prev == RParen && depth == 0 => {
                // A parenthesized type before an arrow has no clause head.
                if let Some(d) = head(&file.tokens[..i], file.tokens[i].kind == KwIf) {
                    file.declare(d, signature.take(), guarded).ok()?;
                    let first = tokens[d.start() + 2];
                    if first.kind == TypeIdent
                        && !file.data.is_some_and(|data| {
                            let tag = first.text(source);
                            tag == data.empty || tag == data.node
                        })
                    {
                        file.defs.last_mut()?.end = 0;
                    }
                    guarded = file.tokens[i].kind == KwIf;
                } else if file.tokens[i].kind == Arrow && signature.is_none() {
                    return None;
                }
            }
            _ => {}
        }
    }
    if signature.is_some() || depth != 0 || !active.is_empty() {
        return None;
    }
    // A zero end requests the grammar. A token per level also bounds deep
    // host calls and method chains, which the expression budget doesn't see.
    let mut mixed = false;
    file.defs.retain(|d| {
        let simple = d.end != 0 && d.end - d.start <= faun_syntax::DEEPEST;
        mixed |= !simple || d.signature == u32::MAX;
        simple
    });
    file.names.reserve(file.defs.len());
    for (i, d) in file.defs.iter().enumerate() {
        let name = tokens[d.start()].text(source);
        if file.names.insert(name, DefId::new(base + i)?).is_some() {
            return None;
        }
    }
    if file.defs.is_empty() {
        return None;
    }
    file.unchecked = Some((path, file.defs.len()));
    if mixed {
        file.read(tokens, None, path).ok()?;
        lambdas.retain(|&d| file.enclosing(d).is_some());
    } else {
        file.lambda_start = file.defs.len();
    }
    file.defs.extend(lambdas);
    if mixed {
        file.defs[file.lambda_start..].sort_unstable_by_key(|d| d.start);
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
                    start: narrow(start),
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
    fn record_fields(&self, tree: &ast::Tree, id: ast::TypeId) -> Option<Vec<(&'a str, Ty)>> {
        let ast::Type::Record {
            fields,
            open: false,
            ..
        } = tree[id]
        else {
            return None;
        };
        (fields.len() <= 14).then_some(())?;
        tree[fields]
            .iter()
            .map(|field| {
                let ty = Ty::from(self.concrete(tree, field.ty)?);
                // Recursive nodes need separate reference counts.
                (ty != crate::check::DATA).then_some((field.name.text(self.source), ty))
            })
            .collect()
    }

    // Finite sums use a nominal record with an inaccessible tag followed
    // by scalar fields. Only the successful branch reads those fields.
    fn sum(&mut self, tree: &ast::Tree, d: ast::DataDecl) -> Result<(), String> {
        use crate::check::{BOOL, F64, INT, NAT, U16, U32, U64};
        let base = self.constructors.len();
        let ty = self.record_base + narrow(self.records.len());
        for c in &tree[d.constructors()] {
            let name = c.name.text(self.source);
            if self.constructors.iter().any(|v| v.0 == name) {
                return Err("duplicate constructor".into());
            }
            let mut fields = Vec::new();
            for &field in &tree[c.fields] {
                let Some(t @ (BOOL | F64 | INT | NAT | U16 | U32 | U64)) =
                    self.concrete(tree, field).map(Ty::from)
                else {
                    self.constructors.truncate(base);
                    return Ok(());
                };
                fields.push(t);
            }
            self.constructors.push((name, ty, fields));
        }
        self.add_record(d.name.text(self.source), vec![("", INT)], true)?;
        Ok(())
    }

    pub(crate) fn constructor(&self, name: &str) -> Option<(i64, Ty, &[Ty])> {
        let i = self.constructors.iter().position(|v| v.0 == name)?;
        let (_, ty, fields) = &self.constructors[i];
        (fields.len() < 14).then_some((i.try_into().ok()?, *ty, fields))
    }

    fn add_record(
        &mut self,
        name: &'a str,
        fields: Vec<(&'a str, Ty)>,
        nominal: bool,
    ) -> Result<Ty, String> {
        // A wrapper has a distinct identity even when its fields match an alias.
        let layout = self
            .records
            .iter()
            .enumerate()
            .position(|(i, f)| {
                !nominal
                    && *f == fields
                    && !self
                        .methods
                        .iter()
                        .any(|m| m.ty == self.record_base + narrow(i))
            })
            .unwrap_or(self.records.len());
        let ty = self.record_base + narrow(layout);
        if ty > crate::check::END_RECORD {
            return Err("too many record layouts".into());
        }
        if layout == self.records.len() {
            self.records.push(fields);
        }
        self.aliases.push((name, ty));
        Ok(ty)
    }

    pub(crate) fn text(&self, start: usize, end: usize) -> &'a str {
        let first = self.tokens[start].span();
        first.through(self.tokens[end - 1].span()).text(self.source)
    }

    pub(super) fn new(source: &'a str, tokens: &'a [Token], base: usize, record_base: Ty) -> Self {
        let mut file = Self {
            source,
            base,
            record_base,
            tokens: tokens.into(),
            ..Self::default()
        };
        file.defs.reserve(tokens.len() / 16);
        file
    }

    pub(super) fn read(
        &mut self,
        tokens: &[Token],
        module: Option<&Module>,
        path: &Path,
    ) -> Result<(), String> {
        let source = self.source;
        // Store consecutive deferred definitions as a single token range.
        let mut skip: Vec<std::ops::Range<usize>> = Vec::new();
        for d in &self.defs {
            // A simple signature is `f : A -> B`. Let the grammar read the rest.
            let first = match d.signature {
                0 | u32::MAX => d.start(),
                _ => d.start() - 5,
            };
            if let Some(prev) = skip.last_mut()
                && prev.end == first
            {
                prev.end = d.end();
            } else {
                skip.push(first..d.end());
            }
        }
        let mut cursor = 0;
        let mut result = Ok(());
        let callbacks = source.contains('|');
        let mut lambdas = Vec::new();
        let mut visit = |m: &Module| {
            if result.is_ok() {
                result = self.add(m, &mut cursor);
                if callbacks {
                    lambdas.extend(m.tree.lambdas());
                }
            }
        };
        if let Some(m) = module {
            visit(m);
        } else if !skip.is_empty() {
            if !faun_syntax::try_batches(source, tokens, skip.into_iter(), visit) {
                return Err("invalid definition boundary".into());
            }
        } else {
            faun_syntax::parse_batches(source, tokens, visit)
                .map_err(|errors| crate::modules::diagnostic(path, &errors))?;
        }
        result?;
        self.lambda_start = self.defs.len();
        lambdas.sort_unstable_by_key(|(span, _)| span.start);
        for (span, n) in lambdas {
            self.lambda(
                span.start,
                span.end,
                n.try_into().map_err(|_| "too many lambda parameters")?,
            );
        }
        Ok(())
    }

    fn add(&mut self, module: &Module, cursor: &mut usize) -> Result<(), String> {
        let source = self.source;
        let mut continues = false;
        let mut items = module.items.iter();
        while let Some(&item) = items.next() {
            let (clause, sig) = match item {
                Item::Clause(clause) => (clause, None),
                Item::Signature(sig) => {
                    // A signature can need the grammar even when its body doesn't.
                    if let Some((_, count)) = self.unchecked
                        && let Some(id) = self.names.get(sig.name.text(source))
                        && id.index() - self.base < count
                    {
                        let i = id.index() - self.base;
                        let d = self.defs[i];
                        if d.signature != u32::MAX
                            || d.arity() != sig.ty.parameters.len()
                            || d.start() == 0
                            || self.tokens[d.start() - 1].end != sig.span.end
                        {
                            return Err("mismatched signature".into());
                        }
                        self.defs[i].signature = self.types(&module.tree, sig).unwrap_or(u32::MAX);
                        continue;
                    }
                    let Some(&Item::Clause(clause)) = items.next() else {
                        return Err("signature without a definition".into());
                    };
                    (clause, Some(sig))
                }
                _ => {
                    let tree = &module.tree;
                    match item {
                        Item::Alias(a) if a.params.is_empty() => {
                            let name = a.name.text(source);
                            if let Some(t) = self.concrete(tree, a.ty) {
                                self.aliases.push((name, t.into()));
                            } else if let Some(fields) = self.record_fields(tree, a.ty) {
                                self.add_record(name, fields, false)?;
                            }
                        }
                        Item::Data(d) if d.params.is_empty() => {
                            let name = d.name.text(source);
                            let ty = match d.representation {
                                DataRepresentation::Wrapper(t) => self
                                    .record_fields(tree, t)
                                    .map(|fields| self.add_record(name, fields, true))
                                    .transpose()?,
                                DataRepresentation::Sum(_) if self.data.is_none() => {
                                    self.data = Data::read(source, tree, d).ok();
                                    if self.data.is_none() && d.methods.is_empty() {
                                        self.sum(tree, d)?;
                                    }
                                    self.data
                                        .filter(|_| !d.methods.is_empty())
                                        .map(|_| crate::check::DATA)
                                }
                                DataRepresentation::Sum(_) => None,
                            };
                            if let Some(ty) = ty {
                                self.add_methods(module, cursor, name, ty, &tree[d.methods])?;
                            }
                        }
                        _ => (),
                    }
                    continues = false;
                    continue;
                }
            };
            continues = self.clause(module, cursor, clause, sig, continues)?;
        }
        Ok(())
    }

    fn add_methods(
        &mut self,
        module: &Module,
        cursor: &mut usize,
        name: &'a str,
        ty: Ty,
        methods: &[MethodItem],
    ) -> Result<(), String> {
        // Methods share the file's definition IDs with ordinary functions.
        let begin = *cursor;
        let names = std::mem::take(&mut self.names);
        let mut signature = None;
        let mut more = false;
        for &method in methods {
            match method {
                MethodItem::Signature(s) => signature = Some(s),
                MethodItem::Clause(c) => {
                    more = self.clause(module, cursor, c, signature.take(), more)?;
                }
                _ => (),
            }
        }
        self.methods.push(Methods {
            name,
            ty,
            body: begin..*cursor,
            names: std::mem::replace(&mut self.names, names),
        });
        Ok(())
    }

    pub(crate) fn enclosing(&self, lambda: Def) -> Option<usize> {
        let deferred = &self.defs[..self.unchecked?.1];
        let i = deferred.partition_point(|d| d.end <= lambda.start);
        (deferred.get(i)?.start < lambda.start).then_some(self.base + i)
    }

    pub(crate) fn callback(&self, start: usize) -> Option<usize> {
        let i = self.defs[self.lambda_start..]
            .binary_search_by_key(&start, |d| d.start())
            .ok()?;
        Some(self.lambda_start + i)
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
            defs: vec![def],
            lambda_start: 1,
            ..Self::default()
        };
        file.names
            .insert(file.tokens.first()?.text(source), DefId::new(base)?);
        for &(start, end, n) in entry.lambdas() {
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
                    Pattern::As { .. } | Pattern::List { .. } | Pattern::Number { .. } => true,
                    Pattern::Constructor { name, .. } => matches!(
                        name.text(self.source),
                        crate::standard::ty::TRUE
                            | crate::standard::ty::FALSE
                            | crate::standard::ty::OK
                            | crate::standard::ty::ERROR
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
        let scan = d.end == 0;
        if scan {
            d.end = (self.tokens.len() - 1).try_into().unwrap();
        }
        let name = self.tokens[d.start()].text(self.source);
        let first = signature.unwrap_or_else(|| d.start());
        if let Some(prev) = self.defs.last_mut() {
            if (scan || prev.end() == first) && self.tokens[prev.start()].text(self.source) == name
            {
                let case = self.tokens[prev.start() + 2].kind == TypeIdent;
                if signature.is_some()
                    || prev.arity != d.arity
                    || !(continues || case && scan && prev.second == 0)
                {
                    return Err(format!("duplicate or incompatible clause for {name}"));
                }
                if case && prev.second == 0 {
                    prev.second = d.start;
                }
                if !scan {
                    prev.end = d.end;
                }
                return Ok(());
            }
            if scan && prev.end != 0 {
                prev.end = first.try_into().unwrap();
            }
        } else if scan && first > 0 {
            self.data = Some(self.leading_type(first)?);
        }
        if let Some(start) = signature {
            (start + 2 < d.start() && self.tokens[start].text(self.source) == name)
                .then_some(())
                .ok_or_else(|| format!("signature does not match {name}"))?;
            if scan {
                d.signature = self.simple_signature(start, d).unwrap_or(u32::MAX);
            }
        }
        if !scan {
            let id = DefId::new(self.base + self.defs.len()).ok_or("too many definitions")?;
            if self.names.insert(name, id).is_some() {
                return Err(format!("duplicate definition of {name}"));
            }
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
}
