//! Index clause heads, retaining token ranges instead of parsed bodies.

#![expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "functions here predate the limits and are still to split"
)]

mod signature;

pub(crate) use crate::front::Data;
use crate::{check::Ty, ssa::narrow, standard, wide};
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
pub(crate) use signature::{Signature, Type, named};
use std::{borrow::Cow, iter::once, path::Path};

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

/// A value has its constructor's place in the type, then the fields.
pub(crate) struct Constructor<'a> {
    pub(crate) name: &'a str,
    pub(crate) ty: Ty,
    pub(crate) index: u32,
    /// A field that uses a type parameter has `SCHEMA` and then its place in the
    /// file's signature types.
    pub(crate) fields: Vec<Ty>,
}

pub(crate) const SCHEMA: Ty = 1 << 31;

#[derive(Default)]
pub(crate) struct Index<'a> {
    /// Whether the one recursive type is stored like any other.
    pub(crate) general: bool,
    pub(crate) source: &'a str,
    pub(crate) base: usize,
    pub(crate) tokens: Cow<'a, [Token]>,
    pub(crate) names: FxHashMap<&'a str, DefId>,
    pub(crate) defs: Vec<Def>,
    pub(crate) data: Option<Data<'a>>,
    pub(crate) record_base: Ty,
    pub(crate) records: Vec<Vec<(&'a str, Ty)>>,
    pub(crate) methods: Vec<Methods<'a>>,
    pub(crate) constructors: Vec<Constructor<'a>>,
    /// Types with parameters, and how many.
    pub(crate) generics: Vec<(Ty, usize)>,
    aliases: Vec<(&'a str, Ty)>,
    pub(crate) error_tag: Option<&'a str>,
    signatures: Vec<Type>,
    pub(super) lambda_start: usize,
    pub(super) unchecked: Option<(&'a Path, usize)>,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Def {
    patterns: u8, // MATCHED and CASES
    pub(crate) traversal: Option<standard::Op>,
    start: u32,
    end: u32,
    arity: u16,
    second: u32,               // second constructor clause, or zero
    pub(crate) signature: u32, // signature index plus one, or zero
}

// Whether a clause has a pattern for a list, a number or a built-in tag, and
// whether one has a declared constructor or alternatives.
const MATCHED: u8 = 1;
const CASES: u8 = 2;

impl Def {
    fn new(start: usize, end: usize, arity: u16) -> Self {
        Self {
            start: narrow(start),
            end: narrow(end),
            arity,
            ..Self::default()
        }
    }

    pub(crate) const fn matched(self) -> bool {
        self.patterns & MATCHED != 0
    }
    pub(crate) const fn cases(self) -> bool {
        self.patterns & CASES != 0
    }
    pub(crate) fn start(self) -> usize {
        wide(self.start)
    }
    // The grammar can skip `f : A -> B` or `f : (A, ...) -> B` with its body.
    fn begin(self) -> usize {
        match self.signature {
            0 | u32::MAX => self.start(),
            _ if self.arity == 1 => self.start() - 5,
            _ => self.start() - 5 - 2 * self.arity(),
        }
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
    general: bool,
) -> Option<Index<'a>> {
    use faun_syntax::lex::Kind::{Char, Decimal, KwIs, KwReturn, LParen, StrText};
    let mut file = Index::new(source, tokens, base, record_base, general);
    let mut depth = 0usize;
    let mut signature = None;
    let mut guarded = false;
    let mut lambdas: Vec<Def> = vec![];
    // The next argument delimiter at the same depth ends the lambda.
    let mut active: Vec<(usize, usize)> = vec![];
    let mut parameters = false;
    let mut literals = false;
    for i in 1..tokens.len() {
        let prev = tokens[i - 1].kind;
        match tokens[i].kind {
            Char | Decimal | StrText => literals = true,
            // A final else closes a guard. Let the grammar settle nested cases.
            faun_syntax::lex::Kind::KwElse => guarded = false,
            CallParen | LParen | LBracket | LBrace => depth += 1,
            RBrace | RBracket => depth = depth.checked_sub(1)?,
            Comma | RParen => {
                if let Some(&(level, id)) = active.last()
                    && level == depth
                {
                    if parameters {
                        (tokens[i].kind == Comma).then_some(())?;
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
                signature.replace(i - 1).is_none().then_some(())?;
            }
            Colon | Eq if depth != 0 => {}
            Colon if i == 1 => (),
            KwWhere => return None,
            Bar if parameters && active.last()?.0 == depth => parameters = false,
            Bar if depth != 0 && !parameters && matches!(prev, CallParen | Comma) => {
                parameters = true;
                active.push((depth, lambdas.len()));
                lambdas.push(Def::new(i, 0, 1));
            }
            Eq | Colon | KwExpect | KwIs | KwReturn => {
                // A constant can have a signature. Leave both to the grammar.
                if depth == 0 {
                    signature = None;
                }
                if let Some(d) = file.defs.last_mut() {
                    d.end = 0;
                }
            }
            Arrow | KwIf if prev == RParen && depth == 0 => {
                // A parenthesized type before an arrow has no clause head.
                let guard = tokens[i].kind == KwIf;
                if let Some(d) = head(&tokens[..i], guard) {
                    // Let the grammar check list clauses without giving it the whole file.
                    file.declare(d, signature.take(), guarded || d.matched())
                        .ok()?;
                    let first = tokens[d.start() + 2];
                    if d.matched()
                        || first.kind == TypeIdent
                            && !file.data.is_some_and(|data| {
                                let tag = first.text(source);
                                tag == data.empty || tag == data.node
                            })
                        || file.data.is_none()
                            && tokens[d.start()..i].iter().any(|t| t.kind == TypeIdent)
                    {
                        file.defs.last_mut()?.end = 0;
                    }
                    guarded = guard;
                } else if !guard && signature.is_none() {
                    return None;
                }
            }
            _ => {}
        }
    }
    (signature.is_none() && depth == 0 && active.is_empty()).then_some(())?;
    // A zero end requests the grammar. A token per level also bounds deep
    // host calls and method chains, which the expression budget doesn't see.
    let mut mixed = file.data.is_none() && file.defs.first()?.begin() != 0;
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
    file.defs.first()?;
    file.unchecked = Some((path, file.defs.len()));
    if mixed {
        lambdas.retain(|&d| file.enclosing(d).is_some());
        file.read(tokens, None, path, lambdas).ok()?;
    } else {
        // Batches already check every token. Comments can contain directional controls.
        if literals || !source.is_ascii() {
            faun_syntax::validate_tokens(tokens, source).ok()?;
        }
        file.lambda_start = file.defs.len();
        file.defs.extend(lambdas);
    }
    Some(file)
}

// Walk back over the parameter list, including constructor patterns.
fn head(tokens: &[Token], guard: bool) -> Option<Def> {
    use faun_syntax::lex::Kind::{KwIs, LParen, Star};
    let mut d = Def::new(0, 0, 1);
    let mut depth = 0;
    for (i, token) in tokens.iter().enumerate().rev() {
        match token.kind {
            RParen | RBrace => depth += 1,
            RBracket => {
                d.patterns |= MATCHED;
                depth += 1;
            }
            Star | Colon if depth > 1 => (),
            Number | KwIs if depth > 0 => d.patterns |= MATCHED,
            CallParen if depth == 1 => {
                let start = i.checked_sub(1)?;
                // In `then f(x) if ...`, the call belongs to the previous
                // guard. A new head can only follow a complete expression.
                if guard && start > 0 {
                    let prev = tokens[start - 1].kind;
                    matches!(prev, Ident | TypeIdent | Number | RParen | RBracket).then_some(())?;
                }
                (tokens[i + 1].kind != RParen).then_some(())?;
                matches!(tokens[start].kind, Ident | EffectIdent).then_some(())?;
                d.start = narrow(start);
                return Some(d);
            }
            Comma if depth == 1 && tokens[i + 1].kind != RParen => {
                d.arity = d.arity.checked_add(1)?;
            }
            LBrace | LBracket | CallParen | LParen if depth > 1 => depth -= 1,
            Ident | TypeIdent | Wild | Comma if depth > 0 => {}
            _ => break,
        }
    }
    None
}

impl<'a> Index<'a> {
    fn record_fields(&mut self, tree: &ast::Tree, id: ast::TypeId) -> Option<Vec<(&'a str, Ty)>> {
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

    // Name every sum before reading any fields, because types can refer to
    // each other. A file with a single small recursive type can count
    // references to it instead.
    fn declare_types(&mut self, tokens: &[Token]) -> Result<(), String> {
        // `Tree : [` or `Tree(a) : [`
        let sum = |i: usize| {
            (tokens[i].kind == TypeIdent).then_some(())?;
            let mut rest = tokens[i + 1..].iter();
            let at = rest.position(|t| !matches!(t.kind, CallParen | Ident | Comma | RParen));
            let at = i + 1 + at?;
            let kinds = [tokens.get(at)?.kind, tokens.get(at + 1)?.kind];
            let parameters = tokens[i..at].iter().filter(|t| t.kind == Ident).count();
            let whole = at == i + 1 || tokens[at - 1].kind == RParen && parameters > 0;
            (kinds == [Colon, LBracket] && whole).then_some((i, parameters))
        };
        let mut sums = (0..tokens.len()).filter_map(sum);
        let Some((first, parameters)) = sums.next() else {
            return Ok(());
        };
        let others: Vec<_> = sums.collect();
        if others.is_empty() && parameters == 0 && !self.general {
            if self.data.is_some() {
                return Ok(());
            }
            let end = tokens[first..].iter().position(|t| t.kind == RBracket);
            let end = first + end.ok_or("unclosed type")? + 1;
            let text = tokens[first].span().through(tokens[end - 1].span());
            self.data = Self::recursive(text.text(self.source));
            if self.data.is_some() {
                return Ok(());
            }
        }
        for (i, parameters) in once((first, parameters)).chain(others) {
            let name = tokens[i].text(self.source);
            if self.aliases.iter().any(|a| a.0 == name) {
                return Err(format!("duplicate type {name}"));
            }
            // The empty names keep a record literal from having this type.
            let ty = self.add_record(name, vec![("", crate::check::U64)], true)?;
            if parameters > 0 {
                self.generics.push((ty, parameters));
            }
        }
        Ok(())
    }

    // Leave out a type with an unsupported field until something uses it.
    fn sum(&mut self, tree: &ast::Tree, d: ast::DataDecl) -> Option<Ty> {
        let name = d.name.text(self.source);
        let ty = self.aliases.iter().find(|a| a.0 == name)?.1;
        let mut constructors = Vec::new();
        let mut pointer = false;
        for (i, c) in tree[d.constructors()].iter().enumerate() {
            let fields = tree[c.fields]
                .iter()
                .map(|&t| self.schema(tree, t, d.params))
                .collect::<Option<Vec<_>>>()?;
            (fields.len() <= 100).then_some(())?;
            pointer |= fields.iter().any(|&t| !crate::check::scalar(t));
            constructors.push(Constructor {
                name: c.name.text(self.source),
                ty,
                index: narrow(i),
                fields,
            });
        }
        if pointer {
            let slot = wide(ty - self.record_base);
            self.records[slot].push(("", ty));
        }
        self.constructors.extend(constructors);
        Some(ty)
    }

    pub(crate) fn constructor(&self, name: &str) -> Option<&Constructor<'a>> {
        let mut found = self.constructors.iter().filter(|c| c.name == name);
        found.next().filter(|_| found.next().is_none())
    }

    // Named wrappers have distinct layouts, even when their fields match.
    pub(crate) fn layouts(&self) -> impl Iterator<Item = (Ty, &[(&'a str, Ty)])> {
        self.records
            .iter()
            .enumerate()
            .map(|(i, fields)| (self.record_base + narrow(i), fields.as_slice()))
            .filter(|&(ty, _)| self.methods.iter().all(|m| m.ty != ty))
    }

    fn add_record(
        &mut self,
        name: &'a str,
        fields: Vec<(&'a str, Ty)>,
        nominal: bool,
    ) -> Result<Ty, String> {
        let ty = self
            .layout(fields, nominal)
            .ok_or("too many record layouts")?;
        self.aliases.push((name, ty));
        Ok(ty)
    }

    fn layout(&mut self, fields: Vec<(&'a str, Ty)>, nominal: bool) -> Option<Ty> {
        let new = self.record_base + narrow(self.records.len());
        let mut layouts = self.layouts();
        if !nominal && let Some((ty, _)) = layouts.find(|&(_, f)| f == fields) {
            return Some(ty);
        }
        drop(layouts);
        (new <= crate::check::END_RECORD).then_some(())?;
        self.records.push(fields);
        Some(new)
    }

    pub(crate) fn text(&self, start: usize, end: usize) -> &'a str {
        let first = self.tokens[start].span();
        first.through(self.tokens[end - 1].span()).text(self.source)
    }

    pub(super) fn new(
        source: &'a str,
        tokens: &'a [Token],
        base: usize,
        record_base: Ty,
        general: bool,
    ) -> Self {
        Self {
            general,
            source,
            base,
            record_base,
            tokens: tokens.into(),
            defs: Vec::with_capacity(tokens.len() / 16),
            ..Self::default()
        }
    }

    pub(super) fn read(
        &mut self,
        tokens: &[Token],
        module: Option<&Module>,
        path: &Path,
        mut lambdas: Vec<Def>,
    ) -> Result<(), String> {
        let source = self.source;
        self.declare_types(tokens)?;
        // Store consecutive deferred definitions as a single token range.
        let mut skip: Vec<std::ops::Range<usize>> = Vec::new();
        for d in &self.defs {
            let first = d.begin();
            match skip.last_mut() {
                Some(prev) if prev.end == first => prev.end = d.end(),
                _ => skip.push(first..d.end()),
            }
        }
        let mut cursor = 0;
        let mut result = Ok(());
        let callbacks = source.contains('|');
        let mut visit = |m: &Module| {
            if result.is_err() {
                return;
            }
            result = self.add(m, &mut cursor);
            if callbacks {
                for (span, n) in m.tree.lambdas() {
                    let Ok(arity) = u16::try_from(n) else {
                        result = Err("too many lambda parameters".into());
                        return;
                    };
                    lambdas.push(self.lambda(span.start, span.end, arity));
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
        lambdas.sort_unstable_by_key(|d| d.start);
        self.defs.extend(lambdas);
        Ok(())
    }

    fn add(&mut self, module: &Module, cursor: &mut usize) -> Result<(), String> {
        let source = self.source;
        let tree = &module.tree;
        let mut continues = false;
        let mut items = module.items.iter();
        while let Some(&item) = items.next() {
            match item {
                Item::Clause(c) => {
                    continues = self.clause(module, cursor, c, None, continues)?;
                    continue;
                }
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
                        self.defs[i].signature = self.types(tree, sig).unwrap_or(u32::MAX);
                    } else {
                        let Some(&Item::Clause(c)) = items.next() else {
                            return Err("signature without a definition".into());
                        };
                        continues = self.clause(module, cursor, c, Some(sig), continues)?;
                    }
                    continue;
                }
                Item::Alias(a) if a.params.is_empty() => {
                    let name = a.name.text(source);
                    if let Some(t) = self.concrete(tree, a.ty) {
                        self.aliases.push((name, t.into()));
                    }
                }
                Item::Data(d)
                    if d.params.is_empty()
                        || matches!(d.representation, DataRepresentation::Sum(_)) =>
                {
                    let name = d.name.text(source);
                    let ty = match d.representation {
                        DataRepresentation::Wrapper(t) => self
                            .record_fields(tree, t)
                            .map(|fields| self.add_record(name, fields, true))
                            .transpose()?,
                        DataRepresentation::Sum(_) if self.data.is_some() => {
                            (!d.methods.is_empty()).then_some(crate::check::DATA)
                        }
                        DataRepresentation::Sum(_) => self.sum(tree, d),
                    };
                    if let Some(ty) = ty {
                        self.add_methods(module, cursor, d, ty)?;
                    }
                }
                _ => (),
            }
            continues = false;
        }
        Ok(())
    }

    fn add_methods(
        &mut self,
        module: &Module,
        cursor: &mut usize,
        d: ast::DataDecl,
        ty: Ty,
    ) -> Result<(), String> {
        // Methods share the file's definition IDs with ordinary functions.
        let begin = *cursor;
        let names = std::mem::take(&mut self.names);
        let mut signature = None;
        let mut more = false;
        for &method in &module.tree[d.methods] {
            match method {
                MethodItem::Signature(s) => signature = Some(s),
                MethodItem::Clause(c) => {
                    more = self.clause(module, cursor, c, signature.take(), more)?;
                }
                _ => (),
            }
        }
        self.methods.push(Methods {
            name: d.name.text(self.source),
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

    fn lambda(&self, start: u32, end: u32, arity: u16) -> Def {
        let at = |byte| self.tokens.partition_point(|t| t.start < byte);
        Def::new(at(start), at(end), arity)
    }

    // The build script has already parsed and indexed the library clauses.
    pub(crate) fn library(entry: &standard::Entry, base: usize) -> Option<Self> {
        let source = entry.code().1;
        let tokens = faun_syntax::lex::lex(source).ok()?;
        let mut def = Def::new(0, tokens.len() - 1, entry.arity.into());
        def.patterns = u8::from(entry.matched) * MATCHED;
        let mut file = Self {
            base,
            source,
            tokens: tokens.into(),
            defs: Vec::with_capacity(entry.lambdas().len() + 1),
            lambda_start: 1,
            ..Self::default()
        };
        file.defs.push(def);
        file.names
            .insert(file.tokens.first()?.text(source), DefId::new(base)?);
        for &(start, end, n) in entry.lambdas() {
            file.defs
                .push(file.lambda(start.into(), end.into(), n.into()));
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
        let source = self.source;
        let patterns = &module.tree[clause.patterns];
        if sig.is_some_and(|s| s.ty.parameters.len() != patterns.len()) {
            let name = clause.name.text(source);
            return Err(format!("mismatched signature for {name}"));
        }
        // Items are ordered. Each token is visited at most once.
        let mut token_at = |byte| {
            while self.tokens[*cursor].start < byte {
                *cursor += 1;
            }
            *cursor
        };
        let signature = sig.map(|s| token_at(s.span.start));
        let arity = u16::try_from(patterns.len()).map_err(|_| "too many parameters")?;
        let mut d = Def::new(
            token_at(clause.span.start),
            token_at(clause.span.end),
            arity,
        );
        let matched = patterns.iter().any(|&p| match module.tree[p] {
            Pattern::As { .. } | Pattern::List { .. } | Pattern::Number { .. } => true,
            Pattern::Constructor { name, .. } => {
                use crate::standard::ty::{ERROR, FALSE, OK, SUCC, TRUE};
                matches!(name.text(source), TRUE | FALSE | OK | ERROR | SUCC)
            }
            _ => false,
        });
        let cases = patterns.iter().any(|&p| self.has_cases(&module.tree, p));
        d.patterns = u8::from(matched) * MATCHED + u8::from(cases) * CASES;
        if let Some(sig) = sig {
            // A signature outside the native subset only matters if called.
            d.signature = self.types(&module.tree, sig).unwrap_or(u32::MAX);
        }
        self.declare(d, signature, continues)?;
        Ok(clause.results.otherwise.is_none()
            || patterns
                .iter()
                .any(|&p| !matches!(module.tree[p], Pattern::Bind(_) | Pattern::Wild(_))))
    }

    fn has_cases(&self, tree: &ast::Tree, p: ast::PatternId) -> bool {
        match tree[p] {
            Pattern::Constructor { name, fields, .. } => {
                let name = name.text(self.source);
                self.constructors.iter().any(|c| c.name == name)
                    || tree[fields].iter().any(|&p| self.has_cases(tree, p))
            }
            Pattern::Tuple { members, .. } => tree[members].iter().any(|&p| {
                !matches!(tree[p], Pattern::Bind(_) | Pattern::Wild(_)) || self.has_cases(tree, p)
            }),
            Pattern::As { pattern, .. } | Pattern::Paren { pattern, .. } => {
                self.has_cases(tree, pattern)
            }
            // Built-in tags in a list need these clauses too.
            Pattern::List { elements, .. } => tree[elements].iter().any(|&p| {
                matches!(tree[p], Pattern::Constructor { .. }) || self.has_cases(tree, p)
            }),
            Pattern::Or { .. } => true,
            _ => false,
        }
    }

    fn declare(
        &mut self,
        mut d: Def,
        signature: Option<usize>,
        continues: bool,
    ) -> Result<(), String> {
        let scan = d.end == 0;
        if scan {
            d.end = narrow(self.tokens.len() - 1);
        }
        let name = self.tokens[d.start()].text(self.source);
        let first = signature.unwrap_or_else(|| d.start());
        if let Some(prev) = self.defs.last_mut() {
            if (scan || prev.end() == first) && self.tokens[prev.start()].text(self.source) == name
            {
                let case = self.tokens[prev.start() + 2].kind == TypeIdent;
                if signature.is_some()
                    || prev.arity != d.arity
                    || !(continues || scan && (prev.matched() || case && prev.second == 0))
                {
                    return Err(format!("duplicate or incompatible clause for {name}"));
                }
                if case && prev.second == 0 {
                    prev.second = d.start;
                }
                prev.patterns |= d.patterns & CASES;
                if !scan {
                    // A further clause invalidates any earlier match.
                    if prev.matched() {
                        let split = prev.end() - prev.start();
                        let body = &self.tokens[prev.start()..d.end()];
                        prev.traversal = standard::traversal(self.source, body, split);
                    }
                    prev.end = d.end;
                }
                return Ok(());
            }
            if scan && prev.end != 0 {
                prev.end = narrow(first);
            }
        } else if scan && first > 0 {
            self.data = self.leading_type(first);
        }
        if let Some(start) = signature {
            if start + 2 >= d.start() || self.tokens[start].text(self.source) != name {
                return Err(format!("signature does not match {name}"));
            }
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

    fn leading_type(&self, first: usize) -> Option<Data<'a>> {
        let sum = self.tokens[1].kind == Colon && self.tokens[first - 1].kind == RBracket;
        (sum && !self.general).then_some(())?;
        Self::recursive(self.text(0, first))
    }

    fn recursive(text: &'a str) -> Option<Data<'a>> {
        let ast = faun_syntax::parse(text).ok()?;
        let [Item::Data(decl)] = ast.items[..] else {
            return None;
        };
        Data::read(text, &ast.tree, decl)
    }
}
