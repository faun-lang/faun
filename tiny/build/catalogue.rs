//! Index library declarations once, while building tiny-core.

#[path = "intrinsics.rs"]
mod intrinsics;
#[path = "packed.rs"]
mod packed;
use crate::{clauses::needs_cases, hash::hash};
use faun_syntax::ast::{
    Arrow, Clause, DataDecl, DataRepresentation, ExprId, ExprKind, Imported, Item, MethodItem,
    Pattern, SignatureDecl, Tree, Type, TypeId,
};
use faun_syntax::visit::{self, Visit};
use intrinsics::Rules;
use std::{collections::BTreeMap, env, fmt::Write, fs, path::PathBuf};

struct File {
    module: String,
    text: String,
    ast: faun_syntax::Module,
    tokens: Vec<faun_syntax::lex::Token>,
}

impl File {
    fn new(module: String, text: String) -> Self {
        let (ast, tokens) =
            faun_syntax::parse_with_tokens(&text).unwrap_or_else(|e| panic!("{module}: {e:?}"));
        Self {
            module,
            text,
            ast,
            tokens,
        }
    }
}

type Spans = Vec<(u32, u32, usize)>;

struct Row<'a> {
    key: String,
    file: &'a File,
    owner: &'a str,
    name: &'a str,
    signature: Option<SignatureDecl>,
    clauses: Vec<Clause>,
    op: Option<&'static str>,
}

struct Lambdas<'a> {
    spans: &'a mut Spans,
    original: u32,
    packed: u32,
}

impl Visit for Lambdas<'_> {
    fn expr(&mut self, tree: &Tree, id: ExprId) {
        let arity = match tree[id].kind {
            ExprKind::Lambda(params, _) => Some(params.len()),
            ExprKind::Section(_) => Some(1),
            _ => None,
        };
        if let Some(arity) = arity {
            let span = tree[id].span;
            let at = |i| i - self.original + self.packed;
            self.spans.push((at(span.start), at(span.end), arity));
        }
        visit::walk_expr(self, tree, id);
    }
}

fn pack_body(row: &Row, text: &mut String, spans: &mut Spans, arity: usize) {
    let file = row.file;
    let body = text.len();
    let mut lambdas = Lambdas {
        spans,
        original: 0,
        packed: 0,
    };
    for clause in &row.clauses {
        if text.len() > body {
            text.push('\n');
        }
        lambdas.original = clause.span.start;
        lambdas.packed = u32::try_from(text.len() - body).unwrap();
        text.push_str(clause.span.text(&file.text));
        assert_eq!(clause.patterns.len(), arity);
        lambdas.clause(&file.ast.tree, clause);
    }
}

fn matches_head(tree: &Tree, clause: &Clause) -> bool {
    use Pattern::{Constructor, List, Number};
    tree[clause.patterns]
        .iter()
        .any(|&p| matches!(tree[p], List { .. } | Number { .. } | Constructor { .. }))
}

fn write_entry(
    id: usize,
    row: &Row,
    tags: &BTreeMap<&str, bool>,
    source: &mut String,
    text: &mut String,
    keys: &mut String,
    spans: &mut Spans,
) {
    let file = row.file;
    let tree = &file.ast.tree;
    let sig = row.signature;
    let clauses = row.clauses.as_slice();
    let pure = sig.map_or_else(|| !row.name.ends_with('!'), |s| s.ty.arrow() == Arrow::Pure);
    let params = sig.map_or(&[][..], |s| &tree[s.ty.parameters]);
    let arity = clauses.first().map_or(params.len(), |c| c.patterns.len());
    let callable = pure && arity > 0 && !clauses.is_empty();
    let slot = if callable { id } else { 0 };
    let matched = clauses.first().is_some_and(|c| matches_head(tree, c));
    let cases = clauses.iter().any(|c| needs_cases(tree, c));
    let start = text.len();
    text.push_str(&file.module);
    let body = text.len();
    let first = spans.len();
    pack_body(row, text, spans, arity);
    spans[first..].sort_unstable();
    let errors = sig.and_then(|s| outcome(file, s.ty.result, tags));
    let errors = errors.unwrap_or_default();
    let open = sig
        .filter(|s| s.constraints.is_empty())
        .and_then(|s| crate::clauses::open_result(tree, &file.text, s.ty))
        .unwrap_or_default();
    let op = row
        .op
        .map_or_else(|| "None".to_owned(), |op| format!("Some(Op::{op})"));
    writeln!(
        source,
        "Entry {{ slot:{slot}, lambdas:{first}..{}, key:{}, start:0x{start:04x}, name_len:{}, \
        module_len:{}, source_len:{}, arity:{arity}, op:{op}, matched:{matched}, \
        cases:{cases}, open:{open}, errors:{errors} }},",
        spans.len(),
        keys.len(),
        row.key.len(),
        file.module.len(),
        text.len() - body
    )
    .unwrap();
    keys.push_str(&row.key);
}

fn definitions<'a>(
    file: &'a File,
    prelude: &File,
    rules: &mut Rules<'a>,
) -> impl Iterator<Item = Row<'a>> + use<'a> {
    let mut rows = BTreeMap::new();
    let mut add = |owner: &'a str, item| {
        let (name, sig, clause) = match item {
            MethodItem::Signature(s) => (s.name, Some(s), None),
            MethodItem::Clause(c) => (c.name, None, Some(c)),
            _ => return,
        };
        let name = name.text(&file.text);
        let row = rows.entry((owner, name)).or_insert_with(|| Row {
            key: format!("{owner}.{name}"),
            file,
            owner,
            name,
            signature: None,
            clauses: Vec::new(),
            op: None,
        });
        row.signature = sig.or(row.signature);
        row.clauses.extend(clause);
    };
    for &item in &file.ast.items {
        match item {
            Item::Signature(s) => add(&file.module, MethodItem::Signature(s)),
            Item::Clause(c) => add(&file.module, MethodItem::Clause(c)),
            Item::Data(d) => {
                role(prelude, file, d, rules);
                for &m in &file.ast.tree[d.methods] {
                    add(d.name.text(&file.text), m);
                }
            }
            _ => (),
        }
    }
    rows.into_values()
}

type Tags = &'static [(&'static str, usize)];

fn representation(module: &str) -> Option<(&'static str, Tags)> {
    Some(match module {
        "nat" => ("Nat", &[("Zero", 0), ("Succ", 1)]),
        "int" => ("Int", &[("Pos", 1), ("NegSucc", 1)]),
        "list" => ("List", &[("Nil", 0), ("Cons", 2)]),
        "bool" => ("Bool", &[("False", 0), ("True", 0)]),
        "result" => ("Result", &[("Ok", 1), ("Error", 1)]),
        "u8" => ("U8", &[]),
        "u16" => ("U16", &[]),
        "u32" => ("U32", &[]),
        "u64" => ("U64", &[]),
        "f64" => ("F64", &[]),
        "str" => ("Str", &[]),
        "host" => ("Host", &[]),
        _ => return None,
    })
}

fn imported(prelude: &File, module: &str, name: &str) -> bool {
    let tree = &prelude.ast.tree;
    let text = &prelude.text;
    for item in &prelude.ast.items {
        if let Item::Import(import) = item
            && let Imported::Names(names) = import.imported
            && tree[import.path]
                .last()
                .is_some_and(|n| n.text(text) == module)
        {
            return tree[names].iter().any(|n| n.exported.text(text) == name);
        }
    }
    false
}

fn host_streams<'a>(file: &'a File, repr: DataRepresentation, rules: &mut Rules<'a>) -> Option<()> {
    let tree = &file.ast.tree;
    let DataRepresentation::Wrapper(id) = repr else {
        return None;
    };
    let Type::Record { fields, .. } = tree[id] else {
        return None;
    };
    for (field, role) in [("stdin", "Stdin"), ("stdout", "Stdout")] {
        let stream = tree[fields]
            .iter()
            .find(|f| f.name.text(&file.text) == field)
            .unwrap();
        if let Type::Named { name, .. } = tree[stream.ty] {
            rules.types.insert(role, name.text(&file.text));
        }
    }
    Some(())
}

// These modules supply the representations understood by the native ABI.
// Keep the spelling from each declaration for the generated Rust constants.
fn role<'a>(prelude: &File, file: &'a File, d: DataDecl, rules: &mut Rules<'a>) {
    let (module, text, ast) = (file.module.as_str(), &file.text, &file.ast);
    let Some((role, tags)) = representation(module) else {
        return;
    };
    let tree = &ast.tree;
    let name = d.name.text(text);
    if role != "Host" && !imported(prelude, module, name) {
        return;
    }
    let constructors = &tree[d.constructors()];
    let arities = constructors.iter().map(|c| c.fields.len());
    if !arities.eq(tags.iter().map(|t| t.1)) {
        return;
    }
    if role == "Host" && host_streams(file, d.representation, rules).is_none() {
        return;
    }
    assert!(
        rules.types.insert(role, name).is_none(),
        "ambiguous {role} representation"
    );
    for (c, &(tag, _)) in constructors.iter().zip(tags) {
        rules.types.insert(tag, c.name.text(text));
    }
}

/// The library's modules, with those of one target.
fn read_library(target: &str) -> Vec<File> {
    let mut files = Vec::new();
    for dir in ["", "float", "targets/shared", target] {
        for file in fs::read_dir(format!("../library/{dir}")).unwrap() {
            let path = file.unwrap().path();
            if path.extension().is_none_or(|ext| ext != "fn") {
                continue;
            }
            let stem = path.file_stem().unwrap().to_str().unwrap();
            let module = if dir == "targets/shared" {
                format!("shared.{stem}")
            } else {
                stem.to_owned()
            };
            files.push(File::new(module, fs::read_to_string(&path).unwrap()));
        }
    }
    for (module, name) in [("list", "sort"), ("placeholder", "placeholder")] {
        let text = fs::read_to_string(format!("library/{name}.fn")).unwrap();
        files.push(File::new(module.to_owned(), text));
    }
    files
}

/// A kind of machine, and the modules that its programs can use.
struct Platform {
    name: &'static str,
    files: Vec<File>,
    /// The compiler's own versions of modules that `Host` uses.
    own: Vec<File>,
}

impl Platform {
    /// `column` is where `numbers.txt` has the numbers for the platform.
    fn read(name: &'static str, target: &str, column: usize) -> Self {
        let read = |file: &str| fs::read_to_string(format!("library/host/{file}")).unwrap();
        let text = read("numbers.txt");
        let rows = text
            .lines()
            .filter(|l| !l.starts_with('#') && !l.is_empty());
        let rows = rows.map(|l| l.split(' ').collect::<Vec<_>>());
        let numbers = rows.filter_map(|row| Some((row[0], *row.get(column)?)));
        let numbers = numbers.collect();
        let (_, system) = name.split_once('-').unwrap();
        let mut text = read(&format!("{system}.fn"));
        if system != "wasi" {
            text.insert_str(0, &read("system.fn"));
        }
        let system = numbered(&text, &numbers);
        Self {
            name,
            files: read_library(target),
            own: [("appkit", read("appkit.fn")), ("system", system)]
                .map(|(m, text)| File::new(m.to_owned(), text))
                .into(),
        }
    }
}

/// Put a number in place of each name such as `sys_…`.
fn numbered(text: &str, numbers: &BTreeMap<&str, &str>) -> String {
    let (start, _) = text.split_once("sys_").unwrap_or((text, ""));
    let mut out = start.to_owned();
    for part in text.split("sys_").skip(1) {
        let end = part.find(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        let (name, rest) = part.split_at(end.unwrap_or(part.len()));
        out.push_str(if numbers[name] == "-" {
            "0"
        } else {
            numbers[name]
        });
        out.push_str(rest);
    }
    out
}

/// Pack the floating point helpers with the private definitions they use.
fn floats(files: &[File], module: &str, parts: &[&str], exports: &str) -> File {
    let file = |name: &str| files.iter().find(|f| f.module == name).unwrap();
    let mut text = exports.to_owned();
    for &name in parts {
        let (_, rest) = file(name)
            .text
            .split_once("\nexport {")
            .expect("an export list");
        text.push_str(rest.split_once('}').unwrap().1);
    }
    if !matches!(module, "float_text" | "float_trig") {
        return File::new(module.to_owned(), text);
    }
    // The format and trigonometry helpers each have a private `scaled`.
    let f = file("f64");
    for item in &f.ast.items {
        let (name, span) = match item {
            Item::Signature(s) => (s.name, s.span),
            Item::Clause(c) => (c.name, c.span),
            _ => continue,
        };
        if (module == "float_text")
            != matches!(
                name.text(&f.text),
                "widened" | "fused64" | "unpack64" | "rounded64" | "integral64" | "wrap64"
            )
        {
            continue;
        }
        text.push_str(span.text(&f.text));
        text.push('\n');
    }
    if module == "float_text" {
        text.push_str(&fs::read_to_string("library/float_text.fn").unwrap());
    }
    File::new(module.to_owned(), text)
}

fn qualify_duplicates(rows: &mut [Row]) {
    // Several modules define their own private Label type.
    rows.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    for group in rows.chunk_by_mut(|a, b| a.key == b.key) {
        if group.len() > 1 {
            for row in group {
                row.key = format!("{}.{}", row.file.module, row.key);
            }
        }
    }
    rows.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    assert!(rows.windows(2).all(|w| w[0].key < w[1].key));
}

fn operations<'a>(rules: &mut Rules<'a>, rows: &mut [Row<'a>]) -> String {
    let variants = rules.analyze(rows);
    let mut source = String::from(
        r#"#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "A changed library can omit any recognized operation")]
pub(crate) enum Op {
"#,
    );
    for op in variants {
        writeln!(source, "{op},").unwrap();
    }
    source.push_str("}\n");
    source
}

fn entries(source: &mut String, rows: &[Row], tags: &BTreeMap<&str, bool>) {
    source.push_str(
        "#[allow(clippy::unreadable_literal, reason = \"generated\")]\n\
        pub(crate) static STANDARD: &[Entry] = &[\n",
    );
    // Keep lookup keys together and all three tables free of relocations.
    let mut text = String::new();
    let mut keys = String::new();
    let mut spans = Vec::new();
    // Each slot has the number of a definition, counting from one.
    let mut slots = vec![0; (2 * rows.len()).next_power_of_two()];
    let last = slots.len() - 1;
    for (i, row) in rows.iter().enumerate() {
        let (owner, name) = row.key.rsplit_once('.').unwrap();
        // The top bits depend on every letter.
        let mut slot = usize::try_from(hash(owner, name) >> 16).unwrap() & last;
        while slots[slot] != 0 {
            slot = (slot + 1) & last;
        }
        slots[slot] = i + 1;
        write_entry(i + 1, row, tags, source, &mut text, &mut keys, &mut spans);
    }
    writeln!(source, "];\nconst TEXT: &str = {text:?};").unwrap();
    writeln!(source, "const KEYS: &str = {keys:?};").unwrap();
    signatures(source, rows);
    writeln!(source, "static SLOTS: [u16; {}] = {slots:?};", slots.len()).unwrap();
    writeln!(source, "const SPANS: &[(u16,u16,u8)] = &{spans:?};").unwrap();
}

/// The signatures as text, for the pass that infers those of a program.
fn signatures(source: &mut String, rows: &[Row]) {
    let mut text = String::new();
    let mut ends = Vec::new();
    for row in rows {
        if let Some(sig) = row.signature {
            text.push_str(sig.span.text(&row.file.text));
        }
        ends.push(text.len());
    }
    writeln!(source, "const SIGNATURES: &str = {text:?};").unwrap();
    writeln!(source, "static ENDS: &[u32] = &{ends:?};").unwrap();
}

/// The module, name and text of each type, without its methods.
fn declarations(source: &mut String, files: &[File]) {
    source.push_str("pub(crate) static DECLARATIONS: &[(&str, &str, &str)] = &[\n");
    let mut names = std::collections::BTreeSet::new();
    for file in files {
        for item in &file.ast.items {
            let (name, span) = match item {
                Item::Data(d) => (d.name, d.span),
                Item::Alias(a) => (a.name, a.span),
                Item::Constraints(c) => (c.name, c.span),
                _ => continue,
            };
            let name = name.text(&file.text);
            let text = span.text(&file.text);
            let text = text.split_once(".(").map_or(text, |t| t.0);
            if names.insert(name) {
                writeln!(source, "({:?}, {name:?}, {text:?}),", file.module).unwrap();
            }
        }
    }
    source.push_str("];\n");
}

/// The errors in a result, as a bit for each, if it names them.
fn outcome(file: &File, id: TypeId, tags: &BTreeMap<&str, bool>) -> Option<u64> {
    let tree = &file.ast.tree;
    let Type::Named { arguments, .. } = tree[id] else {
        return None;
    };
    let &[_, errors] = &tree[arguments] else {
        return None;
    };
    let Type::Variants { constructors, .. } = tree[errors] else {
        return None;
    };
    tree[constructors].iter().try_fold(0, |all, c| {
        let at = tags.keys().position(|t| *t == c.name.text(&file.text))?;
        Some(all | 2 << at)
    })
}

/// The error tags in the signatures of the library, and whether reading the
/// input can return each.
fn tags<'a>(rows: &[Row<'a>]) -> BTreeMap<&'a str, bool> {
    fn add<'a>(file: &'a File, id: TypeId, host: bool, tags: &mut BTreeMap<&'a str, bool>) {
        let tree = &file.ast.tree;
        let Type::Named { arguments, .. } = tree[id] else {
            return;
        };
        for &t in &tree[arguments] {
            if let Type::Variants { constructors, .. } = tree[t] {
                for c in &tree[constructors] {
                    *tags.entry(c.name.text(&file.text)).or_default() |= host;
                }
            }
            add(file, t, host, tags);
        }
    }
    let mut tags = BTreeMap::new();
    for row in rows {
        if let Some(sig) = row.signature
            && let host = sig.ty.arrow() != Arrow::Pure
            && (!host || row.op.is_some())
        {
            add(row.file, sig.ty.result, host, &mut tags);
        }
    }
    tags
}

fn definitions_and_rules(files: &[File]) -> (Vec<Row<'_>>, Rules<'_>) {
    let prelude = files
        .iter()
        .find(|f| f.module == "prelude")
        .expect("library prelude");
    let mut rules = Rules::default();
    let mut rows = Vec::new();
    for file in files {
        rows.extend(definitions(file, prelude, &mut rules));
    }
    qualify_duplicates(&mut rows);
    (rows, rules)
}

/// Keep the prelude's member requirements even though packed code omits them.
fn bounds(out: &mut String, files: &[File]) {
    let prelude = files
        .iter()
        .find(|f| f.module == "prelude")
        .expect("prelude");
    let names = prelude
        .imports()
        .flat_map(|(_, imports)| imports)
        .map(|n| n.local.text(&prelude.text));
    let names: Vec<_> = names.collect();
    writeln!(out, "pub(crate) const PRELUDE: &[&str] = &{names:?};").unwrap();
    out.push_str("pub(crate) const BOUNDS: &[(&str, &[crate::index::Bound<'static>])] = &[");
    for f in files {
        file_bounds(out, f, prelude);
    }
    out.push_str("];\n");
}

fn file_bounds(out: &mut String, f: &File, prelude: &File) {
    let tree = &f.ast.tree;
    for item in &f.ast.items {
        let Item::Constraints(alias) = item else {
            continue;
        };
        let name = alias.name.text(&f.text);
        if !imported(prelude, &f.module, name) {
            continue;
        }
        write!(out, "({name:?}, &[").unwrap();
        for c in &tree[alias.constraints] {
            let faun_syntax::ast::Constraint::Member {
                variable,
                member,
                ty,
                ..
            } = c
            else {
                continue;
            };
            let i = tree[alias.parameters]
                .iter()
                .position(|p| p.text(&f.text) == variable.text(&f.text))
                .unwrap();
            write!(
                out,
                "crate::index::Bound {{variable:{i}, name:{:?}, arity:{}, result:None}},",
                member.text(&f.text),
                ty.parameters.len()
            )
            .unwrap();
        }
        out.push_str("]),");
    }
}

fn float_modules(files: &[File]) -> [File; 7] {
    let text = floats(files, "float_text", &["wide", "format"], "");
    let trig = floats(
        files,
        "float_trig",
        &["wide", "pair", "trig"],
        "export {sine_moderate, cosine_moderate, sine_large, cosine_large}\n",
    );
    let f32 = files.iter().find(|f| f.module == "f32").unwrap();
    let mut names = f32.imports().filter(|i| i.0 == "format");
    let (_, names) = names.next().expect("what `f32` imports");
    let names = names.iter().map(|e| {
        let all = if e.constructors { ".*" } else { "" };
        format!("{}{all}, ", e.exported.text(&f32.text))
    });
    let exports = format!("export {{{}}}\n", names.collect::<String>());
    let format = floats(files, "float_format", &["wide", "format"], &exports);
    let powers = &["pair", "exponential"];
    let logs = &["pair", "wide", "logarithm"];
    let exp = floats(files, "float_exp", powers, "export {exp64,tanh64}\n");
    let log = floats(files, "float_log", logs, "export {log64}\n");
    let exp32 = floats(files, "float_exp32", powers, "export {exp32, tanh32}\n");
    let single_log = floats(files, "float_log32", logs, "export {log32}\n");
    [text, trig, format, exp, log, exp32, single_log]
}

const LINUX: &str = "targets/x86_64-linux";

pub(crate) fn generate() {
    println!("cargo:rerun-if-changed=../library");
    println!("cargo:rerun-if-changed=library");
    let platforms = [
        Platform::read("x86_64-linux", LINUX, 1),
        Platform::read("aarch64-linux", LINUX, 2),
        Platform::read("aarch64-macos", "targets/aarch64-macos", 3),
        Platform::read("wasm32-wasi", "targets/wasm32-wasi", 4),
    ];
    let files = &platforms[0].files;
    let (mut rows, mut rules) = definitions_and_rules(files);
    let mut source = operations(&mut rules, &mut rows);
    let tags = tags(&rows);
    entries(&mut source, &rows, &tags);
    let tags: Vec<_> = tags.into_iter().collect();
    writeln!(
        source,
        "pub(crate) const TAGS: &[(&str, bool)] = &{tags:?};"
    )
    .unwrap();
    bounds(&mut source, files);
    declarations(&mut source, files);
    packed::write(&mut source, &platforms, &float_modules(files));
    source.push_str("pub(crate) mod ty {\n");
    for role in [
        "Nat", "Zero", "Succ", "List", "Cons", "Nil", "Int", "Pos", "NegSucc", "U8", "U16", "U32",
        "U64", "F64", "Bool", "True", "False", "Result", "Ok", "Error", "Host", "Stdout", "Stdin",
        "Str",
    ] {
        let constant = role.to_uppercase();
        let name = rules.types[role];
        writeln!(source, "pub(crate) const {constant}: &str = {name:?};").unwrap();
    }
    source.push_str("}\n");
    let output = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("standard.rs");
    fs::write(output, source).unwrap();
}

#[cfg(test)]
mod tests {
    use super::{BTreeMap, File, LINUX, definitions_and_rules, read_library};
    use faun_syntax::lex::Kind;
    use std::collections::BTreeSet;

    /// The operation that each definition is recognized as.
    type Operations = BTreeMap<(String, String), &'static str>;

    fn recognize(files: &[File]) -> Operations {
        let (mut rows, mut rules) = definitions_and_rules(files);
        rules.analyze(&mut rows);
        let ops = rows.iter().filter_map(|row| Some((row, row.op?)));
        ops.map(|(row, op)| ((row.owner.to_owned(), row.name.to_owned()), op))
            .collect()
    }

    /// The library after a change to the text of one module.
    fn change(module: &str, old: &str, new: &str) -> Operations {
        let mut files = read_library(LINUX);
        let file = files.iter_mut().find(|f| f.module == module).unwrap();
        assert!(file.text.contains(old));
        *file = File::new(module.to_owned(), file.text.replace(old, new));
        recognize(&files)
    }

    fn rename(file: &File, names: &BTreeSet<String>, types: &[&str]) -> File {
        let mut text = String::new();
        let mut end = 0;
        let mut previous = None;
        for token in &file.tokens {
            let start = usize::try_from(token.start).unwrap();
            let word = token.text(&file.text);
            text.push_str(&file.text[end..start]);
            match token.kind {
                Kind::Ident if previous != Some(Kind::KwImport) && names.contains(word) => {
                    text.push_str("new_");
                }
                Kind::TypeIdent if types.contains(&word) => text.push_str("New"),
                _ => {}
            }
            text.push_str(word);
            end = start + word.len();
            previous = Some(token.kind);
        }
        text.push_str(&file.text[end..]);
        File::new(file.module.clone(), text)
    }

    #[test]
    fn recognize_the_library_under_other_names() {
        let files = read_library(LINUX);
        let before = recognize(&files);
        // Programs call the host by name.
        let mut names: BTreeSet<_> = before.keys().map(|key| key.1.clone()).collect();
        names.retain(|n| !n.ends_with('!'));
        names.insert("range_from".to_owned());
        let types = [
            "List", "Nil", "Cons", "Nat", "Zero", "Succ", "Bool", "True", "False", "Int", "Pos",
            "NegSucc", "U8", "U16", "U32", "U64", "F64", "Result", "Ok", "Error", "Host", "Stdout",
            "Stdin", "Str",
        ];
        let renamed: Vec<_> = files.iter().map(|f| rename(f, &names, &types)).collect();
        let expected: Operations = before
            .into_iter()
            .map(|((owner, name), op)| {
                let name = if names.contains(&name) {
                    format!("new_{name}")
                } else {
                    name
                };
                ((format!("New{owner}"), name), op)
            })
            .collect();
        assert_eq!(recognize(&renamed), expected);
    }

    #[test]
    fn a_changed_body_is_no_longer_recognized() {
        let size = ("List".to_owned(), "size".to_owned());
        assert_eq!(recognize(&read_library(LINUX)).get(&size), Some(&"Size"));
        let after = change("list", "1 + size(tail)", "2 + size(tail)");
        assert_eq!(after.get(&size), None);
        // `Nat.min` and every definition that calls it.
        let after = change(
            "nat",
            "min(a, b) -> (a <= b).select(a, b)",
            "min(a, b) -> a + b",
        );
        for key in [("Nat", "min"), ("List", "sort")] {
            let key = (key.0.to_owned(), key.1.to_owned());
            assert_eq!(after.get(&key), None, "{key:?}");
        }
    }
}
