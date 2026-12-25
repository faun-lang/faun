//! Tests that every type the checker infers can be written as a signature.
//!
//! Each top-level definition without a signature is given its inferred type as
//! one. The program must still check, and the type of each definition must stay
//! the same.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use faun_frontend::check::written_scheme;
use faun_x86_64::X86_64_LINUX;

use crate::support::{self, Package};

/// Returns the written type of each top-level definition in `entry`'s own file,
/// by the line where the definition starts.
fn inferred(entry: &Path) -> Result<BTreeMap<usize, (String, String)>, String> {
    let platform = faun_driver::platform(&X86_64_LINUX);
    let resolved = faun_frontend::resolve_package(entry, &platform, support::packages(entry))
        .map_err(|error| error.message)?;
    let checked = faun_frontend::check_resolved(resolved).map_err(|error| error.message)?;
    let symbols = &checked.context.symbols;
    let mut types = BTreeMap::new();
    for function in &checked.program.functions {
        let location = checked.context.location(function.module, function.span);
        let name = symbols.spelling(function.name);
        // A method is indented in its type's block.
        if location.path != entry || location.column != 1 || !location.text.starts_with(name) {
            continue;
        }
        let written = written_scheme(&function.scheme, symbols);
        // A result row a caller may extend is written `_`, by design
        // (docs/language/data.md), so it is not checked here.
        if result(&written).contains('*') {
            continue;
        }
        types.insert(location.line, (name.to_owned(), written));
    }
    Ok(types)
}

/// Returns the result of a written function type, which is the part after its
/// outermost arrow.
fn result(written: &str) -> &str {
    let written = written.split(" where ").next().unwrap_or(written);
    let mut depth = 0_i32;
    let mut after = 0;
    let bytes = written.as_bytes();
    for (at, byte) in bytes.iter().enumerate() {
        match byte {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'-' | b'=' if depth == 0 && bytes.get(at + 1) == Some(&b'>') => after = at + 2,
            _ => {}
        }
    }
    &written[after..]
}

/// Adds `Host` to the imports of a program, because a signature of `main!`
/// names it.
fn importing_host(source: &str) -> String {
    if source.contains("import faun.host {") {
        if source.contains("import faun.host {Host") {
            return source.to_owned();
        }
        return source.replacen("import faun.host {", "import faun.host {Host, ", 1);
    }
    // A `package` header stays the first line.
    format!("{source}\nimport faun.host {{Host}}\n")
}

/// Returns `source` with a signature for each unsigned definition that is in
/// `types`. The signature of a value is the type of its result.
fn signed(source: &str, types: &BTreeMap<usize, (String, String)>) -> String {
    let lines: Vec<&str> = source.lines().collect();
    let mut output = String::new();
    for (at, line) in lines.iter().enumerate() {
        if let Some((name, written)) = types.get(&(at + 1)) {
            let previous = at.checked_sub(1).map_or("", |before| lines[before]);
            if !previous.starts_with(&format!("{name} :")) {
                let after = line[name.len()..].trim_start();
                let written = match written.strip_prefix("() -> ") {
                    Some(result) if after.starts_with('=') => result,
                    _ => written,
                };
                writeln!(output, "{name} : {written}").unwrap();
            }
        }
        output.push_str(line);
        output.push('\n');
    }
    output
}

/// Gives each unsigned definition its inferred type as a signature, and checks
/// that every type stays the same. Returns how many definitions were signed.
fn assert_writable(name: &str, source: &str) -> usize {
    let source = &importing_host(source);
    let package = Package::verbatim(name, source);
    let before = inferred(&package.entry()).unwrap_or_else(|error| panic!("{name}: {error}"));
    let rewritten = signed(source, &before);
    let signed_count = rewritten.lines().count() - source.lines().count();
    fs::write(package.entry(), &rewritten).unwrap();
    let after = inferred(&package.entry()).unwrap_or_else(|error| {
        panic!("{name} with its inferred signatures: {error}\n{rewritten}")
    });
    let after: BTreeMap<_, _> = after.into_values().collect();
    for (name_written, written) in before.values() {
        assert_eq!(
            after.get(name_written),
            Some(written),
            "{name}: `{name_written}` signed as `{written}`"
        );
    }
    signed_count
}

/// Unsigned definitions that read fields, update records, take bounds and
/// build tags.
const FIXTURE: &str = "Point : {x: Nat, y: Nat}.(
  of(x, y) -> Point({x, y})
  sum(p) -> p.x + p.y
)

x_of(v) -> v.x
both(v) -> v.x + v.y
deep(r) -> r.at.x
xs(ps) -> ps.map(|p| p.x)
named(r) -> r.name.size() + r.x
bumped(r) -> {x: r.x + 1, *r}
double(n) -> n.add(n)
total(xs) -> xs.fold(0, |sum, x| sum + x)
found(n) -> if n > 3 then Found(n) else Missing
point_x(p) -> Point.sum(p) + p.x
limit = 7

main!(host) -> (
  r = {x: 1, y: 2, name: \"r\", at: {x: 3}}
  n = x_of(r) + both(r) + deep(r) + named(r) + bumped(r).x + double(2) + total([1, 2])
  m = xs([r]).size() + point_x(Point.of(1, 2)) + limit
  host.exit!(U8.wrap(n + m + (if found(n) is Found(k) then k else 0)))
)
";

#[test]
fn inferred_types_of_field_reads_are_writable() {
    assert_eq!(assert_writable("written-fields", FIXTURE), 10);
}

/// The examples and the backend tests' Advent of Code days, whose definitions
/// are mostly unsigned.
#[test]
fn inferred_types_of_the_examples_are_writable() {
    let crates = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut programs: Vec<PathBuf> = ["../examples", "machine/tests/support/aoc"]
        .iter()
        .flat_map(|directory| fs::read_dir(crates.join(directory)).unwrap())
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "fn"))
        .collect();
    programs.sort();
    let mut signed = 0;
    for program in &programs {
        let source = fs::read_to_string(program).unwrap();
        // A program that imports a module beside it needs more than one file.
        if source
            .lines()
            .any(|line| line.starts_with("import ") && !line.contains("faun."))
        {
            continue;
        }
        signed += assert_writable(support::file_name(program), &source);
    }
    assert!(signed > 5, "only {signed} definitions were unsigned");
}
