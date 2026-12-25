//! Helpers for the targets' tests. They compile Faun source, and check that a
//! target's routines match its Faun package.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use faun_machine::ir::Program;
use faun_machine::targets::Target;
use faun_syntax::ast::{Item, MethodItem, Name};

/// Lowers a Faun application to the machine IR `target` compiles.
///
/// # Errors
/// Reports any error in the source.
pub fn lower(text: &str, target: &dyn Target) -> Result<Program, String> {
    let barb = application(text, target)?;
    Ok(crate::lower_to_machine_ir(
        &crate::optimize(barb, target),
        target,
    )?)
}

/// Like [`lower`], but counts the bits of a word as on a target that has no
/// instructions for it. Each count runs the body of its Faun definition.
///
/// # Errors
/// As [`lower`].
pub fn walking_counts(text: &str, target: &dyn Target) -> Result<Program, String> {
    let barb = application(text, target)?;
    let routines = target.routines().with_counts(barb::Counts::NONE);
    faun_machine::lower_to_machine_ir(&faun_machine::optimize(barb, &routines), &routines)
}

/// Like [`lower`], but doesn't optimize Barb, so that a test can use shapes
/// that the optimizer would remove.
///
/// # Errors
/// As [`lower`].
pub fn unoptimized(text: &str, target: &dyn Target) -> Result<Program, String> {
    let barb = application(text, target)?;
    let facts = faun_machine::ir::barb_target(&barb, &target.routines());
    let built = barb::test_support::unoptimized(barb, &facts);
    Ok(crate::lower_to_machine_ir(&built, target)?)
}

/// Lowers a program that runs a Faun package's expectations and prints the
/// number of each one that fails.
///
/// # Errors
/// As [`lower`].
pub fn expectations(text: &str, target: &dyn Target) -> Result<Program, String> {
    with_source(text, |path| expectations_at(path, target))
}

/// Lowers the program that `faun test` runs second. It evaluates the `failed`
/// expectations again and prints the values of their parts.
///
/// The other result reads what the program prints.
///
/// # Errors
/// As [`lower`].
pub fn explanation(
    text: &str,
    failed: Vec<usize>,
    target: &dyn Target,
) -> Result<(Program, faun_frontend::Explained), String> {
    crate::load_standard();
    with_source(text, |path| {
        let platform = crate::platform(target);
        let tests = faun_frontend::lower_tests_to_barb(path, &platform)?;
        let mut explained = tests.explain(failed, &platform)?;
        let barb = std::mem::take(&mut explained.barb);
        let program = crate::lower_to_machine_ir(&crate::optimize(barb, target), target)?;
        Ok((program, explained))
    })
}

/// [`expectations`] of the package whose entry is at `path`.
///
/// # Errors
/// As [`lower`].
pub fn expectations_at(path: &Path, target: &dyn Target) -> Result<Program, String> {
    crate::load_standard();
    let tests = faun_frontend::lower_tests_to_barb(path, &crate::platform(target))?;
    Ok(crate::lower_to_machine_ir(
        &crate::optimize(tests.barb, target),
        target,
    )?)
}

/// [`expectations`] of the standard library.
///
/// # Errors
/// As [`lower`].
pub fn standard_expectations(target: &dyn Target) -> Result<Program, String> {
    expectations_at(faun_frontend::standard_path(), target)
}

fn application(text: &str, target: &dyn Target) -> Result<barb::Program, String> {
    crate::load_standard();
    with_source(text, |path| {
        Ok(faun_frontend::lower_to_barb(
            path,
            &crate::platform(target),
        )?)
    })
}

/// Calls `compile` with the path of a temporary file that contains `text`,
/// because the frontend reads applications from files.
fn with_source<T>(text: &str, compile: impl FnOnce(&Path) -> T) -> T {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let at = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("faun-source-{}-{at}", std::process::id()));
    fs::create_dir_all(&dir).expect("a scratch directory");
    let path = dir.join("main.fn");
    fs::write(&path, text).expect("somewhere to write the source");
    let compiled = compile(&path);
    fs::remove_dir_all(dir).expect("the scratch source to go");
    compiled
}

/// What a target declares and the compiler gives a body: `faun_frontend`'s `workers` to
/// those about threads, and `faun_barb`'s `pausing` to those about tasks.
const WRITTEN_BY_COMPILER: [&str; 9] = [
    "start_worker!",
    "pack",
    "unpack",
    "start_task!",
    "pause_task!",
    "resume_task!",
    "wrap",
    "unwrap",
    "key_of",
];

/// Checks a target's routines against its Faun package. The target must provide
/// every function that the package declares without a body, except those in
/// [`WRITTEN_BY_COMPILER`].
///
/// Each name in `table`, the routines that `target` performs, must be listed
/// once. It must be one of those functions, or a routine that the compiler
/// calls itself at some level of the target.
///
/// # Panics
/// Panics if a check fails.
pub fn check_routines(target: &dyn Target, table: impl IntoIterator<Item = &'static str>) {
    let package = target.name();
    let declared = declared(package);
    assert!(!declared.is_empty());
    for name in &declared {
        assert_ne!(
            target.provides(name),
            WRITTEN_BY_COMPILER.contains(&name.as_str()),
            "{package}'s {name} is a routine or the compiler's to write"
        );
    }
    let compiler: Vec<_> = std::iter::once(target)
        .chain(target.levels().iter().copied())
        .map(Target::routines)
        .collect();
    let mut names = BTreeSet::new();
    for name in table {
        assert!(names.insert(name), "{package} has {name} twice");
        assert!(
            declared.contains(name) || compiler.iter().any(|routines| routines.get(name).is_some()),
            "{package}'s {name} is neither declared nor called by the compiler"
        );
    }
}

/// Returns the functions and methods that a target's Faun package declares
/// without a body, by the name the compiler calls them.
fn declared(package: &str) -> BTreeSet<String> {
    let path: PathBuf = [
        env!("CARGO_MANIFEST_DIR"),
        "../../library/targets",
        package,
        "system.fn",
    ]
    .iter()
    .collect();
    let source = fs::read_to_string(path).expect("the target's system module");
    let module = faun_syntax::parse(&source).expect("a module that parses");
    let top = module.items.iter().map(|item| match item {
        Item::Signature(signature) => (Some(signature.name), None),
        Item::Clause(clause) => (None, Some(clause.name)),
        _ => (None, None),
    });
    let mut names = bodyless(&source, top);
    for item in &module.items {
        if let Item::Data(data) = item {
            let methods = module.tree[data.methods].iter().map(|method| match method {
                MethodItem::Signature(signature) => (Some(signature.name), None),
                MethodItem::Clause(clause) => (None, Some(clause.name)),
                _ => (None, None),
            });
            names.extend(bodyless(&source, methods));
        }
    }
    names
}

/// Returns the names that have a signature in `items` but no clause.
fn bodyless(
    source: &str,
    items: impl Iterator<Item = (Option<Name>, Option<Name>)>,
) -> BTreeSet<String> {
    let (mut signed, mut defined) = (BTreeSet::new(), BTreeSet::new());
    for (signature, clause) in items {
        signed.extend(signature.map(|name| name.text(source).to_owned()));
        defined.extend(clause.map(|name| name.text(source).to_owned()));
    }
    signed.difference(&defined).cloned().collect()
}
