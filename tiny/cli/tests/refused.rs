//! Check refusals with and without an entry point. For files without one,
//! a trivial entry leaves every definition in the file unreachable.
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    thread,
};

const THREADS: usize = 4;

fn cases(has_main: bool) -> Vec<(String, PathBuf)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folder = root.join("../../src/cli/tests/refused");
    let mut cases = Vec::new();
    for entry in fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_str().unwrap().to_owned();
        let file = if path.is_dir() {
            path.join("main.fn")
        } else {
            path
        };
        if file.extension().is_some_and(|e| e == "fn")
            && fs::read_to_string(&file).unwrap().contains("main!") == has_main
        {
            cases.push((name, file));
        }
    }
    cases
}

fn accepts(file: &Path, image: &Path) -> bool {
    let result = Command::new(env!("CARGO_BIN_EXE_tiny-core"))
        // Other targets also refuse the programs that use files or tasks.
        .args(["build", "--target", "x86_64-linux"])
        .arg(file)
        .arg("-o")
        .arg(image)
        .output()
        .unwrap();
    match result.status.code() {
        Some(0) => true,
        Some(1) => false,
        _ => panic!("the compiler failed on {}: {result:?}", file.display()),
    }
}

#[test]
fn refuses_what_the_full_compiler_refuses() {
    let cases = cases(true);
    let accepted: Vec<_> = thread::scope(|s| {
        let parts = cases.chunks(cases.len().div_ceil(THREADS)).enumerate();
        #[expect(clippy::needless_collect, reason = "every thread starts first")]
        let work: Vec<_> = parts
            .map(|(i, part)| {
                let image = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("refused-{i}.out"));
                s.spawn(move || {
                    let part = part.iter().filter(|c| accepts(&c.1, &image));
                    part.map(|c| c.0.as_str()).collect::<Vec<_>>()
                })
            })
            .collect();
        work.into_iter().flat_map(|w| w.join().unwrap()).collect()
    });
    assert!(accepted.is_empty(), "{accepted:?}");
}

/// Keep the path so imports resolve beside the original file. Check the
/// exact outstanding set so a fix and a regression cannot cancel out.
#[test]
fn checks_unused_definitions() {
    use faun_tiny_x86_64::{Helper, X86_64Linux};
    const TARGET: X86_64Linux = X86_64Linux(include!(concat!(env!("OUT_DIR"), "/x86_64-linux.rs")));
    let mut accepted = std::collections::BTreeSet::new();
    for (name, path) in cases(false) {
        let mut source = fs::read_to_string(&path).unwrap();
        // An empty file only fails because it has no definitions.
        let code = source.lines().map(str::trim);
        if code.filter(|s| !s.is_empty()).any(|s| !s.starts_with('#')) {
            source.push_str("\n\nmain!(host) -> host.exit!(0)\n");
        }
        if faun_tiny::compile(&TARGET, path.to_str().unwrap(), &source).is_ok() {
            accepted.insert(name);
        }
    }
    let outstanding = include_str!("accepted.txt")
        .lines()
        .map(str::to_owned)
        .collect();
    let new = &accepted - &outstanding;
    let fixed = &outstanding - &accepted;
    assert!(
        new.is_empty() && fixed.is_empty(),
        "new {new:?}, fixed {fixed:?}"
    );
}

#[test]
fn lend_and_transfer_files_across_calls() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/files");
    let image = Path::new(env!("CARGO_TARGET_TMPDIR")).join("files.out");
    for name in ["batch", "copy", "pieces", "resource-list", "trickle"] {
        assert!(
            accepts(&examples.join(format!("{name}.fn")), &image),
            "{name}"
        );
    }
}
