//! Checks the programs in `src/cli/tests/refused`, which the full compiler
//! refuses. This compiler has to refuse them too. Only the ones with a `main!`
//! are here, because this compiler has nothing to do for the others.
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    thread,
};

const THREADS: usize = 4;

/// The programs that still compile. One declares a type without values but never uses
/// it, and only the hash of a dependency is wrong in the other.
const ACCEPTED: [&str; 2] = [
    "a_type_no_value_can_be_built_of",
    "a_url_dependency_names_its_bundle_by_hash",
];

/// The name and the file of each program that has a `main!`.
fn cases(folder: &Path) -> Vec<(String, PathBuf)> {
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
            && fs::read_to_string(&file).unwrap().contains("main!")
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
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let cases = cases(&root.join("../../src/cli/tests/refused"));
    let mut accepted: Vec<_> = thread::scope(|s| {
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
    // This compiler doesn't check yet that a program closes each file once.
    accepted.retain(|name| !name.contains("file"));
    accepted.sort_unstable();
    assert_eq!(accepted, ACCEPTED);
}
