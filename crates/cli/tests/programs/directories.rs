//! Listing and inspecting directories, as programs run on this machine. Only
//! x86-64 Linux has built them.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::support;
use crate::support::Ran;

/// Lists where it runs twice, then inspects and opens each name it is
/// passed in what it listed. The entries are sorted, since the system
/// chooses their order.
const PROBE: &str = r#"import std.host {Host, Directory, OpenError}

    main! : Host => []
    main!(host) -> (
      opened = host.directories.open!(".")
      opened is Ok(root) else return host.exit!(1)
      first = root.entries!()
      second = root.entries!()
      host.println!("same ${first == second}")
      shown = first is (
        Ok(entries) then entries.map(|entry| "${entry.name} ${entry.kind}").sort()
        Err(error) then ["${error}"]
      )
      _ = host.print_lines!(shown)
      host.args!().drop(1).each!(|arg| (
        name = Str.from_utf8(arg).ok_or("?")
        inspected = root.inspect!(name)
        listed = listed!(root.open_directory!(name))
        host.println!("${name}: ${inspected} ${listed}")
      ))
      _ = root.close!()
      host.exit!(0)
    )

    # How many entries the directory holds, which this closes, or the error
    # opening or listing it met.
    listed! : Result(Directory, OpenError) => Str
    listed!(Ok(directory)) -> (
      listed = directory.entries!()
      _ = directory.close!()
      listed is (
        Ok(entries) then "${entries.len()}"
        Err(error) then "${error}"
      )
    )
    listed!(Err(error)) -> "${error}""#;

/// The probe, built, and a fresh directory for it to run in, both removed
/// with the package.
struct Probe {
    _package: support::Package,
    program: PathBuf,
    tree: PathBuf,
}

fn probe(name: &str) -> Probe {
    let package = support::Package::new(name, PROBE);
    let program = package.entry().with_extension("");
    let Ran { status, stderr, .. } = support::faun(
        &["build", &format!("--output={}", program.display())],
        &package.entry(),
        &[],
        b"",
    );
    assert_eq!(status, Some(0), "{stderr}");
    let tree = package.root().join("tree");
    fs::create_dir(&tree).unwrap();
    Probe {
        _package: package,
        program,
        tree,
    }
}

fn run(probe: &Probe, args: &[&str]) -> String {
    let output = Command::new(&probe.program)
        .args(args)
        .current_dir(&probe.tree)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// A file, an empty file, a directory holding one file, and a link to the
/// first file and to the directory.
fn plant_each_kind(tree: &Path) {
    fs::write(tree.join("big"), vec![7; 12345]).unwrap();
    fs::write(tree.join("empty"), b"").unwrap();
    fs::create_dir(tree.join("folder")).unwrap();
    fs::write(tree.join("folder/inside"), b"x").unwrap();
    std::os::unix::fs::symlink("big", tree.join("to-big")).unwrap();
    std::os::unix::fs::symlink("folder", tree.join("to-folder")).unwrap();
}

/// Each kind is reported as it is, never through a link. A name of more
/// than one part, or one that is `.` or `..`, is rejected.
#[test]
fn lists_and_inspects_without_following_links() {
    let probe = probe("directories-kinds");
    plant_each_kind(&probe.tree);
    let names = [
        "big",
        "to-big",
        "folder",
        "to-folder",
        "missing",
        "..",
        ".",
        "",
        "folder/inside",
        "../tree",
    ];
    let folder = folder_size(&probe.tree);
    assert_eq!(
        run(&probe, &names),
        format!(
            "same True\n\
             big Regular\n\
             empty Regular\n\
             folder Folder\n\
             to-big Link\n\
             to-folder Link\n\
             big: Ok({{kind: Regular, size: 12345}}) NotADirectory\n\
             to-big: Ok({{kind: Link, size: 3}}) NotADirectory\n\
             folder: Ok({{kind: Folder, size: {folder}}}) 1\n\
             to-folder: Ok({{kind: Link, size: 6}}) NotADirectory\n\
             missing: Err(NotFound) NotFound\n\
             ..: Err(Escapes) Escapes\n\
             .: Err(Malformed) Malformed\n\
             : Err(Malformed) Malformed\n\
             folder/inside: Err(Malformed) Malformed\n\
             ../tree: Err(Malformed) Malformed\n"
        )
    );
}

/// What the system says a directory's size is, which depends on its
/// filesystem.
fn folder_size(tree: &Path) -> u64 {
    use std::os::unix::fs::MetadataExt;
    fs::symlink_metadata(tree.join("folder")).unwrap().size()
}

/// A directory takes several reads, and listing it again starts over.
#[test]
fn lists_more_than_one_read_holds() {
    let probe = probe("directories-many");
    let tree = &probe.tree;
    for n in 0..5000 {
        fs::write(
            tree.join(format!("item{n:04}-with-a-longer-name.fire")),
            b"",
        )
        .unwrap();
    }
    let said = run(&probe, &[]);
    let lines: Vec<&str> = said.lines().collect();
    assert_eq!(lines[0], "same True");
    let mut expected: Vec<String> = (0..5000)
        .map(|n| format!("item{n:04}-with-a-longer-name.fire Regular"))
        .collect();
    expected.sort();
    assert_eq!(lines[1..], expected);
}

/// A name that is not UTF-8 is an error, never skipped or changed.
#[test]
fn rejects_a_name_that_is_not_text() {
    let probe = probe("directories-bytes");
    let tree = &probe.tree;
    fs::write(tree.join("fine"), b"").unwrap();
    let name = std::ffi::OsStr::from_bytes(b"not\xfftext");
    fs::write(tree.join(name), b"").unwrap();
    assert_eq!(run(&probe, &[]), "same True\nInvalidUtf8\n");
}

/// An empty directory lists nothing, not `.` and `..`.
#[test]
fn lists_an_empty_directory() {
    let probe = probe("directories-empty");
    assert_eq!(run(&probe, &[]), "same True\n");
}
