//! Tests listing and inspecting directories, in programs that run on this
//! machine. Only the x86-64 Linux host has directories.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::support;
use crate::support::Ran;

/// Lists the directory it runs in twice. Then it inspects and opens each name
/// from its arguments, relative to that directory. The entries are sorted
/// because the system chooses their order.
const PROBE: &str = r#"import faun.host {Host, Directory, OpenError}

    main!(host) -> (
      opened = host.directories.open!(".")
      opened is Ok(root) else return host.exit!(1)
      first = root.entries!()
      second = root.entries!()
      host.println!("same ${first == second}")
      shown = first is (
        Ok(entries) then entries.map(|entry| "${entry.name} ${entry.kind}").sort()
        Error(error) then ["${error}"]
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
        Ok(entries) then "${entries.size()}"
        Error(error) then "${error}"
      )
    )
    listed!(Error(error)) -> "${error}""#;

/// The built probe and a new directory for it to run in. Both are removed with
/// the package.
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

/// Creates a file, an empty file, a directory with one file in it, and links to
/// the first file and to the directory.
fn plant_each_kind(tree: &Path) {
    fs::write(tree.join("big"), vec![7; 12345]).unwrap();
    fs::write(tree.join("empty"), b"").unwrap();
    fs::create_dir(tree.join("folder")).unwrap();
    fs::write(tree.join("folder/inside"), b"x").unwrap();
    std::os::unix::fs::symlink("big", tree.join("to-big")).unwrap();
    std::os::unix::fs::symlink("folder", tree.join("to-folder")).unwrap();
}

/// Each entry is reported as what it is, so a link is reported as a link. A
/// name with more than one part is rejected, and so are `.` and `..`.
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
             missing: Error(Missing) Missing\n\
             ..: Error(Escapes) Escapes\n\
             .: Error(Malformed) Malformed\n\
             : Error(Malformed) Malformed\n\
             folder/inside: Error(Malformed) Malformed\n\
             ../tree: Error(Malformed) Malformed\n"
        )
    );
}

/// Returns the size that the system gives for a directory, which depends on the
/// filesystem.
fn folder_size(tree: &Path) -> u64 {
    use std::os::unix::fs::MetadataExt;
    fs::symlink_metadata(tree.join("folder")).unwrap().size()
}

/// It takes several reads to list this directory. Listing it again must start
/// from the beginning.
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

/// A name that isn't UTF-8 is an error. It must never be skipped or changed.
#[test]
fn rejects_a_name_that_is_not_text() {
    let probe = probe("directories-bytes");
    let tree = &probe.tree;
    fs::write(tree.join("fine"), b"").unwrap();
    let name = std::ffi::OsStr::from_bytes(b"not\xfftext");
    fs::write(tree.join(name), b"").unwrap();
    assert_eq!(run(&probe, &[]), "same True\nNotUtf8\n");
}

/// The listing leaves out `.` and `..`, so an empty directory has no entries.
#[test]
fn lists_an_empty_directory() {
    let probe = probe("directories-empty");
    assert_eq!(run(&probe, &[]), "same True\n");
}
