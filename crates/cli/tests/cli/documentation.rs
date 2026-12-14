//! `faun docs`: the standard library's website, and what a package's
//! exports keep off its pages.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::support::Package;

fn document(entry: &Path, output: &Path) {
    let standard = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let ran = Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("docs")
        .arg(entry)
        .arg("-o")
        .arg(output)
        .env("FAUN_STD", &standard)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

#[test]
fn documents_standard_library() {
    let scratch = Package::empty("standard-docs");
    let site = scratch.root().join("site");
    let standard = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../std");
    document(&standard.join("std.fn"), &site);
    assert!(read(&site.join("index.html")).contains(r#"href="List.html""#));
    let list = read(&site.join("List.html"));
    assert!(list.contains(r#"id="map""#));
    assert!(list.contains(r#"<pre class="examples">"#));
    assert!(list.contains("<summary>Source</summary>"));
    assert!(read(&site.join("combinatorics/index.html")).contains(r#"href="../style.css""#));
    assert!(read(&site.join("search-index.js")).contains(r#"["List.map","List.html#map","#));
}

#[test]
fn shows_only_what_the_package_exports() {
    let scratch = Package::empty("sealed-docs");
    let entry = scratch.write(
        "boxes.fn",
        "# Boxes.\n\nexport {Box, wrap}\n\nBox : [Box(Nat)].(\n  \
         # The number inside.\n  get : Box -> Nat\n  get(Box(n)) -> n\n  \
         expect wrap(3).get() == 3\n)\n\n# A box around `n`.\nwrap : Nat -> Box\n\
         wrap(n) -> Box(helper(n))\n\nhelper : Nat -> Nat\nhelper(n) -> n\n",
    );
    let site = scratch.root().join("site");
    document(&entry, &site);
    let index = read(&site.join("index.html"));
    assert!(index.contains(r#"id="wrap""#));
    assert!(!index.contains(r#"id="helper""#));
    let page = read(&site.join("Box.html"));
    assert!(page.contains(r#"id="get""#));
    assert!(
        !page.contains("Box(Nat)"),
        "a sealed type hides its constructors"
    );
}
