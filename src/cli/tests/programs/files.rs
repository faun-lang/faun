//! Files where the system does something less usual.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::fs;
use std::process::Command;

use crate::support;

/// Runs the package's program for `target` where its source is.
fn run_within(package: &support::Package, target: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["run", "--target", target, "main.fn"])
        .current_dir(package.root())
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "{target}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// A size can be past a word on a 32-bit target, and past what any list there
/// contains.
#[test]
fn large_files_have_their_size() {
    let package = support::Package::new(
        "large-file",
        r#"import faun.host {Files, IoError}

        main!(host) -> (
          read = read!(host.files)
          host.println!("${read}")
          host.exit!(0)
        )

        read! : Files => Result(Str, IoError)
        read!(files) -> (
          file = files.open!("large")?
          size = file.size!()
          last = file.read_at!(4999999998, 10)
          end = file.read_at!(5000000000, 10)
          file.close!()?
          Ok("${size} ${last} ${end}")
        )"#,
    );
    let large = fs::File::create(package.root().join("large")).unwrap();
    large.set_len(5_000_000_000).unwrap();
    for target in ["x86_64-linux", "wasm32-wasi"] {
        assert_eq!(
            run_within(&package, target),
            "Ok(\"Ok(5000000000) Ok(Data([0, 0])) Ok(End)\")\n",
            "{target}"
        );
    }
}

#[test]
fn a_directory_opens_but_does_not_read() {
    let package = support::Package::new(
        "read-directory",
        r#"main!(host) -> (
          host.files.open!("folder") is Ok(folder) else return host.exit!(2)
          read = folder.read_all!()
          _ = folder.close!()
          host.println!("${read}")
          host.exit!(0)
        )"#,
    );
    fs::create_dir(package.root().join("folder")).unwrap();
    for target in ["x86_64-linux", "wasm32-wasi"] {
        assert_eq!(
            run_within(&package, target),
            "Error(IsADirectory)\n",
            "{target}"
        );
    }
}

const SAVES: &str = r#"package {
  uses: {
    save: "LIBRARY"
  }
}

import save {save!}

main!(host) -> (
  ["file", "folder", "none/file"].each!(|name| (
    saved = save!(host.files, host.entropy, name, "new".to_utf8())
    host.println!("${saved}")
  ))
  host.exit!(0)
)
"#;

/// `save!` leaves the name with what it had, and nothing beside it, where the
/// last step fails.
#[test]
fn a_failed_save_changes_nothing() {
    let library = support::library("save").join("src/save");
    let package = support::Package::empty("save");
    let source = SAVES.replace("LIBRARY", library.to_str().unwrap());
    package.write("main.fn", &source);
    for target in ["x86_64-linux", "wasm32-wasi"] {
        fs::write(package.root().join("file"), "old").unwrap();
        fs::create_dir_all(package.root().join("folder")).unwrap();
        assert_eq!(
            run_within(&package, target),
            "Ok({})\nError(IsADirectory)\nError(Missing)\n",
            "{target}"
        );
        assert_eq!(
            fs::read_to_string(package.root().join("file")).unwrap(),
            "new"
        );
        let mut names: Vec<_> = fs::read_dir(package.root())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, ["file", "folder", "main.fn"], "{target}");
    }
}
