//! Checks that every host in a tier gives the tier's methods the same types.
//!
//! A program that uses only what several hosts share must build for each of
//! them. Each file under `host-surface/` lists a tier's methods with their
//! types. The tiers are the streams that every host has, the additions of an
//! operating system, sockets, tasks, workers and cores.
//!
//! Each target in a tier must accept its file, and each target outside must
//! reject it. The test fails if a method's type changes on one host, or if a
//! host gains or loses a tier. It doesn't check methods that only one host has.

use crate::support;
use crate::support::{Ran, faun};
use std::path::{Path, PathBuf};

fn standard() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library")
}

/// Returns the name of every target's Faun package.
fn targets() -> Vec<String> {
    let mut targets: Vec<_> = std::fs::read_dir(standard().join("targets"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("host.fn").exists())
        .map(|path| path.file_name().unwrap().to_str().unwrap().to_owned())
        .collect();
    targets.sort();
    targets
}

const TIERS: [(&str, &[&str]); 6] = [
    (
        "streams",
        &[
            "x86_64-linux",
            "x86_64-windows",
            "aarch64-macos",
            "wasm32-wasi",
            "mos6502-sim65",
        ],
    ),
    (
        "hosted",
        &[
            "x86_64-linux",
            "x86_64-windows",
            "aarch64-macos",
            "wasm32-wasi",
        ],
    ),
    ("network", &["x86_64-linux", "aarch64-macos"]),
    ("tasks", &["x86_64-linux", "aarch64-macos"]),
    ("workers", &["x86_64-linux"]),
    ("cores", &["x86_64-linux"]),
];

#[test]
fn hosts_in_tier_agree() {
    for (tier, supporting) in TIERS {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/host-surface")
            .join(format!("{tier}.fn"));
        for target in &targets() {
            let Ran {
                status,
                stderr: said,
                ..
            } = faun(&["check", "--target", target], &path, &[], b"");
            if supporting.contains(&target.as_str()) {
                assert_eq!(status, Some(0), "{target} should answer for {tier}: {said}");
            } else {
                assert_ne!(status, Some(0), "{target} answers for {tier}, not listed");
            }
        }
    }
}

/// A program may build its own `Host`, because the constructors of the
/// capabilities inside are private to the target's package.
///
/// A host may export the constructors only of `Host`, records of capabilities,
/// and plain data that grants no access.
#[test]
fn no_capability_is_exported_open() {
    const OPEN: [&str; 7] = [
        "Host",
        "Pins",
        "OutputMode",
        "EditMode",
        "Pull",
        "Source",
        "WindowEvent",
    ];
    for target in &targets() {
        let host = std::fs::read_to_string(standard().join("targets").join(target).join("host.fn"))
            .unwrap();
        let (_, exports) = host
            .split_once("\nexport {")
            .unwrap_or_else(|| panic!("{target} exports nothing"));
        let (exports, _) = exports.split_once('}').unwrap();
        for open in exports
            .split([',', '\n'])
            .filter_map(|name| name.trim().strip_suffix(".*"))
        {
            assert!(OPEN.contains(&open), "{target} exports `{open}.*`");
        }
    }
}

/// The standard package's own tests don't run the expectations in the modules
/// that targets share, such as the poller's bookkeeping.
///
/// They also miss the ones about how each system lays out the data it reads and
/// writes.
#[test]
fn target_expectations_hold() {
    let standard = standard();
    for module in [
        "shared/shared.fn",
        "x86_64-linux/host.fn",
        "x86_64-windows/text.fn",
        "x86_64-windows/environment.fn",
    ] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["test"])
            .arg(standard.join("targets").join(module))
            .env("FAUN_LIBRARY", &standard)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{module}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

/// The library's own expectations try only a few key shifts and index sizes, to
/// stay cheap enough for every target. This tries them all.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn hash_and_index_hold_at_every_shift_and_size() {
    const SPREADS: &str = "
expect List.range(59).all(|shift| (
  digests = List.range(64).map(|n| mixer_finish(mixer_seeded(0).write_u64(U64.wrap(n) << shift)))
  Set.of_list(digests.map(|digest| digest >> 58)).size() > 16
))
";
    const NAMES_PLACES: &str = "
expect List.range(60).drop(4).all(|bits| (
  mask = index_mask(2.pow(bits))
  wide = index_mask(2.pow(bits + 1))
  position = 2.pow(bits - 1)
  [0, 1, 0x123456789abcdef0, 0xffffffffffffffff].all(|digest| (
    entry = entry_of(digest, mask, position)
    home_of(entry, mask) == home_of(digest, mask) &
      home_of(entry, mask) <= mask &
      (entry & (mask | !wide)) == entry_of(digest, wide, position)
  ))
))
";
    let package = support::Package::new("every-shift", "");
    let root = package.entry().with_file_name("library");
    copy_standard(&standard(), &root);
    for target in ["shared", "x86_64-linux"] {
        let target = Path::new("targets").join(target);
        copy_standard(&standard().join(&target), &root.join(&target));
    }
    for (module, expectation) in [("mixer.fn", SPREADS), ("map.fn", NAMES_PLACES)] {
        let module = root.join(module);
        let text = std::fs::read_to_string(&module).unwrap();
        std::fs::write(&module, [text.as_str(), expectation].concat()).unwrap();
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
            .arg("test")
            .arg(&module)
            .env("FAUN_LIBRARY", &root)
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{said}");
    }
}

/// These modules import their own target's `system` and `calls`, so they can't
/// move into the package that targets share. Each target has a copy, and the
/// copies must match.
#[test]
fn copied_target_modules_agree() {
    let packages = standard().join("targets");
    let targets = targets();
    // sim65 has no way to read or write at a position in a file.
    let hosted = ["x86_64-windows", "wasm32-wasi"];
    // Only the hosts with a network have tasks and can wait for standard input.
    let networked = ["x86_64-linux", "aarch64-macos"];
    let everywhere: Vec<_> = targets.iter().map(String::as_str).collect();
    let without_tasks: Vec<_> = everywhere
        .iter()
        .copied()
        .filter(|target| !networked.contains(target))
        .collect();
    for (module, among) in [
        (
            "streams.fn",
            &[&hosted[..], &["mos6502-sim65"]].concat()[..],
        ),
        ("files.fn", &[hosted, networked].concat()),
        ("streams.fn", &networked),
        ("clocks.fn", &without_tasks),
        ("clocks.fn", &networked),
        ("tasks.fn", &networked),
        ("loop.fn", &networked),
        ("orders.fn", &networked),
        ("entropy.fn", &everywhere),
        ("environment.fn", &networked),
        ("paths.fn", &networked),
    ] {
        let copies: Vec<_> = among
            .iter()
            .map(|target| packages.join(target).join(module))
            .filter(|path| path.exists())
            .map(|path| (std::fs::read_to_string(&path).unwrap(), path))
            .collect();
        assert!(copies.len() > 1, "{module} is copied");
        for (text, path) in &copies[1..] {
            assert!(text == &copies[0].0, "{} differs", path.display());
        }
    }
}

/// Builds the example in `docs/targets.md`, the smallest package that can run a
/// program.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn guide_package_runs() {
    let notes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs");
    let guide = std::fs::read_to_string(notes.join("targets.md")).unwrap();
    let blocks: Vec<&str> = guide
        .split("```ruby ignore\n")
        .skip(1)
        .map(|block| block.split("```").next().unwrap())
        .collect();
    let [system, host, program] = blocks[..] else {
        panic!("the guide has a system, a host and a program");
    };
    let package = support::Package::new("guide-target", program);
    let root = package.entry().with_file_name("library");
    copy_standard(&standard(), &root);
    let target = root.join("targets/x86_64-linux");
    std::fs::create_dir_all(&target).unwrap();
    std::fs::write(target.join("system.fn"), system).unwrap();
    std::fs::write(target.join("host.fn"), host).unwrap();
    let ran = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("run")
        .arg(package.entry())
        .env("FAUN_LIBRARY", &root)
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stderr), "");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "hello from 42\n");
}

/// Copies the standard library without its targets.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn copy_standard(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap();
        if path.is_file() {
            std::fs::copy(&path, to.join(name)).unwrap();
        } else if name != "targets" {
            copy_standard(&path, &to.join(name));
        }
    }
}
