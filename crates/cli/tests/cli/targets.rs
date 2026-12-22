//! Exercise target selection, runtime argument forwarding and the
//! representation of a sum carrying a byte sequence through the real CLI.

use crate::support::{Package, Ran, faun};
use std::process::Command;

const BYTE_RESULT: &str = r"pick : (Nat, List(U8)) -> Result(List(U8), U8)
        pick(0, _) -> Error(11)
        pick(_, bytes) -> Ok(bytes)
        answer : Result(List(U8), U8) -> U8
        answer(Ok(bytes)) -> bytes.get(0).ok_or(9)
        answer(Error(code)) -> code
        expect answer(pick(0, [7])) == 11
        main!(host) -> (
          args = host.args!()
          count = args.size()
          host.exit!(answer(pick(count - 1, [U8.wrap(count)])))
        )";

#[test]
fn both_arms_run() {
    let package = Package::new("byte-result-targets", BYTE_RESULT);
    for target in ["wasm32-wasi", "mos6502-sim65"] {
        for (args, expected) in [(vec![], 11), (vec!["a", "b"], 3)] {
            let Ran {
                status,
                stderr: said,
                ..
            } = faun(&["run", "--target", target], &package.entry(), &args, b"");
            assert_eq!(status, Some(expected), "{target}: {said}");
        }
        let Ran {
            status,
            stderr: said,
            ..
        } = faun(&["test", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {said}");
    }
}

#[test]
fn apple_silicon_builds_hello() {
    let source =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/minimal-hello.fn");
    let dir = Package::new("macho-greeting", "main!(host) -> host.exit!(0)");
    let path = dir.entry().with_file_name("greeting");
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["build", "--target", "aarch64-macos", "-o"])
        .arg(&path)
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let image = std::fs::read(&path).unwrap();
    assert_eq!(&image[..8], &[0xcf, 0xfa, 0xed, 0xfe, 0x0c, 0, 0, 1]);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let result = Command::new(&path).output().unwrap();
        assert!(result.status.success());
        assert_eq!(result.stdout, b"Hello, world!");
    }
}

#[test]
fn symbols_say_where_source_defines_main() {
    let package = Package::new("debug-lines", "main!(host) -> host.exit!(0)");
    let build = |flags: &[&str]| {
        let path = package.entry().with_file_name("image");
        let output = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["build", "--target", "x86_64-linux"])
            .args(flags)
            .arg("-o")
            .arg(&path)
            .arg(package.entry())
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        std::fs::read(&path).unwrap()
    };
    let contains = |image: &[u8], text: &[u8]| image.windows(text.len()).any(|at| at == text);

    let described = build(&["--symbols"]);
    let file = package.entry();
    let file = file.file_name().unwrap().as_encoded_bytes();
    assert!(contains(&described, b".debug_line\0"));
    assert!(contains(&described, &[file, b"\0"].concat()));

    let plain = build(&[]);
    assert!(!contains(&plain, b".debug"));
    assert!(!contains(&plain, file));
}

#[test]
fn shared_facts_lower() {
    let package = Package::new(
        "semantic-targets",
        r"
        compare : (F32, Nat) -> Bool
        compare(value, 0) -> (4.0 - value).sign_bit()
        compare(value, n) -> compare(value, n - 1)
        main!(host) -> (
          args = host.args!()
          count = args.size()
          value = F32.of_bits(U32.wrap(0x40800000 + count))
          rotated = U8.wrap(count).rotate_left(count)
          host.exit!(compare(value, count).select(rotated, 99))
        )
    ",
    );
    for target in ["wasm32-wasi", "mos6502-sim65"] {
        let Ran {
            status,
            stderr: said,
            ..
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(2), "{target}: {said}");
    }
}

/// Fused products, square roots and counts of ones, which some levels give
/// instructions of their own.
const LEVELED: &str = r"sum : (Nat, F64, U64) -> (F64, U64)
        sum(0, total, ones) -> (total, ones)
        sum(n, total, ones) -> (
          x = F64.round_of_nat(n) * 0.37
          sum(n - 1, x.fma(x + 0.1, total * 0.5) + x.sqrt(), ones + U64.wrap(U64.wrap(n * 2654435761).count_ones()))
        )
        main!(host) -> (
          args = host.args!()
          (total, ones) = sum(1000 + args.size(), 0.0, 0)
          host.println!(total.inspect())
          host.println!(ones.inspect())
          host.exit!(0)
        )";

/// A level changes how fast a program runs, never what it prints.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn every_level_prints_the_same() {
    let package = Package::new("leveled", LEVELED);
    let mut levels = vec!["x86-64-v1", "x86-64-v2", "native"];
    if std::arch::is_x86_feature_detected!("fma") && std::arch::is_x86_feature_detected!("avx2") {
        levels.push("x86-64-v3");
    }
    let printed: Vec<_> = levels
        .iter()
        .map(|level| {
            let ran = faun(&["run", "--level", level], &package.entry(), &[], b"");
            assert_eq!(ran.status, Some(0), "{level}: {}", ran.stderr);
            ran.stdout
        })
        .collect();
    assert!(
        printed.iter().all(|out| *out == printed[0]),
        "{levels:?}: {printed:?}"
    );
}

#[test]
fn a_level_must_be_one_the_target_has() {
    let package = Package::new("unleveled", "main!(host) -> host.exit!(0)");
    for (command, said) in [
        (
            &["check", "--target", "wasm32-wasi", "--level", "x86-64-v3"][..],
            "wasm32-wasi has no levels; `--level` applies to x86_64-linux and x86_64-windows",
        ),
        (
            &["check", "--target", "aarch64-macos", "--level", "native"],
            "aarch64-macos has no levels",
        ),
        (
            &["check", "--target", "x86_64-linux", "--level", "x86-64-v5"],
            "expected x86-64-v1, x86-64-v2, x86-64-v3, x86-64-v4 or native",
        ),
    ] {
        let ran = faun(command, &package.entry(), &[], b"");
        assert_eq!(ran.status, Some(2), "{command:?}: {}", ran.stderr);
        assert!(ran.stderr.contains(said), "{command:?}: {}", ran.stderr);
    }
    let ran = faun(
        &[
            "check",
            "--target",
            "x86_64-windows",
            "--level",
            "x86-64-v4",
        ],
        &package.entry(),
        &[],
        b"",
    );
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
}
