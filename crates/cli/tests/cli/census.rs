#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::process::Command;

use crate::support::Package;

#[test]
fn census_keeps_stdout_and_balances_a_growing_list() {
    let package = Package::new(
        "census",
        r#"
    main!(host) -> (
        Nat.from_utf8(host.args.get(1).ok_or([])) is Ok(n) else return host.exit!(2)
        values = n.times([], |xs| xs.append(xs.len() % 251))
        host.println!("${values.len()} ${values.last().ok_or(0)}")
        host.exit!(0)
    )"#,
    );
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("census")
        .arg(package.entry())
        .args(["--", "500000"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        output.stdout,
        format!("500000 {}\n", 499_999 % 251).as_bytes()
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert!(report["peak_live"]["mapped"].as_u64().unwrap() > 0);
    assert_eq!(report["end"]["live"], 0);
    assert_eq!(report["acquisitions"], report["releases"]);
}

#[test]
fn code_counts_bulk_bytes_and_skips_the_continuation_on_early_exit() {
    let package = Package::new(
        "code",
        r#"
        main!(host) -> (
            host.args.get(1).and_then(Nat.from_utf8) is Ok(n) else return host.exit!(0)
            bytes = List.repeat(U8.wrap(65), n)
            host.println!(Str.from_ascii(bytes).ok_or(""))
            host.exit!(0)
        )"#,
    );
    for size in [None, Some("513")] {
        let output = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["census", "--code"])
            .arg(package.entry())
            .arg("--")
            .args(size)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let report: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(report["calls"]["exit!"], 1);
        assert_eq!(report["calls"]["write!"], u64::from(size.is_some()));
        let runs = report["runs"].as_array().unwrap();
        if size.is_some() {
            assert_eq!(output.stdout, format!("{}\n", "A".repeat(513)).as_bytes());
            assert!(runs.iter().any(|r| r["bytes"] == 513));
            assert!(
                runs.iter()
                    .any(|r| r["executions"] == 513 && r["loop_depth"] != 0)
            );
        } else {
            assert!(output.stdout.is_empty());
            assert!(runs.iter().all(|r| r["bytes"].as_u64().unwrap_or(0) == 0));
        }
    }
}
