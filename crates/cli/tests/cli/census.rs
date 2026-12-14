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
