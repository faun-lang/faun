#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::process::Command;

use crate::support::Package;

#[test]
fn census_keeps_stdout_and_balances_a_growing_list() {
    let package = Package::new(
        "census",
        r#"
    main!(host) -> (
        args = host.args!()
        Nat.from_utf8(args.get(1).ok_or([])) is Ok(n) else return host.exit!(2)
        values = n.times([], |xs| xs.append(xs.size() % 251))
        host.println!("${values.size()} ${values.last().ok_or(0)}")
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

/// A sort needs the list and one more of the same length. The first pass shares
/// the list it reads. If the list stayed shared, the second pass would copy it
/// again.
#[test]
fn a_sort_holds_two_lists_at_most() {
    let package = Package::new(
        "sort-room",
        r#"
    main!(host) -> (
        args = host.args!()
        Nat.from_utf8(args.get(1).ok_or([])) is Ok(n) else return host.exit!(2)
        sorted = List.range(n).map(|at| U64.wrap(at) * 0x9e3779b97f4a7c15).sort()
        host.println!("${sorted.fold(0, |digest, value| digest * 31 + value)}")
        host.exit!(0)
    )"#,
    );
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("census")
        .arg(package.entry())
        .args(["--", "100000"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    let live = report["peak_live"]["live"].as_u64().unwrap();
    assert!((1_600_000..2_000_000).contains(&live), "{live}");
}

#[test]
fn code_counts_bulk_bytes_and_skips_the_continuation_on_early_exit() {
    let package = Package::new(
        "code",
        r#"
        main!(host) -> (
            args = host.args!()
            args.get(1).try_map(Nat.from_utf8) is Ok(n) else return host.exit!(0)
            bytes = List.repeat(U8.wrap(n), n)
            digest = bytes.fold(0, |digest, byte| (digest * 2 + byte.to_nat()) % 251)
            if digest != 177 return host.exit!(1)
            host.println!(Str.from_ascii(bytes).ok_or(""))
            host.exit!(0)
        )"#,
    );
    // 577 wraps to the letter A. The fold must run once per byte, so its count
    // of 577 is checked separately from the bulk fill. The ASCII check may read
    // a word at a time.
    for size in [None, Some("577")] {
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
            assert_eq!(output.stdout, format!("{}\n", "A".repeat(577)).as_bytes());
            assert!(runs.iter().any(|r| r["bytes"] == 577));
            assert!(
                runs.iter()
                    .any(|r| r["executions"] == 577 && r["loop_depth"] != 0)
            );
        } else {
            assert!(output.stdout.is_empty());
            assert!(runs.iter().all(|r| r["bytes"].as_u64().unwrap_or(0) == 0));
        }
    }
}

#[test]
fn a_fold_stops_at_the_first_decisive_element() {
    let package = Package::new(
        "search",
        r"
        scan : List(U8) -> Result(Nat, U8)
        scan(xs) -> xs.fold(Ok(0), |state, x| state is (
          Error(e) then Error(e)
          Ok(n) then (if x == '!' then Error(x) else Ok(n + 1))
        ))
        main!(host) -> (
          read = host.stdin.read_all!()
          bytes = read.ok_or([])
          found = bytes.fold(False, |seen, x| seen | x == '!')
          host.println!(found.inspect())
          host.println!(scan(bytes) is (
            Error(e) then e.inspect()
            Ok(n) then n.inspect()
          ))
          host.exit!(0)
        )",
    );
    let branches = |input: &[u8], expected| count_branches(&package, &[], input, expected);
    let mut bytes = vec![b'x'; 8192];
    let miss = branches(&bytes, "False\n8192\n");
    bytes[0] = b'!';
    let first = branches(&bytes, "True\n33\n");
    bytes.reverse();
    let last = branches(&bytes, "True\n33\n");
    assert!(first * 10 < miss.min(last));
}

#[test]
fn a_fused_range_stops_at_the_first_decisive_element() {
    let package = Package::new(
        "range-search",
        r"
        main!(host) -> (
          args = host.args!()
          args.get(1).try_map(Nat.from_utf8) is Ok(at) else return host.exit!(2)
          found = List.range(8192).fold(False, |seen, x| seen | x == at)
          answer = List.range(8192).fold(Ok(0), |state, x| state is (
            Error(e) then Error(e)
            Ok(n) then (if x == at then Error(x) else Ok(n + 1))
          ))
          host.println!(found.inspect())
          host.println!(answer is (
            Error(e) then e.inspect()
            Ok(n) then n.inspect()
          ))
          host.exit!(0)
        )",
    );
    let first = count_branches(&package, &["0"], b"", "True\n0\n");
    let last = count_branches(&package, &["8191"], b"", "True\n8191\n");
    let miss = count_branches(&package, &["8192"], b"", "False\n8192\n");
    assert!(first * 10 < miss.min(last));
}

#[test]
fn a_decisive_update_needs_no_next_element() {
    let package = Package::new(
        "cases-search",
        r#"
        Search : [Looking, Hit(Nat), Past]

        main!(host) -> (
          host.args!().get(1).try_map(Nat.from_utf8) is Ok(n) else return host.exit!(2)
          host.args!().get(2).try_map(Nat.from_utf8) is Ok(at) else return host.exit!(2)
          found = List.range(n).keep_if(|x| x < 8).fold(True, |ok, x| ok & x != at)
          answer = List.range(n).keep_if(|x| x < 8).fold(Looking, |state, x| state is (
            Hit(i) then Hit(i)
            Past then Past
            Looking then (if x == at then Hit(x + 10) if x == 7 then Past else Looking)
          ))
          host.println!(found.inspect())
          host.println!(answer is (
            Hit(i) then i.inspect()
            Past then "past"
            Looking then "miss"
          ))
          host.exit!(0)
        )"#,
    );
    let search = |n, at, expected| count_branches(&package, &[n, at], b"", expected);
    search("0", "7", "True\nmiss\n");
    search("7", "7", "True\nmiss\n");
    search("8", "9", "True\npast\n");
    let short = search("8", "7", "False\n17\n");
    let long = search("100000", "7", "False\n17\n");
    assert!(long < short * 2);
}

#[test]
fn distinct_continuing_states_survive_until_the_exit() {
    let package = Package::new(
        "progress-search",
        r#"
        State : [Start, Pending, Found(Nat)]

        main!(host) -> (
          args = host.args!()
          args.get(1).try_map(Nat.from_utf8) is Ok(n) else return host.exit!(2)
          answer = List.range(n).keep_if(|x| x < 8).fold(Start, |state, x| state is (
            Start then (if x == 6 then Pending else Start)
            Pending then (if x == 7 then Found(x) else Start)
            Found(i) then Found(i)
          ))
          host.println!(answer is (
            Start then "start"
            Pending then "pending"
            Found(i) then i.inspect()
          ))
          host.exit!(0)
        )"#,
    );
    let search = |n, expected| count_branches(&package, &[n], b"", expected);
    search("6", "start\n");
    search("7", "pending\n");
    let short = search("8", "7\n");
    let long = search("100000", "7\n");
    assert!(long < short * 2);
}

#[test]
fn a_chain_of_tests_stops_once_its_answer_is_decided() {
    let package = Package::new(
        "chain-search",
        r"
        costly : Nat -> Bool
        costly(x) -> List.range(x % 50).fold(0, |a, y| a + y * x) != 7

        main!(host) -> (
          args = host.args!()
          args.get(1).try_map(Nat.from_utf8) is Ok(n) else return host.exit!(2)
          args.get(2).try_map(Nat.from_utf8) is Ok(at) else return host.exit!(2)
          host.println!(List.range(n).fold(True, |ok, x| ok & x != at & costly(x)).inspect())
          host.println!(List.range(n).fold(False, |seen, x| seen | x == at | x == at + n).inspect())
          host.exit!(0)
        )",
    );
    let search = |n, at, expected| count_branches(&package, &[n, at], b"", expected);
    search("8", "9", "True\nFalse\n");
    let short = search("1000", "5", "False\nTrue\n");
    let long = search("100000", "5", "False\nTrue\n");
    assert!(long < short * 2);
}

#[test]
fn a_constant_the_step_keeps_ends_the_fold() {
    let package = Package::new(
        "constant-search",
        r#"
        main!(host) -> (
          args = host.args!()
          args.get(1).try_map(Nat.from_utf8) is Ok(n) else return host.exit!(2)
          args.get(2).try_map(Nat.from_utf8) is Ok(at) else return host.exit!(2)
          found = List.range(n).fold(Looking, |s, x| if x == at then Found else s)
          host.println!(found is (
            Found then "found"
            Looking then "miss"
          ))
          kept = List.range(n).fold(Start(n), |s, x| if x != at then s else Halt)
          host.println!(kept is (
            Start(k) then k.inspect()
            Halt then "halt"
          ))
          host.exit!(0)
        )"#,
    );
    let search = |n, at, expected| count_branches(&package, &[n, at], b"", expected);
    search("8", "9", "miss\n8\n");
    let short = search("1000", "5", "found\nhalt\n");
    let long = search("100000", "5", "found\nhalt\n");
    assert!(long < short * 2);
}

fn count_branches(package: &Package, args: &[&str], input: &[u8], expected: &str) -> u64 {
    let result = crate::support::faun(&["census", "--code"], &package.entry(), args, input);
    assert_eq!(result.status, Some(0), "{}", result.stderr);
    assert_eq!(result.stdout, expected);
    let report: serde_json::Value = serde_json::from_str(&result.stderr).unwrap();
    report["operations"]["branch"].as_u64().unwrap()
}

#[test]
fn a_search_and_a_sum_still_share_their_producer() {
    let package = Package::new(
        "shared-search",
        r"
        main!(host) -> (
          args = host.args!()
          args.get(1).try_map(Nat.from_utf8) is Ok(at) else return host.exit!(2)
          xs = List.range(8192).map(|n| (n * 7) % 8192)
          found = xs.fold(False, |seen, x| seen | x == at)
          total = xs.sum()
          host.println!(found.inspect())
          host.println!(total.inspect())
          host.exit!(0)
        )",
    );
    let result = crate::support::faun(&["census"], &package.entry(), &["0"], b"");
    assert_eq!(result.status, Some(0), "{}", result.stderr);
    assert_eq!(result.stdout, "True\n33550336\n");
    let report: serde_json::Value = serde_json::from_str(&result.stderr).unwrap();
    // The list has 8192 elements, so even one byte for each would reach this
    // limit.
    assert!(report["peak_live"]["live"].as_u64().unwrap() < 8192);
}

#[test]
fn a_program_that_fails_is_counted() {
    let package = Package::new("census-status", "main!(host) -> host.exit!(1)");
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("census")
        .arg(package.entry())
        .output()
        .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(report["end"]["live"], 0);
}
