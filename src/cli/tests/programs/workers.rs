//! Workers and channels, as programs run on this machine.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use crate::support;
use crate::support::{Package, Ran};

use std::io::{BufRead, BufReader, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn program(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/workers")
        .join(name)
}

fn run(name: &str, source: &str) -> Ran {
    support::faun(&["run"], &Package::new(name, source).entry(), &[], b"")
}

#[test]
fn values_cross_between_workers() {
    let ran = support::faun(&["run"], &program("scenes.fn"), &[], b"");
    assert_eq!(
        ran.stdout,
        "values: equal\n\
         joined late: 190\n\
         counted: sent 10000, received 10000, wrong 0\n\
         sizes: [0, 1, 7, 8, 9, 5000, 16370, 16384, 16390, 65536, 1000000]\n\
         sender closes: [] Ok(\"last\") Error(Ended) []\n\
         receiver closes: [] Error(Closed(\"late\"))\n\
         undelivered: Ok(\"one\") [] [\"two\", \"three\"]\n\
         full: sent 64, back 1000, told 1, again Ok({}), left 64\n\
         watched: Ok({}), done, received 5000, ended True\n\
         nested: 8\n\
         ends cross: deer? yes\n",
        "{}",
        ran.stderr
    );
}

/// Each round starts a worker and opens a channel, sends messages of many
/// sizes, and closes either end first. A wakeup that is lost never returns.
#[test]
fn no_message_is_lost_or_changed_over_many_rounds() {
    let ran = support::faun(&["run"], &program("stress.fn"), &["2000"], b"");
    assert_eq!(ran.stdout, "2000 rounds, 0 wrong\n", "{}", ran.stderr);
}

/// Four connections open at once are answered in the opposite order, which one
/// thread that serves them in turn could not do.
#[test]
fn sockets_cross_to_workers() {
    let package = Package::empty("worker-server");
    let built = package.root().join("server");
    let output = format!("--output={}", built.display());
    let ran = support::faun(&["build", &output], &program("server.fn"), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    let port = TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    let server = Command::new(&built)
        .args([port.to_string(), "8".to_owned()])
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    for _ in 0..2 {
        let mut streams: Vec<_> = (0..4).map(|_| connect(port)).collect();
        for (at, stream) in streams.iter_mut().enumerate().rev() {
            let sent = format!("line for {at}\n");
            stream.write_all(sent.as_bytes()).unwrap();
            let mut answer = String::new();
            BufReader::new(&*stream).read_line(&mut answer).unwrap();
            assert_eq!(answer, sent);
        }
        for stream in streams {
            stream.shutdown(Shutdown::Write).unwrap();
        }
    }
    let ended = server.wait_with_output().unwrap();
    assert_eq!(
        String::from_utf8(ended.stdout).unwrap(),
        "served [2, 2, 2, 2]\n"
    );
}

fn connect(port: u16) -> TcpStream {
    let started = Instant::now();
    loop {
        if let Ok(stream) = TcpStream::connect(("127.0.0.1", port)) {
            let limit = Some(Duration::from_secs(10));
            stream.set_read_timeout(limit).unwrap();
            return stream;
        }
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "the server listens"
        );
        std::thread::sleep(Duration::from_millis(10));
    }
}

/// Whatever ends the program ends it from a worker too.
#[test]
fn worker_ends_program() {
    let exits = run(
        "worker-exits",
        "main!(host) -> (
          host.workers.start!(host, |there| there.exit!(7)) is (
            Ok(worker) then worker.join!()
            Error(_) then host.exit!(1)
          )
        )",
    );
    assert_eq!(exits.status, Some(7), "{}", exits.stderr);
    let overflows = run(
        "worker-overflows",
        "main!(host) -> (
          host.workers.start!(100000000, |n| deep(n)) is (
            Ok(worker) then host.println!(\"${worker.join!()}\")
            Error(_) then {}
          )
          host.exit!(0)
        )

        deep : Nat -> Nat
        deep(0) -> 0
        deep(n) -> 1 + deep(n - 1) * 3 % 7",
    );
    assert_eq!(overflows.status, Some(3), "{}", overflows.stderr);
    assert_eq!(overflows.stderr, "stack overflow\n");
}

#[test]
fn worker_must_be_joined_and_captures_no_resource() {
    let unjoined = run(
        "worker-unjoined",
        "main!(host) -> (
          host.workers.start!(1, |n| n + 1) is (
            Ok(_) then {}
            Error(_) then {}
          )
          host.exit!(0)
        )",
    );
    assert_eq!(unjoined.status, Some(1));
    assert!(
        unjoined.stderr.contains("this `Worker` is never closed"),
        "{}",
        unjoined.stderr
    );
    let captures = run(
        "worker-captures-resource",
        "main!(host) -> (
          host.workers.channel!() is Ok((sender, receiver)) else return host.exit!(1)
          host.workers.start!(1, |n| sender.send!(n)) is (
            Ok(worker) then host.println!(\"${worker.join!().inspect()}\")
            Error(_) then {}
          )
          sender.close!()
          receiver.close!()
          host.exit!(0)
        )",
    );
    assert_eq!(captures.status, Some(1));
    assert!(
        captures
            .stderr
            .contains("this function captures a resource and runs on another thread"),
        "{}",
        captures.stderr
    );
}

/// Values and a capability, of which only the values are sent.
#[test]
fn worker_uses_what_its_function_captures() {
    let ran = run(
        "worker-captures",
        "main!(host) -> (
          names = host.args!().map(|_| [\"one\", \"two\"])
          large = 2.pow(100) + names.size()
          host.workers.start!(1, |n| (
            host.println!(names.flatten().inspect())
            large + n
          )) is (
            Ok(worker) then host.println!(\"${worker.join!()}\")
            Error(_) then {}
          )
          host.exit!(0)
        )",
    );
    assert_eq!(
        ran.stdout, "[\"one\", \"two\"]\n1267650600228229401496703205378\n",
        "{}",
        ran.stderr
    );
}

/// Nothing goes on beside a function run outside a task, so it runs on the program's own
/// thread, and no other is started. Nor is one where the call is found never to be made.
#[test]
fn no_thread_is_started_outside_a_task() {
    let ran = run(
        "worker-alone",
        "main!(host) -> (
          host.println!(\"${host.workers.run!(20, |n| n + 1)}\")
          host.exit!(0)
        )",
    );
    assert_eq!((ran.status, ran.stdout.as_str()), (Some(0), "21\n"));
    let never = run(
        "worker-never",
        "main!(host) -> (
          if [3, 1, 2].sort() == [1, 2, 3] then host.println!(\"sorted\")
          else host.println!(\"${host.cores.run!(4, |n| n + 1)}\")
          host.exit!(0)
        )",
    );
    assert_eq!((never.status, never.stdout.as_str()), (Some(0), "sorted\n"));
}
