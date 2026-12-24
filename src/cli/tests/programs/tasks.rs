//! Tasks that take turns, as programs run on this machine.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use crate::support;
use crate::support::Package;

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

fn at_root(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(name)
}

#[test]
fn tasks_take_turns_and_wait_for_threads() {
    let scenes = at_root("src/cli/tests/tasks/scenes.fn");
    let ran = support::faun(&["run"], &scenes, &[], b"");
    assert_eq!(
        ran.stdout,
        "both: Ok((1, \"two\"))\n\
         an error stops the other: True [True]\n\
         all: Ok([30, 10, 20]) True\n\
         first: Ok(\"quick\")\n\
         limits: True True True\n\
         a stop waits to finish: [True, True]\n\
         at most: True {left: 0, most: 3, open: 0, ran: 20}\n\
         abandoned: True\n\
         others go on during a job: True True\n\
         a job outlasts a stop: True\n\
         a thread's messages: Ok((199990000, \"other\")) 0\n\
         a stopped receiver: True Ok(\"later\")\n\
         a stopped sender: True True\n\
         numbers used again: 200\n\
         tasks on a thread: Ok((5, \"other\"))\n",
        "{}",
        ran.stderr
    );
}

/// Two of the programs are wrong in some order, which the search finds.
#[test]
fn every_order_finds_what_is_wrong_in_one() {
    let ran = support::faun(&["run"], &at_root("examples/tasks/orders.fn"), &[], b"");
    let lines: Vec<_> = ran.stdout.lines().collect();
    let [failure, _, passes, _, late, _, once, _] = lines[..] else {
        panic!("{}{}", ran.stdout, ran.stderr);
    };
    assert!(
        failure.starts_with("A watch that takes a stop"),
        "{failure}"
    );
    assert!(passes.starts_with("The same, which passes"), "{passes}");
    assert!(late.starts_with("Two that read a count"), "{late}");
    assert!(once.starts_with("Two that change a count"), "{once}");
    let is_right = |at: usize| lines[at] == "  right in every order";
    assert_eq!(
        [1, 3, 5, 7].map(is_right),
        [false, true, false, true],
        "{}",
        ran.stdout
    );
}

/// A constant that names another has its address added where a thread starts, and
/// one that is started again keeps it.
#[test]
fn constants_last_when_a_thread_is_used_again() {
    let source = "import faun.host {Host, Worker}

        table : List(List(Nat))
        table = [[1, 2], [3], [4, 5, 6]]

        main!(host) -> (
          host.println!(\"${total!(host, 300, 0)}\")
          host.exit!(0)
        )

        total! : (Host, Nat, Nat) => Nat
        total!(_, 0, total) -> total
        total!(host, left, total) ->
          host.workers.start!(left, |n| table.get(n % 3).ok_or([]).sum()) is (
            Ok(worker) then total!(host, left - 1, total + worker.join!())
            Error(_) then 0
          )";
    let package = Package::new("thread-constants", source);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.stdout, "2100\n", "{}", ran.stderr);
}

fn connect(port: u16) -> TcpStream {
    let started = Instant::now();
    loop {
        if let Ok(stream) = TcpStream::connect(("127.0.0.1", port)) {
            stream
                .set_read_timeout(Some(Duration::from_secs(20)))
                .unwrap();
            return stream;
        }
        assert!(
            started.elapsed() < Duration::from_secs(20),
            "nobody listens"
        );
        std::thread::sleep(Duration::from_millis(10));
    }
}

/// A port whose next is free too.
fn two_ports() -> u16 {
    loop {
        let one = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = one.local_addr().unwrap().port();
        if port < u16::MAX && TcpListener::bind(("127.0.0.1", port + 1)).is_ok() {
            return port;
        }
    }
}

fn asked(port: u16, request: &str) -> String {
    let mut stream = connect(port);
    stream.write_all(request.as_bytes()).unwrap();
    let mut response = String::new();
    stream.read_to_string(&mut response).unwrap();
    response
}

/// Reads until a line contains the text.
fn until(lines: &mut impl BufRead, text: &str) -> String {
    let mut line = String::new();
    while !line.contains(text) {
        line.clear();
        assert_ne!(lines.read_line(&mut line).unwrap(), 0, "no line has {text}");
    }
    line
}

/// The room, built and started on a free port in a directory of its own.
fn room(package: &Package) -> (Child, u16) {
    let built = package.root().join("live");
    let output = format!("--output={}", built.display());
    let example = at_root("examples/live");
    let ran = support::faun(&["build", &output], &example.join("live.fn"), &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    let site = package.root().join("site");
    std::fs::create_dir(&site).unwrap();
    for name in ["index.html", "live.css", "live.js"] {
        std::fs::copy(example.join("site").join(name), site.join(name)).unwrap();
    }
    let port = two_ports();
    let server = Command::new(&built)
        .arg(port.to_string())
        .current_dir(package.root())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    (server, port)
}

/// A page's WebSocket, after the handshake.
fn page(port: u16) -> BufReader<TcpStream> {
    let mut stream = connect(port);
    // The RFC's sample key and what it is answered with.
    stream
        .write_all(
            b"GET /live HTTP/1.1\r\nHost: x\r\nUpgrade: websocket\r\n\
              Connection: Upgrade\r\nSec-WebSocket-Version: 13\r\n\
              Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n",
        )
        .unwrap();
    let mut frames = BufReader::new(stream);
    until(&mut frames, "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=");
    frames
}

/// It is interrupted while it draws, and everyone still gets its last words.
#[test]
fn room_serves_everyone_until_interrupted() {
    let package = Package::empty("live-room");
    let (mut server, port) = room(&package);
    let get = |path| {
        let request = format!("GET {path} HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n");
        asked(port, &request)
    };
    assert!(get("/").contains("<title>A room in Faun</title>"));
    assert_eq!(get("/files").matches("  live.").count(), 2);

    let mut terminal = BufReader::new(connect(port + 1));
    until(&mut terminal, "came in");
    let mut typed = server.stdin.take().unwrap();
    typed.write_all(b"typed here\n").unwrap();
    assert_eq!(until(&mut terminal, "typed"), "the host: typed here\n");
    let mut page = page(port);
    until(&mut terminal, "came in");
    let mut say = |text| page.get_mut().write_all(&masked(text)).unwrap();
    say("say hello from the page");
    until(&mut terminal, "hello from the page");
    say("look -0.6 0.0 0.0042 768 512");

    let sent = Command::new("kill")
        .args(["-INT", &server.id().to_string()])
        .status()
        .unwrap();
    assert!(sent.success());
    until(&mut terminal, "Goodbye!");
    let mut rest = Vec::new();
    page.read_to_end(&mut rest).unwrap();
    assert!(
        rest.ends_with(&[0x88, 2, 0x03, 0xe9]),
        "a frame that closes"
    );
    drop((page, terminal));
    let ended = server.wait_with_output().unwrap();
    assert!(ended.status.success());
    let printed = String::from_utf8(ended.stdout).unwrap();
    let log = std::fs::read_to_string(package.root().join("room.log")).unwrap();
    let count = log.lines().count();
    let last = format!("\nstopped after {count} events, {count} of them in room.log\n");
    assert!(printed.ends_with(&last), "{printed}");
    assert!(log.contains("the host: typed here\n"), "{log}");
}

/// A client's text frame, whose mask is zero.
fn masked(text: &str) -> Vec<u8> {
    let size = u8::try_from(text.len()).unwrap();
    assert!(size < 126);
    let mut frame = vec![0x81, 0x80 | size, 0, 0, 0, 0];
    frame.extend(text.as_bytes());
    frame
}

/// Runs a program that waits for what the text says, with a listener.
fn waits_for(name: &str, tasks: &str) -> (Option<i32>, String) {
    let source = format!(
        "import faun.host {{Host, Ip, TcpListener, both!}}

        main!(host) -> (
          host.listeners.open!({{ip: Ip.loopback, port: 0}}) is Ok(listener)
            else return host.exit!(1)
          _ = {tasks}
          _ = listener.close!()
          host.exit!(0)
        )

        accept_one! : TcpListener => Result({{}}, _)
        accept_one!(listener) -> (
          stream = listener.accept!()?
          _ = stream.close!()
          Ok({{}})
        )

        ignore! : Host => Result({{}}, _)
        ignore!(host) -> (
          _ = host.monotonic_clock.sleep!(Duration.of_milliseconds(1))
          ignore!(host)
        )"
    );
    let package = Package::new(name, &source);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    (ran.status, ran.stderr)
}

/// The checker does not see either mistake, and without a word each looks like a
/// program that hangs.
#[test]
fn mistake_ends_program_with_its_reason() {
    let (status, stderr) = waits_for(
        "tasks-share",
        "both!(|_| accept_one!(listener), |_| accept_one!(listener))",
    );
    assert_eq!(status, Some(247), "{stderr}");
    assert!(
        stderr.ends_with("two tasks wait for one resource\n"),
        "{stderr}"
    );
    let (status, stderr) = waits_for(
        "task-ignores-stop",
        "both!(|_| Error(Over), |_| ignore!(host))",
    );
    assert_eq!(status, Some(253), "{stderr}");
    let reason = "a task goes on though it was told to stop\n";
    assert!(stderr.ends_with(reason), "{stderr}");
}
