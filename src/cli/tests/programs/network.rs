//! Sockets and the poller, as programs run on this machine.

#![cfg(any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", target_os = "macos")
))]

use crate::support;
use crate::support::Ran;

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// Accepts each connection without the poller, and then waits on it with the one
/// poller.
const REUSED_ID: &str = "import std.host {TcpListener, TcpStream, Ip}
         import poller {Poller, Source.*, Event.*, Next.*}

         main!(host) -> (
           port = U16.from_utf8(host.args!().get(1).ok_or([])).ok_or(0)
           host.listeners.open!({ip: Ip.loopback, port}) is Ok(listener) else return host.exit!(1)
           Poller.open!(host.watchers, host.monotonic_clock) is (
             Ok(poller) then (
               served = serve!(listener, poller, 100)
               _ = served.close!()
             )
             Error(_) then {}
           )
           _ = listener.close!()
           host.exit!(0)
         )

         serve! : (TcpListener, Poller({}), Nat) => Poller({})
         serve!(_, poller, 0) -> poller
         serve!(listener, poller, left) -> listener.accept!() is (
           Ok(stream) then serve!(listener, echoed!(poller, stream), left - 1)
           Error(_) then poller
         )

         echoed! : (Poller({}), TcpStream) => Poller({})
         echoed!(poller, stream) -> poller.watch!(stream) is (
           (watching, Ok(watched)) then watching.add!(Receive(watched, [], 64, Duration.of_seconds(5), {})).wait!() is (
             Fired(next, Received(received, bytes, _, _)) then (
               _ = received.write_some!(bytes)
               _ = received.close!()
               next
             )
             Fired(next, event) then (
               event.close!()
               next
             )
             Empty(next) then next
           )
           (watching, Error(_)) then watching
         )";

/// Waits for a connection and for standard input, and receives on no stream.
const CONNECTION_OR_INPUT: &str = "import std.host {Host, Ip}
         import poller {Poller, Source.*, Event.*, Next.*}

         main!(host) -> (
           host.listeners.open!({ip: Ip.loopback, port: 0}) is Ok(opened) else return host.exit!(1)
           Poller.open!(host.watchers, host.monotonic_clock) is Ok(poller) else return (
             _ = opened.close!()
             host.exit!(2)
           )
           (first, listener) = poller.watch!(opened)
           (second, input) = first.watch!(host.stdin)
           accepting = listener is (
             Ok(watched) then second.add!(Accept(watched, {}))
             Error(_) then second
           )
           waiting = input is (
             Ok(watched) then accepting.add!(ReadInput(watched, [], 9, {}))
             Error(_) then accepting
           )
           said = waiting.wait!() is (
             Fired(next, InputRead(ended, bytes, _, _)) then (
               ended.close!()
               _ = next.close!()
               \"${bytes}\"
             )
             Fired(next, event) then (
               event.close!()
               _ = next.close!()
               \"another event\"
             )
             Empty(next) then (
               _ = next.close!()
               \"nothing\"
             )
           )
           host.println!(said)
           host.exit!(0)
         )";

const MAP_CONNECTION: &str = r#"import std.host {TcpListener, TcpStream, AcceptError, Reader, Ip}

        main!(host) -> (
          port = U16.from_utf8(host.args!().get(1).ok_or([])).ok_or(0)
          host.listeners.open!({ip: Ip.loopback, port}) is Ok(listener) else return host.exit!(1)
          status = answered!(listener.accept!())
          _ = listener.close!()
          host.exit!(status)
        )

        answered! : Result(TcpStream, AcceptError) => U8
        answered!(Error(_)) -> 2
        answered!(Ok(stream)) -> (
          (reader, greeting) = Reader.new(stream).next_line!()
          (stream, _) = reader.to_parts()
          _ = stream.write!("ready".to_utf8())
          done = stream.map_lines!(stream, |line| "${line}!")
          _ = stream.close!()
          if greeting == Ok(Line("hello".to_utf8())) & done == Ok({}) then 0 else 3
        )"#;

fn find_free_port() -> u16 {
    TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port()
}

struct Server(Child);

impl Server {
    fn start(program: &Path, args: &[String], directory: &Path, port: u16) -> Self {
        let child = Command::new(program)
            .args(args)
            .current_dir(directory)
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        let started = Instant::now();
        while TcpStream::connect(("127.0.0.1", port)).is_err() {
            assert!(
                started.elapsed() < Duration::from_secs(5),
                "the server listens"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
        Self(child)
    }

    fn interrupt(&self) {
        self.signal("-INT");
    }

    fn signal(&self, name: &str) {
        let sent = Command::new("kill")
            .args([name, &self.0.id().to_string()])
            .status()
            .unwrap();
        assert!(sent.success());
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// `source` with the poller library to use.
fn with_poller(name: &str, source: &str) -> support::Package {
    let poller = support::library("poller").join("src/poller");
    let header = format!("package {{uses: {{poller: \"{}\"}}}}\n\n", poller.display());
    support::Package::new(name, &format!("{header}{source}"))
}

fn build_program(package: &support::Package) -> std::path::PathBuf {
    let output = package.entry().with_extension("");
    let Ran {
        status,
        stderr: error,
        ..
    } = support::faun(
        &["build", &format!("--output={}", output.display())],
        &package.entry(),
        &[],
        b"",
    );
    assert_eq!(status, Some(0), "{error}");
    output
}

fn connect(port: u16) -> TcpStream {
    let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    stream
}

fn connect_once_listening(port: u16) -> TcpStream {
    let started = Instant::now();
    while started.elapsed() < Duration::from_secs(5) {
        if let Ok(stream) = TcpStream::connect(("127.0.0.1", port)) {
            return stream;
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    panic!("the server listens");
}

fn run_program(name: &str, input: &[u8]) -> Ran {
    let program = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/network")
        .join(name);
    support::faun(&["run"], &program, &[], input)
}

#[test]
fn blocking_sockets_exchange() {
    let ran = run_program("loopback.fn", b"");
    let has_version_six = TcpListener::bind("[::]:0").is_ok();
    assert_eq!(
        ran.stdout,
        format!(
            "streams Ok({{}}) Ok({{}}) Ok(\"one two;\") Ok({{}}) True Ok(End) [True, True]\n\
             refused Refused\n\
             datagrams Ok({{}}) Ok({{}}) Ok([104, 101, 108, 108, 111]) True Ok([])\n\
             lengths Ok([1, 2]) Error(TooLong) Ok([4]) Error(TooLong)\n\
             version six {}\n",
            if has_version_six { "True" } else { "none" }
        ),
        "{}",
        ran.stderr
    );
}

#[test]
fn poller_waits_for_each_source() {
    let ran = run_program("polling.fn", b"hey");
    assert_eq!(
        ran.stdout,
        "timers: never Error(Cancelled);soon Ok({});late Ok({}); True\n\
         unused: nothing\n\
         refused: nobody Refused;\n\
         failing: timer Ok({})\n\
         datagrams: Ok({}) [1, 2];none Error(TimedOut);\n\
         ended: Ok({}) [1, 2, 3] Ok({});then [1, 2, 3] Error(End);later Ok({});\n\
         silent: receive [7] Error(TimedOut);\n\
         cancelled: Error(Cancelled) Ok(1);again [7, 8] Ok({});\n\
         both ways: [True, True]\n\
         input: input [104, 101, 121] Error(End)\n",
        "{}",
        ran.stderr
    );
}

#[test]
fn poller_waits_for_connection_or_input() {
    let package = with_poller("connection-or-input", CONNECTION_OR_INPUT);
    let ran = support::faun(&["run"], &package.entry(), &[], b"hey");
    assert_eq!(ran.stdout, "[104, 101, 121]\n", "{}", ran.stderr);
}

/// A connection is answered line by line: a greeting through a reader, then
/// each line as it arrives.
#[test]
fn blocking_server_maps_lines() {
    let package = support::Package::new("map-connection", MAP_CONNECTION);
    let program = build_program(&package);
    let port = find_free_port();
    let mut child = Command::new(&program)
        .arg(port.to_string())
        .spawn()
        .unwrap();
    let mut stream = connect_once_listening(port);
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    stream.write_all(b"hello\n").unwrap();
    // The reader would keep a line that arrived with the greeting.
    let mut answer = [0; 5];
    stream.read_exact(&mut answer).unwrap();
    assert_eq!(&answer, b"ready");
    for word in ["one", "two"] {
        stream.write_all(format!("{word}\n").as_bytes()).unwrap();
        stream.read_exact(&mut answer).unwrap();
        assert_eq!(answer, format!("{word}!\n").as_bytes());
    }
    stream.shutdown(std::net::Shutdown::Write).unwrap();
    assert_eq!(child.wait().unwrap().code(), Some(0));
}

struct Echo {
    server: Server,
    port: u16,
    _built: support::BuiltExamples,
}

/// The poller's `echo` example, which may open `most` descriptors.
fn start_echo(most: u32) -> Echo {
    let built = support::BuiltExamples::new("poller", &["echo"]);
    let port = find_free_port();
    let limited = format!("ulimit -n {most}; exec \"$0\" \"$@\"");
    let server = Server::start(
        Path::new("/bin/sh"),
        &[
            "-c".to_owned(),
            limited,
            built.0.join("echo").display().to_string(),
            port.to_string(),
        ],
        &std::env::temp_dir(),
        port,
    );
    Echo {
        server,
        port,
        _built: built,
    }
}

fn assert_echoes(client: &mut TcpStream, sent: &str) {
    client.write_all(sent.as_bytes()).unwrap();
    let mut echoed = vec![0; sent.len()];
    client.read_exact(&mut echoed).unwrap();
    assert_eq!(echoed, sent.as_bytes());
}

#[test]
fn echo_serves_many_clients() {
    let echo = start_echo(256);
    let mut clients: Vec<_> = (0..20).map(|_| connect(echo.port)).collect();
    for round in ["first", "second"] {
        for (at, client) in clients.iter_mut().enumerate() {
            assert_echoes(client, &format!("{round} {at}"));
        }
    }
}

/// A client that reads nothing at first leaves the server with writes that the
/// system takes only part of.
#[test]
fn echo_sends_every_byte() {
    let echo = start_echo(256);
    let sent: Vec<u8> = (0..8_000_000_u32)
        .map(|at| ((at / 251) ^ at).to_le_bytes()[0])
        .collect();
    let mut client = connect(echo.port);
    let mut writer = client.try_clone().unwrap();
    let written = sent.clone();
    let writing = std::thread::spawn(move || {
        writer.write_all(&written).unwrap();
        writer.shutdown(std::net::Shutdown::Write).unwrap();
    });
    std::thread::sleep(Duration::from_millis(300));
    let mut echoed = Vec::new();
    client.read_to_end(&mut echoed).unwrap();
    writing.join().unwrap();
    assert!(echoed == sent, "{} bytes came back", echoed.len());
}

/// Clients whose sockets are always ready keep no other waiting, nor a request to
/// stop.
#[test]
fn busy_clients_starve_nothing() {
    let mut echo = start_echo(256);
    for _ in 0..4 {
        let mut writer = connect(echo.port);
        let mut reader = writer.try_clone().unwrap();
        std::thread::spawn(move || while writer.write_all(&[7; 4096]).is_ok() {});
        std::thread::spawn(move || {
            let mut bytes = vec![0; 1 << 16];
            while reader.read(&mut bytes).is_ok_and(|count| count > 0) {}
        });
    }
    std::thread::sleep(Duration::from_millis(200));
    let mut quiet = connect(echo.port);
    let started = Instant::now();
    for _ in 0..10 {
        assert_echoes(&mut quiet, "hi");
    }
    assert!(started.elapsed() < Duration::from_secs(2));
    echo.server.interrupt();
    let started = Instant::now();
    assert_eq!(echo.server.0.wait().unwrap().code(), Some(0));
    assert!(started.elapsed() < Duration::from_secs(2));
}

/// A read stops at what a client marked as urgent, so what was sent after it is
/// read though the system says nothing more. macOS does not report urgent data.
#[cfg(target_os = "linux")]
#[test]
fn echo_reads_past_urgent_data() {
    use rustix::net::SendFlags;

    let echo = start_echo(256);
    let mut client = connect(echo.port);
    assert_echoes(&mut client, "first");
    echo.server.signal("-STOP");
    client.write_all(b"before").unwrap();
    rustix::net::send(&client, b"!", SendFlags::OOB).unwrap();
    client.write_all(b"after").unwrap();
    echo.server.signal("-CONT");
    let mut echoed = [0; 11];
    client.read_exact(&mut echoed).unwrap();
    assert_eq!(&echoed, b"beforeafter");
}

/// A server with no descriptors left accepts again once some are closed.
#[test]
fn echo_outlasts_its_descriptors() {
    let echo = start_echo(16);
    let mut held: Vec<_> = (0..30).map(|_| connect(echo.port)).collect();
    assert_echoes(&mut held[0], "still served");
    std::thread::sleep(Duration::from_millis(300));
    for client in &mut held {
        end_and_wait(client);
    }
    assert_echoes(&mut connect(echo.port), "served again");
}

/// Ends what `client` sends, and waits for the server to close its side, so that
/// the server has the descriptor again. Linux keeps a connection waiting that a
/// server has no descriptor for, but macOS closes it.
fn end_and_wait(client: &mut TcpStream) {
    let _ = client.shutdown(std::net::Shutdown::Write);
    match client.read(&mut [0]) {
        Ok(count) => assert_eq!(count, 0, "the server sends nothing more"),
        Err(error) => assert_eq!(error.kind(), std::io::ErrorKind::ConnectionReset),
    }
}

struct Response {
    status: String,
    body: Vec<u8>,
}

fn read_response(stream: &mut TcpStream) -> Response {
    let mut head = Vec::new();
    let mut byte = [0];
    while !head.ends_with(b"\r\n\r\n") {
        stream.read_exact(&mut byte).unwrap();
        head.push(byte[0]);
    }
    let head = String::from_utf8(head).unwrap();
    let length = head
        .lines()
        .find_map(|line| line.strip_prefix("Content-Length: "))
        .map_or(0, |n| n.trim().parse().unwrap());
    let mut body = vec![0; length];
    stream.read_exact(&mut body).unwrap();
    Response {
        status: head.lines().next().unwrap().to_owned(),
        body,
    }
}

#[test]
fn hello_server_keeps_alive() {
    let build_program = support::BuiltExamples::new("http", &["hello"]);
    let port = find_free_port();
    let directory = std::env::temp_dir();
    let _server = Server::start(
        &build_program.0.join("hello"),
        &[port.to_string()],
        &directory,
        port,
    );
    let mut stream = connect(port);
    for _ in 0..3 {
        stream
            .write_all(b"GET / HTTP/1.1\r\nHost: test\r\n\r\n")
            .unwrap();
        let Response { status, body } = read_response(&mut stream);
        assert_eq!(status, "HTTP/1.1 200 OK");
        assert_eq!(body, b"Hello, world!");
    }
    let mut bad = connect(port);
    bad.write_all(b"nonsense\r\n\r\n").unwrap();
    assert_eq!(read_response(&mut bad).status, "HTTP/1.1 400 Bad Request");
}

/// The site counts requests by path, without the query.
#[test]
fn site_serves_and_counts() {
    let build_program = support::BuiltExamples::new("http", &["site"]);
    let port = find_free_port();
    let directory = support::library("http").join("examples/site");
    let _server = Server::start(
        &build_program.0.join("site"),
        &[port.to_string()],
        &directory,
        port,
    );
    let get = |path: &str| {
        let mut stream = connect(port);
        stream
            .write_all(
                format!("GET {path} HTTP/1.1\r\nHost: test\r\nConnection: close\r\n\r\n")
                    .as_bytes(),
            )
            .unwrap();
        read_response(&mut stream)
    };
    let Response { status, body } = get("/");
    assert_eq!(status, "HTTP/1.1 200 OK");
    assert!(String::from_utf8(body).unwrap().contains("Served by Faun"));
    assert_eq!(get("/style.css").status, "HTTP/1.1 200 OK");
    assert_eq!(
        get("/hello/J%C3%BCrgen?from=test").body,
        "Hello, Jürgen!\n".as_bytes()
    );
    assert_eq!(get("/missing").status, "HTTP/1.1 404 Not Found");
    assert_eq!(get("/..").status, "HTTP/1.1 404 Not Found");
    let counted = get("/stats").body;
    assert_eq!(
        String::from_utf8(counted).unwrap(),
        "{\"requests\": 6, \"paths\": {\"/\": 1, \"/..\": 1, \"/hello/Jürgen\": 1, \"/missing\": 1, \"/stats\": 1, \"/style.css\": 1}}"
    );
}

/// A socket's id is used again once it is closed, so a poller must tell its watcher
/// of a new one that has an id it knows.
#[test]
fn poller_watches_reused_ids() {
    let package = with_poller("reused-id", REUSED_ID);
    let program = build_program(&package);
    let port = find_free_port();
    let directory = program.parent().unwrap().to_owned();
    let _server = Server::start(&program, &[port.to_string()], &directory, port);
    for word in ["first", "second", "third"] {
        let mut stream = connect(port);
        std::thread::sleep(Duration::from_millis(50));
        stream.write_all(word.as_bytes()).unwrap();
        let mut echoed = Vec::new();
        stream.read_to_end(&mut echoed).unwrap();
        assert_eq!(echoed, word.as_bytes());
    }
}

#[test]
fn ctrl_c_stops_site() {
    let build_program = support::BuiltExamples::new("http", &["site"]);
    let port = find_free_port();
    let directory = support::library("http").join("examples/site");
    let child = Command::new(build_program.0.join("site"))
        .arg(port.to_string())
        .current_dir(&directory)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while TcpStream::connect(("127.0.0.1", port)).is_err() {
        assert!(
            started.elapsed() < Duration::from_secs(5),
            "the site listens"
        );
        std::thread::sleep(Duration::from_millis(10));
    }
    let mut kept = connect(port);
    for _ in 0..2 {
        kept.write_all(b"GET /hello/ada HTTP/1.1\r\nHost: test\r\n\r\n")
            .unwrap();
        assert_eq!(read_response(&mut kept).status, "HTTP/1.1 200 OK");
    }
    let interrupted = Command::new("kill")
        .args(["-INT", &child.id().to_string()])
        .status()
        .unwrap();
    assert!(interrupted.success());
    let mut nothing = [0; 8];
    assert_eq!(
        kept.read(&mut nothing).unwrap(),
        0,
        "its connection is closed"
    );
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    let said = String::from_utf8(output.stdout).unwrap();
    assert!(said.contains("stopped after 2 requests"), "{said}");
}
