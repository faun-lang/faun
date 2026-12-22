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

const ECHO_ONCE: &str =
    "import std.host {TcpListener, TcpStream, Ip, BindError, AcceptError, ReceiveError}

         main!(host) -> (
           args = host.args!()
           port = Nat.from_utf8(args.get(1).ok_or([])).try_map(|n| U16.from_nat(n)).ok_or(0)
           bound = host.listen.bind!({ip: Ip.loopback, port})
           status = served!(bound)
           host.exit!(status)
         )

         served! : Result(TcpListener, BindError) => U8
         served!(Error(_)) -> 1
         served!(Ok(listener)) -> (
           accepted = listener.accept!()
           echoed = echo!(accepted)
           closed = listener.close!()
           echoed
         )

         echo! : Result(TcpStream, AcceptError) => U8
         echo!(Error(_)) -> 2
         echo!(Ok(stream)) -> (
           got = stream.read_some!(1024)
           replied = reply!(stream, got)
           closed = stream.close!()
           replied
         )

         reply! : (TcpStream, Result([Data(List(U8)), End], ReceiveError)) => U8
         reply!(stream, Ok(Data(bytes))) -> (
           sent = stream.write!(bytes)
           sent.is_ok().select(0, 3)
         )
         reply!(_, _) -> 4";

const ECHO_MANY: &str = "import std.host {TcpListener, Ip, BindError, WatchError}
         import poller {Poller, Source.*, Event.*, Next.*}

         Step : [Listening, Reading, Echoing]

         main!(host) -> (
           args = host.args!()
           port = Nat.from_utf8(args.get(1).ok_or([])).try_map(|n| U16.from_nat(n)).ok_or(0)
           bound = host.listen.bind!({ip: Ip.loopback, port})
           polling = Poller.open!(host)
           status = start!(bound, polling)
           host.exit!(status)
         )

         start! : (Result(TcpListener, BindError), Result(Poller(Step), WatchError)) => U8
         start!(Ok(listener), Ok(poller)) -> (
           watching = poller.add!(Accept(listener, Listening))
           served = serve!(Running(watching))
           served
         )
         start!(Ok(listener), Error(_)) -> (
           closed = listener.close!()
           1
         )
         start!(Error(_), Ok(poller)) -> (
           closed = poller.close!()
           1
         )
         start!(Error(_), Error(_)) -> 1

         Turn : [Running(Poller(Step)), Stopped(U8)]

         serve! : Turn => U8
         serve!(Stopped(status)) -> status
         serve!(Running(poller)) -> (
           event = poller.wait!()
           next = step!(event)
           serve!(next)
         )

         within : Duration
         within = Duration.of_seconds(1)

         step! : Next(Step) => Turn
         step!(Empty(poller)) -> (
           closed = poller.close!()
           Stopped(0)
         )
         step!(Fired(poller, Accepted(listener, Ok(stream), _))) -> (
           again = poller.add!(Accept(listener, Listening))
           reading = again.add!(Receive(stream, 4096, within, Reading))
           Running(reading)
         )
         step!(Fired(poller, Accepted(listener, Error(_), _))) -> (
           again = poller.add!(Accept(listener, Listening))
           Running(again)
         )
         step!(Fired(poller, Received(stream, Ok(Data(bytes)), _))) -> (
           echoing = poller.add!(Send(stream, bytes, within, Echoing))
           Running(echoing)
         )
         step!(Fired(poller, Received(stream, _, _))) -> (
           closed = stream.close!()
           Running(poller)
         )
         step!(Fired(poller, Sent(stream, Ok(_), _))) -> (
           reading = poller.add!(Receive(stream, 4096, within, Reading))
           Running(reading)
         )
         step!(Fired(poller, Sent(stream, Error(_), _))) -> (
           closed = stream.close!()
           Running(poller)
         )
         step!(Fired(poller, Timer(_))) -> Running(poller)
         step!(Fired(poller, WindowChanged(_))) -> Running(poller)
         step!(Fired(poller, Interrupted(_, _))) -> Running(poller)";

const TIMER: &str = "import std.host {Monotonic, Instant, WatchError, TcpStream, TcpListener}
         import poller {Poller, Source.*, Event.*, Next.*}

         main!(host) -> (
           polling = Poller.open!(host)
           status = timed!(host.monotonic, polling)
           host.exit!(status)
         )

         timed! : (Monotonic, Result(Poller({}), WatchError)) => U8
         timed!(_, Error(_)) -> 1
         timed!(clock, Ok(poller)) -> (
           start = clock.now!()
           waiting = poller.add!(After(Duration.of_milliseconds(30), {}))
           fired = waiting.wait!()
           now = clock.now!()
           emptied!(fired, now.since(start) >= Duration.of_milliseconds(30))
         )

         emptied! : (Next({}), Bool) => U8
         emptied!(Fired(poller, Timer(_)), True) -> (
           next = poller.wait!()
           ended!(next)
         )
         emptied!(Fired(poller, event), _) -> (
           dropped = dropped!(event)
           closed = poller.close!()
           2
         )
         emptied!(Empty(poller), _) -> (
           closed = poller.close!()
           3
         )

         ended! : Next({}) => U8
         ended!(Empty(poller)) -> (
           closed = poller.close!()
           0
         )
         ended!(Fired(poller, event)) -> (
           dropped = dropped!(event)
           closed = poller.close!()
           4
         )

         # Whatever an event no test expects holds, closed.
         dropped! : Event({}) => {}
         dropped!(Accepted(listener, Ok(stream), _)) -> (
           a = stream.close!()
           b = listener.close!()
           {}
         )
         dropped!(Accepted(listener, Error(_), _)) -> (
           a = listener.close!()
           {}
         )
         dropped!(Received(stream, _, _)) -> (
           a = stream.close!()
           {}
         )
         dropped!(Sent(stream, _, _)) -> (
           a = stream.close!()
           {}
         )
         dropped!(Timer(_)) -> {}
         dropped!(WindowChanged(_)) -> {}
         dropped!(Interrupted(_, _)) -> {}";

/// Accepts each connection without the poller, and then waits on it with the one
/// poller.
const REUSED_ID: &str = "import std.host {TcpListener, TcpStream, Ip, AcceptError}
         import poller {Poller, Source.*, Event.*, Next.*}

         main!(host) -> (
           args = host.args!()
           port = Nat.from_utf8(args.get(1).ok_or([])).try_map(|n| U16.from_nat(n)).ok_or(0)
           bound = host.listen.bind!({ip: Ip.loopback, port})
           opened = Poller.open!(host)
           ready!(host, bound, opened)
         )

         ready! : (Host, Result(TcpListener, b), Result(Poller({}), w)) => []
         ready!(host, Ok(listener), Ok(poller)) -> (
           served = serve!(listener, poller, 100)
           _ = served.close!()
           _ = listener.close!()
           host.exit!(0)
         )
         ready!(host, Ok(listener), Error(_)) -> (
           _ = listener.close!()
           host.exit!(1)
         )
         ready!(host, Error(_), Ok(poller)) -> (
           _ = poller.close!()
           host.exit!(1)
         )
         ready!(host, Error(_), Error(_)) -> host.exit!(1)

         serve! : (TcpListener, Poller({}), Nat) => Poller({})
         serve!(_, poller, 0) -> poller
         serve!(listener, poller, left) -> (
           accepted = listener.accept!()
           next = taken!(poller, accepted)
           serve!(listener, next, left - 1)
         )

         taken! : (Poller({}), Result(TcpStream, AcceptError)) => Poller({})
         taken!(poller, Error(_)) -> poller
         taken!(poller, Ok(stream)) -> (
           waiting = poller.add!(Receive(stream, 64, Duration.of_seconds(5), {}))
           next = waiting.wait!()
           echoed!(next)
         )

         echoed! : Next({}) => Poller({})
         echoed!(Fired(poller, Received(stream, Ok(Data(bytes)), _))) -> (
           _ = stream.write!(bytes)
           _ = stream.close!()
           poller
         )
         echoed!(Fired(poller, Received(stream, _, _))) -> (
           _ = stream.close!()
           poller
         )
         echoed!(Fired(poller, Sent(stream, _, _))) -> (
           _ = stream.close!()
           poller
         )
         echoed!(Fired(poller, Accepted(listener, Ok(stream), _))) -> (
           _ = listener.close!()
           _ = stream.close!()
           poller
         )
         echoed!(Fired(poller, Accepted(listener, Error(_), _))) -> (
           _ = listener.close!()
           poller
         )
         echoed!(Fired(poller, Timer(_))) -> poller
         echoed!(Fired(poller, WindowChanged(_))) -> poller
         echoed!(Fired(poller, Interrupted(_, _))) -> poller
         echoed!(Empty(poller)) -> poller";

const MAP_CONNECTION: &str = r#"import std.host {TcpListener, TcpStream, BindError, AcceptError, Reader, Ip}

        main!(host) -> (
          port = Nat.from_utf8(host.args!().get(1).ok_or([])).try_map(|n| U16.from_nat(n)).ok_or(0)
          host.exit!(served!(host.listen.bind!({ip: Ip.loopback, port})))
        )

        served! : Result(TcpListener, BindError) => U8
        served!(Error(_)) -> 1
        served!(Ok(listener)) -> (
          status = answered!(listener.accept!())
          _ = listener.close!()
          status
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

#[test]
fn blocking_server_echoes() {
    let package = support::Package::new("echo-once", ECHO_ONCE);
    let program = build_program(&package);
    let port = find_free_port();
    let mut child = Command::new(&program)
        .arg(port.to_string())
        .spawn()
        .unwrap();
    let mut stream = connect_once_listening(port);
    stream.write_all(b"hello, faun").unwrap();
    let mut echoed = Vec::new();
    stream.read_to_end(&mut echoed).unwrap();
    assert_eq!(echoed, b"hello, faun");
    assert_eq!(child.wait().unwrap().code(), Some(0));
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

#[test]
fn poller_drops_idle_client() {
    let package = with_poller("echo-many", ECHO_MANY);
    let program = build_program(&package);
    let port = find_free_port();
    let directory = program.parent().unwrap().to_owned();
    let _server = Server::start(&program, &[port.to_string()], &directory, port);
    let mut idle = connect(port);
    let mut clients: Vec<_> = (0..20).map(|_| connect(port)).collect();
    for round in ["first", "second"] {
        for (at, client) in clients.iter_mut().enumerate() {
            client
                .write_all(format!("{round} {at}").as_bytes())
                .unwrap();
        }
        for (at, client) in clients.iter_mut().enumerate() {
            let mut answer = [0; 64];
            let read = client.read(&mut answer).unwrap();
            assert_eq!(&answer[..read], format!("{round} {at}").as_bytes());
        }
    }
    let started = Instant::now();
    let mut nothing = [0; 8];
    assert_eq!(
        idle.read(&mut nothing).unwrap(),
        0,
        "the idle connection is closed"
    );
    assert!(started.elapsed() < Duration::from_secs(3));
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

#[test]
fn timer_fires_on_time() {
    let package = with_poller("timer", TIMER);
    let program = build_program(&package);
    let status = Command::new(&program).status().unwrap();
    assert_eq!(status.code(), Some(0));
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
