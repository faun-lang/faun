//! Tests programs that use sockets and the poller, on the machine that runs the
//! tests.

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

/// Accepts each connection without the poller, then waits for it with a poller
/// that is used for all of them.
const REUSED_ID: &str = "import faun {Ip}
import faun.host {TcpListener, TcpStream}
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
         echoed!(poller, connected) -> (
           (watching, added) = poller.add_stream!(connected)
           added is Ok(stream) else return watching
           within = Duration.of_seconds(5)
           receiving = watching.add!(Receive({stream, onto: [], most: 64, within}, {})).wait!()
           sent = receiving is (
             Fired(next, Received(_, bytes, _, _)) then
               next.add!(Send({stream, pieces: [bytes], within}, {})).wait!()
             other then other
           )
           sent is ((Fired(next, _) | Empty(next)) then next.close_socket!(stream))
         )";

/// Waits for a connection and for standard input, and receives on no stream.
const CONNECTION_OR_INPUT: &str = "import faun {Ip}
         import faun.host {Host}
         import poller {Poller, Source.*, Event.*, Next.*}

         main!(host) -> (
           host.listeners.open!({ip: Ip.loopback, port: 0}) is Ok(opened) else return host.exit!(1)
           Poller.open!(host.watchers, host.monotonic_clock) is Ok(poller) else return (
             _ = opened.close!()
             host.exit!(2)
           )
           (watching, added) = poller.add_listener!(opened)
           accepting = added is (
             Ok(listener) then watching.add!(Accept(listener, {}))
             Error(_) then watching
           )
           waiting = accepting.add!(ReadInput({input: host.stdin, onto: [], most: 9}, {}))
           (last, said) = waiting.wait!() is (
             Fired(next, InputRead(bytes, _, _)) then (next, \"${bytes}\")
             Fired(next, _) then (next, \"another event\")
             Empty(next) then (next, \"nothing\")
           )
           _ = last.close!()
           host.println!(said)
           host.exit!(0)
         )";

const MAP_CONNECTION: &str = r#"import faun {Ip}
import faun.host {TcpListener, TcpStream, AcceptError, Reader}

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
          (greeted, _) = reader.to_parts()
          _ = greeted.write!("ready".to_utf8())
          done = greeted.map_lines!(greeted, |line| "${line}!")
          _ = greeted.close!()
          if greeting == Ok(Line("hello".to_utf8())) & done == Ok({}) then 0 else 3
        )"#;

pub(crate) fn find_free_port() -> u16 {
    TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port()
}

pub(crate) struct Server(pub(crate) Child);

impl Server {
    pub(crate) fn start(program: &Path, args: &[String], directory: &Path, port: u16) -> Self {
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

    pub(crate) fn interrupt(&self) {
        self.signal("-INT");
    }

    pub(crate) fn wait(&mut self) -> std::process::ExitStatus {
        self.0.wait().unwrap()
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

/// Adds a header to `source` that imports the poller library.
fn with_poller(name: &str, source: &str) -> support::Package {
    let poller = support::library("poller").join("src/poller");
    let package = support::Package::new(name, source);
    let program = std::fs::read_to_string(package.entry()).unwrap();
    let header = format!("package {{uses: {{poller: \"{}\"}}}}\n\n", poller.display());
    package.write("main.fn", &format!("{header}{program}"));
    package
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

pub(crate) fn connect(port: u16) -> TcpStream {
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
         datagrams: Ok({}) self Ok([1, 2]);none Error(TimedOut);\n\
         ended: send Ok({});[1, 2, 3] Ok({});then [1, 2, 3] Error(End);later Ok({});\n\
         silent: receive [7] Error(TimedOut);\n\
         cancelled: receive [7] Error(Cancelled);send Ok({});again [7, 8] Ok({});\n\
         both ways: [True, True]\n\
         closed: second [7] Error(Busy);Error(Closed);late [7] Error(Closed);client [] Error(End);\n\
         in turn: first Ok({});second Ok({});long Error(TimedOut);after Error(Cancelled);\n\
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

/// The server reads a greeting through a reader, then answers each line as it
/// arrives.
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
    // The test waits for the answer before it sends more lines, because the
    // reader would keep any that arrived with the greeting.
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

/// Starts the poller's `echo` example with a limit of `most` open descriptors.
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

/// The client reads nothing at first, so the system accepts only part of some
/// of the server's writes.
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

/// Clients whose sockets are always ready must not keep the server from serving
/// others or from handling a request to stop.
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

/// A server that has run out of descriptors must accept connections again once
/// some are closed.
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

/// Closes the client's sending side and waits until the server closes its own,
/// which frees the server's descriptor.
///
/// When the server has no descriptor for a connection, Linux keeps the
/// connection waiting and macOS closes it.
fn end_and_wait(client: &mut TcpStream) {
    let _ = client.shutdown(std::net::Shutdown::Write);
    match client.read(&mut [0]) {
        Ok(count) => assert_eq!(count, 0, "the server sends nothing more"),
        Err(error) => assert_eq!(error.kind(), std::io::ErrorKind::ConnectionReset),
    }
}

/// The system reuses a socket's id after the socket is closed. The poller must
/// register the new socket with the system's watcher, even though it has seen
/// the id before.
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

/// Opens a WebSocket, checking the accept key that RFC 6455 gives for its own.
fn open_websocket(port: u16) -> TcpStream {
    let mut client = connect(port);
    client
        .write_all(
            b"GET / HTTP/1.1\r\nHost: x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n\
              Sec-WebSocket-Version: 13\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n",
        )
        .unwrap();
    let mut response = Vec::new();
    while !response.ends_with(b"\r\n\r\n") {
        let mut byte = [0];
        client.read_exact(&mut byte).unwrap();
        response.push(byte[0]);
    }
    let response = String::from_utf8(response).unwrap();
    assert!(response.starts_with("HTTP/1.1 101 "), "{response}");
    assert!(
        response.contains("s3pPLMBiTxaQ9kYGzzhZRbK+xOo="),
        "{response}"
    );
    client
}

/// A final frame of at most 125 bytes, masked with zeros.
fn masked_frame(opcode: u8, payload: &[u8]) -> Vec<u8> {
    let size = u8::try_from(payload.len()).unwrap();
    [&[0x80 | opcode, 0x80 | size, 0, 0, 0, 0], payload].concat()
}

fn assert_receives(client: &mut TcpStream, opcode: u8, payload: &[u8]) {
    let mut frame = vec![0; 2 + payload.len()];
    client.read_exact(&mut frame).unwrap();
    let size = u8::try_from(payload.len()).unwrap();
    assert_eq!(frame, [&[0x80 | opcode, size], payload].concat());
}

const TEXT: u8 = 1;
const CLOSE: u8 = 8;

/// A frame sent byte by byte is echoed, then a bad one fails the connection
/// with its code, 1002.
#[test]
fn websocket_echo_reads_any_split_and_closes_on_a_bad_frame() {
    let built = support::BuiltExamples::new("websocket", &["echo"]);
    let port = find_free_port();
    let _server = Server::start(
        &built.0.join("echo"),
        &[port.to_string()],
        &std::env::temp_dir(),
        port,
    );
    let mut client = open_websocket(port);
    client.set_nodelay(true).unwrap();
    for byte in masked_frame(TEXT, b"hello") {
        client.write_all(&[byte]).unwrap();
    }
    assert_receives(&mut client, TEXT, b"hello");
    client.write_all(&[0x81, 0x01, b'x']).unwrap();
    assert_receives(&mut client, CLOSE, &1002_u16.to_be_bytes());
    let mut rest = Vec::new();
    client.read_to_end(&mut rest).unwrap();
    assert_eq!(rest, []);
}

/// What one client sends goes to the others, and each is told as the server
/// stops.
#[test]
fn websocket_chat_sends_to_the_other_clients() {
    let built = support::BuiltExamples::new("websocket", &["chat"]);
    let port = find_free_port();
    let mut server = Server::start(
        &built.0.join("chat"),
        &[port.to_string()],
        &std::env::temp_dir(),
        port,
    );
    let mut first = open_websocket(port);
    let mut second = open_websocket(port);
    assert_receives(&mut first, TEXT, b"guest 2 is here");
    second.write_all(&masked_frame(TEXT, b"hi")).unwrap();
    assert_receives(&mut first, TEXT, b"guest 2: hi");
    server.interrupt();
    for client in [&mut first, &mut second] {
        assert_receives(client, CLOSE, &1001_u16.to_be_bytes());
        client.write_all(&masked_frame(CLOSE, b"")).unwrap();
    }
    assert_eq!(server.0.wait().unwrap().code(), Some(0));
}

/// What was read from a client is released once it is answered, though the
/// client stays. Neither the buffer it was read into nor its message is kept.
#[test]
fn websocket_keeps_nothing_of_an_answered_message() {
    let built = support::BuiltExamples::new("websocket", &["echo"]);
    let port = find_free_port();
    let server = Server::start(
        &built.0.join("echo"),
        &[port.to_string()],
        &std::env::temp_dir(),
        port,
    );
    let payload = [7; 16_000];
    let size = u16::try_from(payload.len()).unwrap().to_be_bytes();
    let sent = [&[0x82, 0xfe], &size[..], &[0; 4], &payload].concat();
    let converse = |_| {
        let mut client = open_websocket(port);
        client.write_all(&sent).unwrap();
        let mut answer = vec![0; 4 + payload.len()];
        client.read_exact(&mut answer).unwrap();
        assert_eq!(answer[4..], payload);
        client
    };
    let first = converse(0);
    let with_one = resident_kilobytes(server.0.id());
    let others: Vec<_> = (0..200).map(converse).collect();
    let grown = resident_kilobytes(server.0.id()).saturating_sub(with_one);
    // Their messages alone are 3,200 kB.
    assert!(grown < 2_000, "{grown} kB for 200 clients");
    // They stayed until their server was measured.
    drop((first, others));
}

fn resident_kilobytes(process: u32) -> usize {
    let id = process.to_string();
    let ran = Command::new("ps")
        .args(["-o", "rss=", "-p", &id])
        .output()
        .unwrap();
    String::from_utf8(ran.stdout)
        .unwrap()
        .trim()
        .parse()
        .unwrap()
}
