//! The HTTP library's server and client, against sockets that send and return
//! bytes of a test's choosing.

#![cfg(any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", target_os = "macos")
))]

use crate::network::{Server, connect, find_free_port};
use crate::support;

use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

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

/// Builds a program of `tests/network`, removed with the target directory.
fn build_program(name: &str) -> PathBuf {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/network")
        .join(format!("{name}.fn"));
    let output =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", std::process::id()));
    let option = format!("--output={}", output.display());
    let ran = support::faun(&["build", &option], &source, &[], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    output
}

/// The program that describes each request, with small limits.
fn start_describing() -> (Server, u16) {
    let port = find_free_port();
    let program = build_program("http_server");
    let server = Server::start(&program, &[port.to_string()], &std::env::temp_dir(), port);
    (server, port)
}

/// All that a server sends until it closes, without its `Date` headers.
fn read_to_end(stream: &mut TcpStream) -> String {
    let mut bytes = Vec::new();
    stream.read_to_end(&mut bytes).unwrap();
    let text = String::from_utf8(bytes).unwrap();
    text.split_inclusive('\n')
        .filter(|line| !line.starts_with("Date: "))
        .collect()
}

/// Requests sent together, the last of them in chunks, are answered in order,
/// however they are split between reads.
#[test]
fn server_answers_pipelined_requests_in_order() {
    let (_server, port) = start_describing();
    let sent = "GET /a?b HTTP/1.1\r\nHost: x\r\n\r\n\
                HEAD /b HTTP/1.1\r\nHost: x\r\n\r\n\
                POST /c HTTP/1.1\r\nHost: x\r\nConnection: close\r\nTransfer-Encoding: chunked\r\n\r\n\
                3\r\none\r\n4;ignored\r\n two\r\n0\r\nTrailer: x\r\n\r\n";
    let kind = "Content-Type: text/plain; charset=utf-8\r\n";
    let expected = |first: u32| {
        format!(
            "HTTP/1.1 200 OK\r\n{kind}Content-Length: 9\r\n\r\nGet /a {first} \
             HTTP/1.1 200 OK\r\n{kind}Content-Length: 10\r\n\r\n\
             HTTP/1.1 200 OK\r\n{kind}Connection: close\r\nContent-Length: 17\r\n\r\nPost /c {} one two",
            first + 2
        )
    };
    for (at, size) in [sent.len(), 50, 7].into_iter().enumerate() {
        let mut stream = connect(port);
        stream.set_nodelay(true).unwrap();
        for part in sent.as_bytes().chunks(size) {
            stream.write_all(part).unwrap();
            std::thread::sleep(Duration::from_millis(1));
        }
        let first = u32::try_from(at * 3).unwrap();
        assert_eq!(read_to_end(&mut stream), expected(first), "{size}");
    }
}

fn assert_rejects(port: u16, sent: &str, status: &str) {
    let mut stream = connect(port);
    stream.write_all(sent.as_bytes()).unwrap();
    stream.shutdown(Shutdown::Write).unwrap();
    let answer = read_to_end(&mut stream);
    assert!(
        answer.starts_with(&format!("HTTP/1.1 {status}\r\n")),
        "{answer}"
    );
}

/// Each is told why, and the connection ends, though the client sends more than
/// the server reads.
#[test]
fn server_rejects_with_a_status() {
    let (_server, port) = start_describing();
    let long = "a".repeat(400);
    let host = "HTTP/1.1\r\nHost: x\r\n";
    for (sent, status) in [
        ("nonsense\r\n\r\n".to_owned(), "400 Bad Request"),
        ("GET / HTTP/1.1\r\n\r\n".to_owned(), "400 Bad Request"),
        (format!("GET / {host}A : b\r\n\r\n"), "400 Bad Request"),
        (
            format!("POST / {host}Content-Length: 1\r\nContent-Length: 2\r\n\r\nab"),
            "400 Bad Request",
        ),
        (format!("GET /{long} {host}\r\n"), "414 URI Too Long"),
        (
            format!("GET / {host}A: {long}\r\n\r\n"),
            "431 Request Header Fields Too Large",
        ),
        (
            format!(
                "POST / {host}Content-Length: 100001\r\n\r\n{}",
                "a".repeat(100_001)
            ),
            "413 Content Too Large",
        ),
        (
            "GET / HTTP/2.0\r\n\r\n".to_owned(),
            "505 HTTP Version Not Supported",
        ),
        (
            format!("GET /split {host}\r\n"),
            "500 Internal Server Error",
        ),
    ] {
        assert_rejects(port, &sent, status);
    }
}

#[test]
fn server_tells_a_waiting_client_to_continue() {
    let (_server, port) = start_describing();
    let mut stream = connect(port);
    stream
        .write_all(
            b"POST /a HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n",
        )
        .unwrap();
    assert_eq!(read_response(&mut stream).status, "HTTP/1.1 100 Continue");
    stream.write_all(b"abc").unwrap();
    assert_eq!(read_response(&mut stream).body, b"Post /a 0 abc");
}

/// A client cannot keep a connection by sending a byte now and then.
#[test]
fn server_ends_a_request_that_takes_too_long() {
    let (_server, port) = start_describing();
    let mut stream = connect(port);
    let started = Instant::now();
    let is_cut_off = b"GET / HTTP/1.1\r\n"
        .iter()
        .chain(&[b'a'; 200])
        .any(|&byte| {
            std::thread::sleep(Duration::from_millis(20));
            stream.write_all(&[byte]).is_err()
        });
    assert!(is_cut_off);
    assert!(started.elapsed() < Duration::from_secs(2));
}

/// A route that waits keeps no other client waiting.
#[test]
fn server_goes_on_while_a_route_waits() {
    let (_server, port) = start_describing();
    let mut slow = connect(port);
    slow.write_all(b"GET /slow HTTP/1.1\r\nHost: x\r\n\r\n")
        .unwrap();
    std::thread::sleep(Duration::from_millis(50));
    let mut quick = connect(port);
    for _ in 0..3 {
        quick
            .write_all(b"GET /quick HTTP/1.1\r\nHost: x\r\n\r\n")
            .unwrap();
        read_response(&mut quick);
    }
    // The slow route counts once it has waited, after the three.
    assert_eq!(read_response(&mut slow).body, b"Get /slow 3 ");
}

/// A stop closes a connection that waits for a request at once, and lets a response that
/// was begun come to its end.
#[test]
fn stopped_server_finishes_what_it_began() {
    let (mut server, port) = start_describing();
    let mut idle = connect(port);
    let mut slow = connect(port);
    slow.write_all(b"GET /slow HTTP/1.1\r\nHost: x\r\n\r\n")
        .unwrap();
    std::thread::sleep(Duration::from_millis(50));
    server.interrupt();
    assert_eq!(idle.read(&mut [0]).unwrap(), 0);
    slow.set_nonblocking(true).unwrap();
    assert!(slow.read(&mut [0]).is_err(), "nothing has come yet");
    slow.set_nonblocking(false).unwrap();
    assert_eq!(read_response(&mut slow).body, b"Get /slow 0 ");
    assert_eq!(slow.read(&mut [0]).unwrap(), 0);
    assert_eq!(server.wait().code(), Some(0));
}

/// A server with no descriptors left accepts again once some are closed.
#[test]
fn server_outlasts_its_descriptors() {
    let program = build_program("http_server");
    let port = find_free_port();
    let limited = "ulimit -n 16; exec \"$0\" \"$@\"".to_owned();
    let arguments = [
        "-c".to_owned(),
        limited,
        program.display().to_string(),
        port.to_string(),
    ];
    let shell = Path::new("/bin/sh");
    let _server = Server::start(shell, &arguments, &std::env::temp_dir(), port);
    let held: Vec<_> = (0..30).map(|_| connect(port)).collect();
    std::thread::sleep(Duration::from_millis(200));
    drop(held);
    let mut client = connect(port);
    client
        .write_all(b"GET /a HTTP/1.1\r\nHost: x\r\n\r\n")
        .unwrap();
    assert_eq!(read_response(&mut client).status, "HTTP/1.1 200 OK");
}

/// Threads share nothing, and a route in parallel runs on several.
#[test]
#[cfg(target_os = "linux")]
fn route_in_parallel_has_no_shared_state() {
    let http = support::library("http");
    let source = format!(
        "package {{uses: {{http: \"{0}/src/http\", http_parallel: \"{0}/parallel/src/parallel\"}}}}

        import faun {{Ip}}
        import faun.host {{with_shared!}}
        import http {{default_server_settings, text}}
        import http_parallel {{serve_in_parallel!}}

        main!(host) -> (
          _ = with_shared!(0, |count| serve_in_parallel!(
            host, {{ip: Ip.loopback, port: 0}}, default_server_settings, |_| (
              n = count.change!(|n| (n + 1, n))
              text(200, \"${{n}}\")
            )
          ))
          host.exit!(0)
        )",
        http.display()
    );
    let package = support::Package::new("http-parallel-shared", &source);
    let ran = support::faun(&["check"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(1));
    let said = "a `Shared` state is only for the function it is passed to";
    assert!(ran.stderr.contains(said), "{}", ran.stderr);
}

/// Serves one connection for each response, and closes it after that.
fn respond_with(responses: &'static [&'static str]) -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    std::thread::spawn(move || {
        for response in responses {
            let (mut stream, _) = listener.accept().unwrap();
            let mut request = Vec::new();
            while !request.ends_with(b"\r\n\r\nping") {
                let mut bytes = [0; 512];
                let count = stream.read(&mut bytes).unwrap();
                assert_ne!(count, 0, "a whole request comes");
                request.extend(&bytes[..count]);
            }
            for part in response.as_bytes().chunks(9) {
                let _ = stream.write_all(part);
                std::thread::sleep(Duration::from_millis(1));
            }
            if response.is_empty() {
                std::thread::sleep(Duration::from_secs(1));
            }
        }
    });
    port
}

#[test]
fn client_reads_each_kind_of_response() {
    let port = respond_with(&[
        "HTTP/1.1 200 OK\r\nX: 1\r\nContent-Length: 5\r\n\r\nhello",
        "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 404\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n2\r\nde\r\n0\r\n\r\n",
        "HTTP/1.0 200 OK\r\n\r\nuntil the end",
        "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhel",
        "HTTP/1.1 200 OK\r\nContent-Length: 5000\r\n\r\n",
        "SSH-2.0-OpenSSH\r\n",
        "",
    ]);
    let program = build_program("fetch");
    let paths = ["/a", "/b", "/c", "/d", "/e", "/f", "/g"];
    let output = Command::new(program)
        .arg(port.to_string())
        .args(paths)
        .arg("/a b")
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "200 Ok(\"1\") hello\n\
         404 Error(Missing) abcde\n\
         200 Error(Missing) until the end\n\
         Malformed(Truncated)\n\
         Malformed(BodyTooLarge)\n\
         Malformed(MalformedStatusLine)\n\
         TimedOut\n\
         InvalidTarget\n"
    );
}
