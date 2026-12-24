//! The HTTP library's server, as programs run on this machine.

#![cfg(any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", target_os = "macos")
))]

use crate::network::{Server, connect, find_free_port};
use crate::support;

use std::io::{Read, Write};
use std::net::TcpStream;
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
