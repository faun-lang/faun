//! The PostgreSQL library's connections and transactions, against a server that does what
//! a test needs. The library's own expectations repeat a conversation with a real one.

#![cfg(any(
    all(target_arch = "x86_64", target_os = "linux"),
    all(target_arch = "aarch64", target_os = "macos")
))]

use crate::support;

use std::io::{ErrorKind, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::{Arc, Mutex};

/// The statements that each connection was sent.
type Log = Arc<Mutex<Vec<Vec<String>>>>;

fn message(kind: u8, content: &[u8]) -> Vec<u8> {
    let size = u32::try_from(content.len() + 4).unwrap();
    [&[kind], &size.to_be_bytes()[..], content].concat()
}

fn read_content(stream: &mut TcpStream) -> std::io::Result<Vec<u8>> {
    let mut size = [0; 4];
    stream.read_exact(&mut size)?;
    let mut content = vec![0; usize::try_from(u32::from_be_bytes(size)).unwrap() - 4];
    stream.read_exact(&mut content)?;
    Ok(content)
}

fn text_before_zero(bytes: &[u8]) -> String {
    let size = bytes.iter().position(|&byte| byte == 0).unwrap();
    String::from_utf8(bytes[..size].to_vec()).unwrap()
}

/// The values of a `Bind`, each with its size before it, as a `DataRow` has them.
fn bound_values(content: &[u8]) -> Vec<Vec<u8>> {
    // Two empty names, no formats and the number of values.
    let count = u16::from_be_bytes([content[4], content[5]]);
    let mut rest = &content[6..];
    let mut values = Vec::new();
    for _ in 0..count {
        let size = i32::from_be_bytes(rest[..4].try_into().unwrap());
        let (value, after) = rest.split_at(4 + usize::try_from(size).unwrap_or(0));
        values.push(value.to_vec());
        rest = after;
    }
    values
}

fn serve() -> (u16, Log) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let log = Log::default();
    let shared = log.clone();
    std::thread::spawn(move || {
        for (connection, stream) in listener.incoming().enumerate() {
            shared.lock().unwrap().push(Vec::new());
            let log = shared.clone();
            std::thread::spawn(move || {
                // A client that has left ends the connection.
                let _ = converse(stream.unwrap(), connection, &log);
            });
        }
    });
    (port, log)
}

/// Reads up to where the client waits for a reply. Returns the statement that it runs, which
/// is empty for a sign of life, and its values.
fn read_statement(stream: &mut TcpStream) -> std::io::Result<(String, Vec<Vec<u8>>)> {
    let mut statement = String::new();
    let mut values = Vec::new();
    loop {
        let mut kind = [0];
        stream.read_exact(&mut kind)?;
        let content = read_content(stream)?;
        match kind[0] {
            b'P' => statement = text_before_zero(&content[1..]),
            b'B' => values = bound_values(&content),
            b'Q' => return Ok((text_before_zero(&content), values)),
            b'S' => return Ok((statement, values)),
            b'D' | b'E' => {}
            _ => return Err(ErrorKind::ConnectionAborted.into()),
        }
    }
}

/// Asks for no password, and replies to each statement by what it is.
fn converse(mut stream: TcpStream, connection: usize, log: &Log) -> std::io::Result<()> {
    read_content(&mut stream)?;
    stream.write_all(&[message(b'R', &[0; 4]), message(b'Z', b"I")].concat())?;
    let mut status = b'I';
    loop {
        let (statement, values) = read_statement(&mut stream)?;
        if !statement.is_empty() {
            log.lock().unwrap()[connection].push(statement.clone());
        }
        if statement == "leave" {
            return Ok(());
        }
        if statement != "silence" {
            stream.write_all(&reply(&statement, &values, &mut status))?;
        }
        if statement == "last" {
            return Ok(());
        }
    }
}

fn reply(statement: &str, values: &[Vec<u8>], status: &mut u8) -> Vec<u8> {
    let done = |command: &str| message(b'C', format!("{command}\0").as_bytes());
    let result = match statement {
        "" => Vec::new(),
        "begin" => {
            *status = b'T';
            done("BEGIN")
        }
        "commit" if *status == b'T' => {
            *status = b'I';
            done("COMMIT")
        }
        "commit" | "rollback" => {
            *status = b'I';
            done("ROLLBACK")
        }
        "fail" => {
            *status = if *status == b'I' { b'I' } else { b'E' };
            message(b'E', b"C22012\0Mfailed\0\0")
        }
        "echo" => {
            let column = [&[0, 1], &b"value\0"[..], &[0; 18]].concat();
            let rows = values
                .iter()
                .flat_map(|value| message(b'D', &[&[0, 1], &value[..]].concat()));
            let mut result = message(b'T', &column);
            result.extend(rows);
            result.extend(done(&format!("SELECT {}", values.len())));
            result
        }
        _ => done("DONE"),
    };
    [result, message(b'Z', &[*status])].concat()
}

const EXPECTED: &str = "\
Ok([Row({value: \"é\"}), Row({value: null}), Row({value: \"-1\"})])
Ok(0)
Ok(190)
Ok(0)
True
Error(RolledBack)
Error(NestedTransaction)
Error(OpenTransaction)
Error(TimedOut)
Error(TimedOut)
Error(Disconnected(Truncated))
Error(Closed)
Ok(0)
Ok(0)
";

/// Every transaction is whole and on one connection.
const TRANSACTIONS: [&str; 7] = [
    "begin fail commit",
    "begin leave",
    "begin one commit",
    "begin rollback",
    "begin rollback",
    "begin three rollback",
    "begin two rollback",
];

/// The statements from each `begin` to what ends it.
fn transactions(log: &[Vec<String>]) -> Vec<String> {
    let mut found: Vec<_> = log
        .iter()
        .flat_map(|sent| sent.split_inclusive(|text| text == "commit" || text == "rollback"))
        .filter_map(|sent| {
            let begin = sent.iter().position(|text| text == "begin")?;
            Some(sent[begin..].join(" "))
        })
        .collect();
    found.sort();
    found
}

#[test]
fn postgres_client_shares_and_replaces_connections() {
    let (port, log) = serve();
    let program = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/network/postgres.fn");
    let ran = support::faun(&["run"], &program, &[&port.to_string()], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(ran.stdout, EXPECTED);
    assert_eq!(transactions(&log.lock().unwrap()), TRANSACTIONS);
}
