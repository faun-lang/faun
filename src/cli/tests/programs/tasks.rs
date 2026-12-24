//! Tasks that take turns, as programs run on this machine.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use crate::support;
use crate::support::Package;

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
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
         tasks on a thread: Ok((5, \"other\"))\n\
         others go on during a run: Ok(42) True\n\
         a stop reaches a run: True True True\n\
         a run that is alone: here Ok(2)\n\
         a worker and a channel to it: True 103 []\n",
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

/// The numbers after `start` on the lines of `output` that begin with it, in order.
fn numbers_after(start: &str, output: &str) -> Vec<usize> {
    let after = output.lines().filter_map(|line| line.strip_prefix(start));
    let mut numbers: Vec<usize> = after.map(|number| number.parse().unwrap()).collect();
    numbers.sort_unstable();
    numbers
}

#[test]
fn each_item_runs_once_on_some_processor() {
    let source = "import faun.host {with_shared!}

        main!(host) -> (
          (error, _) = with_shared!(0, |count| host.workers.each_at_once!(
            7,
            |_| count.change!(|n| (n + 1, if n < 500 then Ok(n) else Error(Last(n)))),
            |n| host.println!(\"ran ${n}\"),
          ))
          host.println!(\"${error}\")
          host.exit!(0)
        )";
    let package = Package::new("tasks-everywhere", source);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    let expected: Vec<_> = (0..500).collect();
    assert_eq!(numbers_after("ran ", &ran.stdout), expected);
    assert!(ran.stdout.ends_with("\nLast(500)\n"), "{}", ran.stdout);
}

#[test]
fn stop_reaches_items_on_every_processor() {
    let source = "import faun.host {both!, with_shared!}

        main!(host) -> (
          clock = host.monotonic_clock
          (ended, started) = with_shared!(0, |count| both!(
            |_| (
              clock.sleep!(Duration.of_milliseconds(50))
              Error(Broken)
            ),
            |_| Error(host.workers.each_at_once!(
              9,
              |_| (
                clock.sleep_until!(clock.now!())?
                Ok(count.change!(|n| (n + 1, n)))
              ),
              |n| (
                slept = clock.sleep_until!(clock.now!().shift(Duration.of_seconds(60)))
                host.println!(\"${slept} ${n}\")
              ),
            )),
          ))
          host.println!(\"${started}\")
          host.println!(\"${ended}\")
          host.exit!(0)
        )";
    let package = Package::new("tasks-stopped-everywhere", source);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    let started = numbers_after("Error(Stopped) ", &ran.stdout);
    assert!(started.len() >= 9, "{}", ran.stdout);
    assert!(started.iter().copied().eq(0..started.len()), "{started:?}");
    let last = format!("\n{}\nError(Broken)\n", started.len());
    assert!(ran.stdout.ends_with(&last), "{}", ran.stdout);
}

/// The function runs in place there, and pauses where it would on its thread.
#[test]
fn every_order_goes_through_work_on_other_threads() {
    let source = "import faun.host {Host, Shared, both!, with_shared!, try_every_order!}

        main!(host) -> (
          still = {connecting: [], reading: [], typing: [], can_stop: True}
          late = try_every_order!(still, |_| counted!(host, add_late!), |count| count == 2)
          host.println!(\"${late.outcome.is_ok()} ${late.states > 3}\")
          once = try_every_order!(still, |_| counted!(host, add_at_once!), |count| count <= 2)
          host.println!(\"${once.outcome.is_ok()} ${once.states > 3}\")
          host.exit!(0)
        )

        counted! : (Host, (Host, Shared(Nat)) => Result({}, _)) => Nat
        counted!(host, add!) -> (
          (_, count) = with_shared!(0, |count| both!(|_| add!(host, count), |_| add!(host, count)))
          count
        )

        add_late! : (Host, Shared(Nat)) => Result({}, _)
        add_late!(host, count) -> (
          before = count.read!(|n| n)
          next = host.workers.run!(before, |n| slowly!(host, n))?
          count.change!(|_| (next, Ok({})))
        )

        add_at_once! : (Host, Shared(Nat)) => Result({}, _)
        add_at_once!(host, count) -> (
          one = host.workers.run!(0, |n| slowly!(host, n))?
          count.change!(|n| (n + one, Ok({})))
        )

        slowly! : (Host, Nat) => Result(Nat, _)
        slowly!(host, n) -> (
          host.monotonic_clock.sleep!(Duration.of_seconds(1))
          Ok(n + 1)
        )";
    let package = Package::new("tasks-tried-elsewhere", source);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.stdout, "False True\nTrue True\n", "{}", ran.stderr);
}

/// `sleep!` returns early at a stop and does not say so, where `sleep_until!` does.
#[test]
fn only_sleep_until_keeps_what_follows_from_coming_early() {
    let source = "import faun.host {Host, Shared, both!, with_shared!, try_every_order!}

        main!(host) -> (
          world = {connecting: [], reading: [], typing: [], can_stop: True}
          plain = try_every_order!(world, |_| said!(host, plain!), is_right)
          until = try_every_order!(world, |_| said!(host, until!), is_right)
          host.println!(\"${plain.outcome.is_ok()} ${until.outcome.is_ok()}\")
          host.exit!(0)
        )

        is_right : List(Str) -> Bool
        is_right(said) -> said == [\"stop\"] | said.first() == Ok(\"up\")

        said! : (Host, (Host, Shared(List(Str))) => Result({}, _)) => List(Str)
        said!(host, remind!) -> (
          (_, said) = with_shared!([], |said| both!(
            |_| (
              host.stop_requests.wait!()?
              said.change!(|words| (words.append(\"stop\"), {}))
              Error(Stopped)
            ),
            |_| remind!(host, said),
          ))
          said
        )

        plain! : (Host, Shared(List(Str))) => Result({}, _)
        plain!(host, said) -> (
          host.monotonic_clock.sleep!(Duration.of_seconds(1))
          said.change!(|words| (words.append(\"up\"), {}))
          Error(Stopped)
        )

        until! : (Host, Shared(List(Str))) => Result({}, _)
        until!(host, said) -> (
          clock = host.monotonic_clock
          clock.sleep_until!(clock.now!().shift(Duration.of_seconds(1)))?
          said.change!(|words| (words.append(\"up\"), {}))
          Error(Stopped)
        )";
    let package = Package::new("tasks-early", source);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.stdout, "False True\n", "{}", ran.stderr);
}

/// Its number would be of another state, or of none.
#[test]
fn state_stays_with_the_function_it_is_passed_to() {
    for (at, body) in [
        "with_shared!(5, |count| count)",
        "with_shared!(5, |count| {count, name: \"kept\"})",
        "with_shared!(5, |count| host.workers.run!(1, |n| count.read!(|m| m + n)))",
        "with_shared!(5, |count| host.workers.run!(count, |given| given.read!(|m| m)))",
        "with_shared!(None, |kept| with_shared!(5, |count| kept.change!(|_| (Some(count), {}))))",
    ]
    .into_iter()
    .enumerate()
    {
        let source = format!(
            "import faun.host {{with_shared!}}

            main!(host) -> (
              _ = {body}
              host.exit!(0)
            )"
        );
        let package = Package::new(&format!("tasks-state-leaves-{at}"), &source);
        let ran = support::faun(&["check"], &package.entry(), &[], b"");
        assert_eq!(ran.status, Some(1), "{body}");
        let said = "error: a `Shared` state is only for the function it is passed to\n";
        assert!(ran.stderr.contains(said), "{body}\n{}", ran.stderr);
    }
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

/// The system says once that something came, so a task that reads part of it, or that
/// waits again at once, is told of the rest.
#[test]
#[expect(clippy::too_many_lines, reason = "one conversation with the server")]
fn server_hears_all_that_its_clients_send() {
    let package = Package::empty("tasks-http");
    let exe = package.root().join("http");
    let example = at_root("examples/tasks/http.fn");
    let output = exe.to_str().unwrap();
    let built = support::faun(&["build", "-o", output], &example, &[], b"");
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    let port = two_ports();
    let mut server = Command::new(&exe).arg(port.to_string()).spawn().unwrap();
    let get = "GET / HTTP/1.1\r\nHost: x\r\n\r\n";
    let hears = |client: &mut TcpStream| {
        let mut response = [0; 93];
        client.read_exact(&mut response).unwrap();
        assert!(response.ends_with(b"\r\n\r\nHello, world!"));
    };

    // A request in two parts, and bodies about as long as what is read at once.
    let mut client = connect(port);
    for part in [&get[..9], &get[9..]] {
        client.write_all(part.as_bytes()).unwrap();
        std::thread::sleep(Duration::from_millis(20));
    }
    hears(&mut client);
    for size in [4095, 4096, 4097, 20000] {
        let head = format!("POST / HTTP/1.1\r\nHost: x\r\nContent-Length: {size}\r\n\r\n");
        client.write_all(head.as_bytes()).unwrap();
        client.write_all(&vec![b'x'; size]).unwrap();
        hears(&mut client);
    }
    // What is asked ahead, and an end that comes with the last request.
    client.write_all(get.repeat(200).as_bytes()).unwrap();
    client.shutdown(Shutdown::Write).unwrap();
    (0..200).for_each(|_| hears(&mut client));
    assert_eq!(client.read(&mut [0]).unwrap(), 0);

    let mut clients: Vec<_> = (0..100).map(|_| connect(port)).collect();
    for _ in 0..20 {
        for client in &mut clients {
            client.write_all(get.as_bytes()).unwrap();
        }
        clients.iter_mut().for_each(hears);
    }
    let sent = Command::new("kill")
        .args(["-INT", &server.id().to_string()])
        .status()
        .unwrap();
    assert!(sent.success() && server.wait().unwrap().success());
}

/// A client's text frame, whose mask is zero.
fn masked(text: &str) -> Vec<u8> {
    let size = u8::try_from(text.len()).unwrap();
    assert!(size < 126);
    let mut frame = vec![0x81, 0x80 | size, 0, 0, 0, 0];
    frame.extend(text.as_bytes());
    frame
}

/// Checks a program that has two connections, `pair.one` and `pair.two`, a list of two
/// more, both ends of a channel and a listener, and does with them what the text says.
#[expect(clippy::too_many_lines, reason = "the program it checks")]
fn check(name: &str, body: &str) -> support::Ran {
    let source = format!(
        "import faun.host {{Ip, TcpListener, TcpStream, all!, both!, each_at_once!}}

        Two = {{one: TcpStream, two: TcpStream}}

        main!(host) -> (
          address = {{ip: Ip.loopback, port: 0}}
          second = Duration.of_seconds(1)
          host.listeners.open!(address) is Ok(listener) else return host.exit!(1)
          host.connections.open!(address, second) is Ok(one)
            else return host.exit!(listener.close!().map(|_| 1).ok_or(1))
          host.connections.open!(address, second) is Ok(two) else return (
            _ = listener.close!()
            _ = one.close!()
            host.exit!(1)
          )
          host.workers.channel!() is Ok((sender, receiver)) else return (
            _ = listener.close!()
            _ = one.close!()
            _ = two.close!()
            host.exit!(1)
          )
          _ = sender.send!(1)
          _ = receiver.receive!()
          streams = accept_two!(listener)
          pair = {{one, two}}
          _ = {body}
          close!(streams)
          _ = listener.close!()
          _ = pair.one.close!()
          _ = pair.two.close!()
          sender.close!()
          receiver.close!()
          host.exit!(0)
        )

        accept_two! : TcpListener => List(TcpStream)
        accept_two!(listener) -> (listener.accept!(), listener.accept!()) is (
          (Ok(one), Ok(two)) then [one, two]
          (Ok(one), Error(_)) | (Error(_), Ok(one)) then [one]
          (Error(_), Error(_)) then []
        )

        read! : TcpStream => Result({{}}, _)
        read!(stream) -> stream.read_some!(1).map(|_| {{}})

        write! : TcpStream => Result({{}}, _)
        write!(stream) -> stream.write!([1])

        read_both! : (TcpStream, TcpStream) => Result(({{}}, {{}}), _)
        read_both!(one, two) -> both!(|_| read!(one), |_| read!(two))

        read_some_of! : (Nat, TcpStream, TcpStream) => Result(({{}}, {{}}), _)
        read_some_of!(0, one, two) -> read_both!(one, two)
        read_some_of!(n, one, two) -> read_some_of!(n - 1, two, one)

        twice! : ({{}} => Result({{}}, e)) => Result(({{}}, {{}}), e)
        twice!(run!) -> both!(run!, run!)

        read_fields! : Two => Result(({{}}, {{}}), _)
        read_fields!(pair) -> both!(|_| read!(pair.one), |_| read!(pair.two))

        read_first! : Two => Result({{}}, _)
        read_first!(pair) -> read!(pair.one)

        read_every! : List(TcpStream) => Result(List({{}}), _)
        read_every!(streams) -> all!(streams, read!)

        close! : List(TcpStream) => {{}}
        close!([]) -> {{}}
        close!([stream, *rest]) -> (
          _ = stream.close!()
          close!(rest)
        )
        "
    );
    let package = Package::new(name, &source);
    support::faun(&["check"], &package.entry(), &[], b"")
}

/// The system wakes one task when something comes, so the other would never go on.
#[test]
#[expect(clippy::too_many_lines, reason = "a table of programs")]
fn tasks_at_once_cannot_wait_for_one_resource() {
    for (at, (body, resource)) in [
        (
            "both!(|_| read!(pair.one), |_| read!(pair.one))",
            "one `TcpStream`",
        ),
        (
            "both!(|_| write!(pair.one), |_| write!(pair.one))",
            "one `TcpStream`",
        ),
        ("read_both!(pair.one, pair.one)", "one `TcpStream`"),
        ("read_some_of!(3, pair.two, pair.two)", "one `TcpStream`"),
        (
            "both!(|_| read!(pair.one), |_| read_first!(pair))",
            "one `TcpStream`",
        ),
        ("twice!(|_| read!(pair.one))", "one `TcpStream`"),
        ("all!([1, 2], |_| read!(pair.one))", "one `TcpStream`"),
        (
            "both!(|_| read!(pair.one), |_| both!(|_| read!(pair.two), |_| read!(pair.one)))",
            "one `TcpStream`",
        ),
        (
            "each_at_once!(9, |_| listener.accept!(), |stream| (
              _ = read!(pair.one)
              _ = stream.close!()
              {}
            ))",
            "one `TcpStream`",
        ),
        (
            "both!(|_| receiver.receive!(), |_| receiver.receive!())",
            "one `Receiver`",
        ),
        (
            "both!(|_| sender.send!(2), |_| sender.send!(3))",
            "one `Sender`",
        ),
        (
            "both!(|_| host.stdin.read_some!(1), |_| host.stdin.read_some!(1))",
            "standard input",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let ran = check(&format!("tasks-share-{at}"), body);
        assert_eq!(ran.status, Some(1), "{body}");
        let said = format!("error: tasks that run at once wait for {resource}\n");
        assert!(ran.stderr.contains(&said), "{body}\n{}", ran.stderr);
    }
}

#[test]
fn tasks_at_once_may_wait_for_different_things() {
    for (at, body) in [
        "both!(|_| read!(pair.one), |_| write!(pair.one))",
        "both!(|_| read!(pair.one), |_| read!(pair.two))",
        "read_both!(pair.one, pair.two)",
        "read_some_of!(3, pair.one, pair.two)",
        "twice!(|_| host.monotonic_clock.sleep_until!(host.monotonic_clock.now!()))",
        "both!(|_| receiver.receive!(), |_| sender.send!(2).set_error(Stopped))",
        "each_at_once!(9, |_| listener.accept!(), |stream| (
          _ = both!(|_| read!(stream), |_| write!(stream))
          _ = stream.close!()
          {}
        ))",
        // One after the other.
        "(
          _ = both!(|_| read!(pair.one), |_| read!(pair.two))
          _ = both!(|_| read!(pair.two), |_| read!(pair.one))
          read!(pair.one)
        )",
        // Each its own part of one value.
        "read_fields!(pair)",
        "read_every!(streams)",
    ]
    .into_iter()
    .enumerate()
    {
        let ran = check(&format!("tasks-apart-{at}"), body);
        assert_eq!(ran.status, Some(0), "{body}\n{}", ran.stderr);
    }
}

/// Without a word it would look like a program that hangs.
#[test]
fn task_that_ignores_its_stop_ends_the_program() {
    let source = "import faun.host {Host, both!}

        main!(host) -> (
          _ = both!(|_| Error(Over), |_| ignore!(host))
          host.exit!(0)
        )

        ignore! : Host => Result({}, _)
        ignore!(host) -> (
          host.monotonic_clock.sleep!(Duration.of_milliseconds(1))
          ignore!(host)
        )";
    let package = Package::new("task-ignores-stop", source);
    let ran = support::faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(ran.status, Some(253), "{}", ran.stderr);
    let reason = "a task goes on though it was told to stop\n";
    assert!(ran.stderr.ends_with(reason), "{}", ran.stderr);
}
