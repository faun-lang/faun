# Networking: resolution, TCP, UDP

**Status: TCP serving is built on x86-64 Linux and Apple Silicon macOS.**
The host has `Listen.bind!`, `TcpListener.accept!`, `TcpStream.receive!`,
`send!`, `send_all!` and `close!`, `Ip` and `Address` with `Ip.parse`, and a
`Watcher`. The poller of [events.md](events.md) and the http library are
built over them. Connecting, name resolution, UDP and Unix sockets are not
built, and their sections are a brainstorm. The shape follows Ori's
proposal: resolution, outbound connections, listeners and UDP are separate
capabilities, and each socket kind is its own linear resource.

## Decided while building TCP serving

- **`SO_REUSEADDR` is always set.** A server restarted at once can bind its
  address while connections from before wind down.
- **A connection reads and writes as a descriptor.** `receive!` is the
  stream read that files use, and `send!` is the write. The `sockaddr` is
  bytes built in Faun and passed as a file name is.
- **Deadlines are on the poller's operations**, not on the blocking calls,
  which wait as long as it takes.
- The peer's address from `accept!` and IPv6 parsing are left for later. An
  IPv6 `Ip` binds already.

## Capabilities

```faun
Host.resolver : Host -> Resolver      # names to addresses
Host.connect : Host -> Connect        # outbound TCP
Host.listen : Host -> Listen          # inbound TCP (built)
Host.udp : Host -> Udp                # datagrams
```

A launcher can reasonably grant any subset. A crawler needs `Resolver` and
`Connect`. A server needs `Listen`, and maybe nothing else. A test double
for any of them is a structural fake.

A later refinement is carried as values and not as types: a `Connect`
limited to certain hosts or ports, or a `Listen` limited to one port. The
type states the category of authority, and the value stores its scope, as
with directory roots.

## Addresses

```faun
Ip : [V4(U32), V6(U64, U64)]
Address : {ip: Ip, port: U16}
```

Addresses are plain values, and parsing one is pure library code. Only
resolution touches the host:

```faun
Resolver.resolve! : (Resolver, Str) => Result(List(Ip), [NotFound, Other(Nat)])
```

Resolution is its own capability because it is the operation with the most
policy per platform: `/etc/hosts`, `nsswitch`, split DNS and search domains.

- **Linux with no libc has no `getaddrinfo`.** The target needs its own
  stub resolver: read `/etc/resolv.conf` and `/etc/hosts`, and send UDP to
  the nameserver. That is a few hundred lines of Faun over the UDP contract,
  written once in the host module. It will not honor `nsswitch` (mDNS,
  LDAP), which is the usual cost of a static binary. Go's pure resolver does
  the same.
- Windows and macOS call `GetAddrInfoW` and `getaddrinfo`, which block. WASI
  0.2 and 0.3 have `ip-name-lookup`.
- In the reactor, resolution is a source (`Resolve(Str, c)`), so the host
  can use a thread pool, `getaddrinfo_a` or its own asynchronous stub
  resolver.

## TCP

Proposed beyond what is built:

```faun
Connect.connect! : (Connect, Address) => Result(TcpStream, ConnectError)
TcpListener.accept! : TcpListener => Result((TcpStream, Address), AcceptError)
TcpStream.shutdown! : TcpStream => Result(TcpReader, [Other(Nat)])  # stop sending
TcpStream.split : TcpStream -> (TcpReader, TcpWriter)                # see events.md

ConnectError : [Refused, Unreachable, TimedOut, Denied, Other(Nat)]
```

- **The same stream shape as files and stdio.** `receive!` returns `End` on
  an orderly close, and `send!` is partial. `send_all!` is the same Faun
  loop as `write_all!`. A structural bound `Readable(r)` or `Writable(w)`
  lets one function copy from any source to any sink.
- **Half-close is a type change.** After `shutdown!` the program can only
  read, so the call returns a `TcpReader`. The type makes a send after
  shutdown impossible. Linearity gives this typestate for free.
- **No socket options at first**, except `TCP_NODELAY`. Latency-sensitive
  code needs it, and it means the same everywhere: `set_no_delay! :
  (TcpStream, Bool) => Result({}, ...)`. Buffer sizes, keepalive and linger
  are a later contract or target-specific.
- **Timeouts.** A blocking `connect!` or `receive!` can wait forever, and
  batch programs need a bound. One option is a deadline argument on the
  blocking calls, which a target implements with a socket timeout option or
  a `poll` before the call. The other is a rule that anything with a
  deadline uses the poller with an `After` source. **Lean:** optional
  deadlines on the blocking calls, since "fetch this URL within 10 seconds"
  should not need a poller. As built, only the poller's operations take one.
- **`SIGPIPE`.** A send to a reset peer is `Err(BrokenPipe)` and never a
  signal. The Linux target ignores the signal in any program that writes
  (see [console.md](console.md#why-are-broken-pipes-values)). Sending with
  `MSG_NOSIGNAL` would keep a socket write safe even in a program that
  never ignored it.

## UDP

```faun
Udp.bind! : (Udp, Address) => Result(UdpSocket, BindError)
UdpSocket.send_to! : (UdpSocket, Address, List(U8)) => Result({}, SendToError)
UdpSocket.receive_from! : (UdpSocket, Nat) => Result((List(U8), Address), ReceiveError)
UdpSocket.close! : UdpSocket => Result({}, [Other(Nat)])
```

- A datagram goes whole or not at all, so `send_to!` returns `{}`, not a
  count. A datagram over the path MTU is the host's to fragment or reject
  (`TooLarge`).
- `receive_from!` truncates to `n` bytes on every platform, silently on
  some. It returns a `truncated: Bool` where the platform reports it
  (`MSG_TRUNC` on Linux), and the rest is documented.
- Connected UDP (`connect` plus `send`) is a later refinement. It only
  saves the address argument.
- Multicast, broadcast and interface enumeration are separate contracts.

## What is left out

- **TLS and HTTP.** These are libraries or separate host contracts. Where
  the platform has a trusted TLS stack (Windows SChannel, Apple's Network
  framework, the browser's `fetch`), an `Https` contract can use it. On
  Linux with no libc, TLS is a Faun library, which is large but pure apart
  from `Entropy` and the clock.
- **Unix domain sockets.** A separate Unix-only contract, rooted in a `Dir`
  as files are. It matters for Wayland (see [graphics.md](graphics.md)) and
  for local daemons.
- **Raw sockets and ICMP.** Target-specific.

## Browser

A browser has no TCP or UDP, only `fetch`, WebSocket and WebRTC. The browser
target omits `Connect`, `Listen` and `Udp`, and offers `Http` and
`WebSocket` contracts. A program written against `Http` runs in the browser
and on native targets that provide the same contract. A program written
against `Connect` runs only natively.

## Mapping check

- **`connect!`:** `socket` + `connect` on Linux, `tcp-socket.connect`
  (async) on WASI 0.3, `WSASocketW` + `connect` on Windows.
- **`accept!`:** `accept4` on Linux, the `tcp-socket.listen` stream on WASI
  0.3, `accept` on Windows.
- **`receive!`, `send!`:** the descriptor's read and write on Linux,
  `stream<u8>` on WASI 0.3, `WSARecv` and `WSASend` on Windows.
- **`send_to!`:** `sendto` on Linux, `udp-socket.send` on WASI 0.3,
  `WSASendTo` on Windows.
