# dns

Look up what the domain name system has for a name: addresses, mail servers,
services, text and aliases.

The library performs no effects. A `Lookup` says what to send to which server and
what a datagram that came back means, and the program sends, waits and passes it
the bytes. So it runs over blocking sockets, over the
[poller](../poller/README.md), or over a test's list of datagrams.

## Decisions

- **The id is an argument.** It must be random and new for each lookup, and the socket's
  port one that the system picked. Who can guess both can answer in the server's place.
- **What is not the response is ignored,** not an error, since anyone can send a
  datagram: one from another address, with another id, or for another name.
- **Any bytes can be parsed.** A compressed name continues only earlier in the message
  and at most 127 times, so a message can neither loop nor be slow to read.
- **Records of other names are parsed and not believed.** `addresses` follows the
  aliases of the name that was asked for.
- **A name with no records of a kind is not an error.** `NoSuchName` says it has none
  of any kind.
- **`Truncated` is returned.** The library does not ask again over a stream.
- **Only the servers it is passed are asked.** It does not read `/etc/resolv.conf`,
  `/etc/hosts` or what macOS is set up with, so it does not find every name that other
  programs on the machine do. That is what
  [a capability of the host's](../../../docs/language/host.md) is for.

## Examples

- [`lookup.fn`](examples/lookup.fn): Print a name's addresses, asking each server twice.

[API source](src/dns.fn).
