# postgres

A client for PostgreSQL, written in Faun down to the protocol, so a program needs nothing
from its host but sockets, a clock and random bytes.

```ruby ignore
settings = {user: "ada", password, database: "shop", *default_settings}
with_database!(host, settings, |db| (
  rows = db.query!("select id, name from people where age > $1", [Integer(30)])?
  people = rows.try_map(person)?
  db.in_transaction!(|tx| (
    tx.execute!("update accounts set sum = sum - 5 where id = $1", [Integer(1)])?
    tx.execute!("update accounts set sum = sum + 5 where id = $1", [Integer(2)])
  ))
))

person : Row -> Result({id: Int, name: Str}, RowError)
person(row) -> Ok({id: row.parse("id")?, name: row.text("name")?})
```

The API and its `expect` examples are in [`src/`](src/postgres.fn).

## Decisions

- **Any number of tasks can use one `Database`.** It opens connections as they are needed,
  up to a limit, and a query waits for one that is free. So the routes of a web server share
  the database that `main!` opened.
- **Each connection has a task of its own,** which takes requests from a list that all tasks
  see. A task that is told to stop, or runs out of time, only stops waiting. Its connection
  finishes the query, and then serves the others. This is also how `Database` can be a plain
  value, as no other task ever has the socket.
- **A transaction is a function.** It is committed if the function returns `Ok`, and rolled
  back on an `Error`, a time limit or a stop. If the function returns `Ok` although a
  statement had failed, PostgreSQL turns the commit into a rollback without an error, so
  `in_transaction!` returns `Error(RolledBack)`. A `begin` outside it is an error, as the
  next query may be on another connection.
- **Values are sent apart from the query,** so text from a user cannot change what the query
  does. `query!` runs one statement in one round trip and leaves no prepared statement on
  the server.
- **Values go both ways as text.** A program can then read and send every type that
  PostgreSQL has, also those this library has no function for.
- **A column is read by its name and as the type that the program expects.** Two columns of
  one name are an error when that name is read, as in a join of tables that both have an
  `id`.
- **A password is only used for SCRAM-SHA-256,** PostgreSQL's default since version 14. It is
  never sent, and the server has to prove that it knows the password as well. A server that
  asks for the password itself, or for its MD5 digest, gives `UnsupportedSignIn`.
- **A result has a limit in bytes and a query one in time,** both in `DatabaseSettings`.
- **`Connection` is the protocol as a value.** It takes the bytes that arrived and returns
  events and the bytes to send, so its tests repeat a conversation that was recorded with
  PostgreSQL 16, divided at every place.

## Limits

- Nothing is encrypted. The password stays secret, but anyone on the network between can
  read and change the queries and the results.
- There is no `COPY`, no `LISTEN` and no cursor. A result is returned whole.
- A query that has taken too long is not cancelled. The server may go on with it after its
  connection is closed.
- Arrays are sent and read as text, such as `{1,2,3}`.
- A password with characters outside ASCII is used as it is written, without the
  normalization of RFC 4013.
- A `Database` stays on its thread. Each worker calls `with_database!` itself.
- What a query sets for its session, such as `search_path`, stays with one of the
  connections. Set it for the user or the database instead.
- If the server closes a connection, the next query on it fails, unless the connection has
  been idle for a second. It is then tried first, and replaced if it has ended.
- The program passes the server's address, since the host does not look up names. The
  [dns](../dns/README.md) library can.
- `with_database!` needs a host with tasks: x86-64 Linux or macOS.

## Example

- [`tasks.fn`](examples/tasks.fn): Keep a list of things to do.
