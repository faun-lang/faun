# Files

**Status: brainstorm.** What is built is `Files.open!(name, Mode)`, which is
confined to the directory the program starts in, and a linear `File` with
partial `read!` and `write!` and a `close!`. Linux, WASI and Windows enforce
the confinement. sim65 checks names textually.

## Shape

Directory capabilities replace the single `Files` service. That is the
Capsicum and WASI preopen model, and it gives a program as many roots as it
was granted:

```faun
Host.dir : Host -> Dir               # read-write, rooted where the program runs
Host.read_dir : Host -> ReadDir      # the same root, read-only

Dir.sub! : (Dir, Str) => Result(Dir, OpenError)    # narrow to a subdirectory
Dir.read_only : Dir -> ReadDir                     # pure attenuation
```

- **Authority is split by type, never by bits on a handle.** `ReadDir` has
  `open_read!`, `list!` and `stat!`. `Dir` has those and creating, writing,
  removing and renaming.
- **A root `Dir` is unrestricted.** Its descriptor is the host's and lives
  for the whole program.
- **A subdirectory is a pure prefix (lean).** A `Dir` from `sub!` that
  stores a descriptor is linear and needs `close!`. The alternative is a
  pure `sub` that returns a root and a path prefix, and resolves the prefix
  again on every open. That costs a longer path per call, and it drops the
  obligation and the syscall. A target may still back a subdirectory with a
  descriptor internally.

## Names

- A name is a `Str` of `/`-separated components relative to a directory
  capability. `..`, a leading `/`, an empty component and NUL are rejected
  before the host is called, as `[Escapes, InvalidName]`. The check is Faun
  code, shared by every target.
- Symlinks cannot escape either. Linux uses `openat2` with
  `RESOLVE_BENEATH`. WASI enforces it itself. Windows opens relative to a
  directory handle and rejects a path through any link. A target that
  cannot confine symlinks, such as sim65, treats them as unsupported. It
  never weakens the rule.
- **Names that Windows cannot create** (`CON`, `aux.txt`, names with a
  trailing dot or space, `:`) are rejected on Windows only. The portable
  contract says that which names are valid is a host property. A portable
  lint could warn about them everywhere ([lints](../lints.md)).
- Case sensitivity and Unicode normalization are host properties too. They
  are documented, not emulated.

## Opening

A mode sum is simpler than a flags record, and each mode maps to one fixed
set of flags per target, as the built `Mode` does:

```faun
ReadDir.open_read! : (ReadDir, Str) => Result(Reader, OpenError)
Dir.open_write! : (Dir, Str, [Overwrite, Append, CreateNew]) => Result(Writer, OpenError)
Dir.open_edit! : (Dir, Str, [Existing, CreateIfAbsent]) => Result(File, OpenError)
```

This splits `File` into `Reader`, `Writer` and `File` (read and write). The
split turns "wrote to a file opened for reading" into a type error where it
is an `EBADF` today. All three are linear.

## Reading and writing

```faun
Reader.read_at! : (Reader, U64, Nat) => Result([Data(List(U8)), End], ReadError)
File.write_at! : (File, U64, List(U8)) => Result(Nat, WriteError)
Writer.sync! : Writer => Result({}, WriteError)
Writer.close! : Writer => Result({}, WriteError)       # consumes on both branches
```

- **Positional reads and writes are primary for random access.** `pread`
  and `pwrite`, WASI's `fd_pread`, and `ReadFile` with an offset are each
  one call. They have no cursor state, and they are what a database or an
  archive reader wants. Streams keep the cursor, because the kernel keeps
  it anyway.
- **`read!` and `write!` are partial.** `read_to_end!` and `write_all!` are
  Faun loops.
- **Offsets are `U64`.** File sizes are bounded by the host, not by `Nat`,
  and the type says so.
- **`sync!` is its own operation.** Durability is never implied by
  `close!`.

## Namespace operations

```faun
ReadDir.stat! : (ReadDir, Str) => Result(Stat, StatError)
ReadDir.list! : (ReadDir, Str) => Result(List(Entry), ListError)
Dir.make_dir! : (Dir, Str) => Result({}, [AlreadyExists, NotFound, Denied, Other(Nat)])
Dir.remove! : (Dir, Str) => Result({}, [NotFound, NotEmpty, Denied, Other(Nat)])
Dir.rename! : (Dir, Str, Str) => Result({}, RenameError)   # within one Dir: atomic replace

Stat : {kind: [File, Directory, Link, Other], size: U64, modified: [Known(Timestamp), Unknown]}
Entry : {name: Str, kind: [File, Directory, Link, Other]}
```

- `list!` returns the whole directory as a list, in an unspecified order.
  The target loops over `getdents64` or `fd_readdir` internally, because
  the platform's cursor is a detail Faun should not see. A streaming
  variant can come later. Very large directories are rare, and a list keeps
  the API pure-shaped.
- Only `rename!` within one `Dir` promises atomicity. A rename across
  capabilities might cross filesystems, so it is a separate operation or
  absent.
- Timestamps have host precision, and `Unknown` is an honest result (FAT,
  some WASI hosts).

## Whole-file helpers (library, not host)

```faun
read_file! : (ReadDir, Str) => Result(List(U8), ...)          # open, read_to_end, close
write_file! : (Dir, Str, List(U8)) => Result({}, ...)         # write temp, sync, rename
```

`write_file!` is the atomic-replace idiom written once: write a temporary
sibling, `sync!`, then `rename!` over the target. It is Faun code over the
contract above, so every target gets it correct, and no host needs a "write
atomically" primitive.

## What is left out

- **A current working directory.** It is process-global mutable state. The
  starting directory is the root `Dir`.
- **Absolute paths.** A tool that needs `/etc/hosts` is granted a `ReadDir`
  for `/etc` by its launcher, or uses a target-specific `host.root_dir`
  that only full-authority targets offer.
- **`mmap`.** A mapped file changes under the program when another process
  writes it, which breaks value semantics for a `List(U8)`. A target may
  use a private mapping to implement `read_file!` on a file it knows will
  not change, but that is the target's optimization, never a contract a
  program sees.
- **Locks, permissions, ownership, extended attributes.** These are
  Unix-specific or Windows-specific contracts, if they are ever needed.

## Mapping check

Each is one primitive per call, apart from the listing loop.

- **`open_read!`:** `openat2` (`RESOLVE_BENEATH`) on Linux, `path_open` on
  WASI preview 1, `NtCreateFile` with a root handle on Windows.
- **`read_at!`:** `pread64` on Linux, `fd_pread` on WASI preview 1,
  `ReadFile` with an offset on Windows.
- **`list!`:** a `getdents64` loop on Linux, an `fd_readdir` loop on WASI
  preview 1, a `NtQueryDirectoryFile` loop on Windows.
- **`rename!`:** `renameat2` on Linux, `path_rename` on WASI preview 1,
  `SetFileInformationByHandle` on Windows.
- **`sync!`:** `fdatasync` on Linux, `fd_datasync` on WASI preview 1,
  `FlushFileBuffers` on Windows.
