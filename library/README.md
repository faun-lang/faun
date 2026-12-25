# The standard library

`faun.fn` is the public API, `prelude.fn` lists the names that every module can
use without an import, and `targets/` holds each target's
[host](../docs/targets.md). The API is documented in the source, where the
`expect` lines under a definition are its examples and its tests.

The library is built into the compiler. To test an edit without rebuilding
it, name this directory:

```sh
FAUN_LIBRARY=library faun test library/faun.fn
```

After editing a float routine under `float/`, write the
[table that recognizes it](../docs/ranges.md#floats) again.
[STYLE.md](../docs/STYLE.md) has the conventions.

## Documentation

`faun docs` writes the [library's pages](https://faun-lang.org/library/), and
the [hosts' pages](https://faun-lang.org/host/) as one reference for every
target:

```sh
FAUN_LIBRARY=library faun docs library/faun.fn -o site/library
FAUN_LIBRARY=library faun docs -o site/host $(for host in library/targets/*/host.fn; do
  echo --target "$(basename "$(dirname "$host")")" "$host"
done)
```
