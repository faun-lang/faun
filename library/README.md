# The standard library

`faun.fn` is the public API, `prelude.fn` chooses what every module sees
without an import, and `targets/` holds each target's
[host](../docs/targets.md). The source is the reference: the `expect` lines
under a definition are its examples and its tests.

The library is built into the compiler. To test an edit without rebuilding
it, name this directory:

```sh
FAUN_LIBRARY=library faun test library/faun.fn
```

After editing a float routine under `float/`, write the
[table that recognizes it](../docs/ranges.md#floats) again.
[STYLE.md](../docs/STYLE.md) has the conventions.
