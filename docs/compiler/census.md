# Allocation census

On x86-64 Linux, run the application with the same input as `faun run`.
For example, with a checkout of
[faun-lang/benchmarks](https://github.com/faun-lang/benchmarks) beside this
one, measure its
[graph benchmark](https://github.com/faun-lang/benchmarks/tree/main/suites/goose/graph):

```sh
faun census -o graph.json ../benchmarks/suites/goose/graph/main.fn -- 500000
```

The application keeps its standard streams. Without `-o`, the report goes
to standard error alongside diagnostics. Use a separate file for parsing.
The compiler reads events from a pipe while the program runs. Count time
and resident memory in a separate ordinary build. The compiler holds a
table proportional to the number of live blocks, and writing the events
can slow the program considerably.

## What a block means

A block is one grant from the [heap](memory.md), including a block mapped
alone. One run of cells or chunk of a region counts once. Individual
cells within it, static workspaces, stack frames and the census buffer
are outside this count. Sharing a buffer counts it once. A block remains
live until it goes back to the allocator, even if its contents have
already died. A tree builder can park one empty region chunk for reuse.

## JSON version 1

All sizes are bytes. The top-level figures cover the whole run.

- `acquisitions` and `releases` count physical blocks. `requested`
  includes the header before word and page rounding. `granted` includes
  rounding and small remainders the heap could not split off.
- `extensions` counts successful requests for more room, including ones
  that already fit the last mapped page. `moved` counts changes of address.
  A move keeps the original site and birth. `extension_bytes` counts
  additional granted bytes. Add it to `granted` for cumulative grants.
  `failed_extensions` includes `failed_nonheap_extensions`, attempts on
  addresses outside the live table such as static workspace buffers.
- `arena_bytes` sums successful arena growth. A separate large mapping
  contributes to the extent only until its last release.
- `sites` is indexed by physical request site in this build. The caller
  is the machine function issuing the request, including shared runtime
  helpers. Several sites can have the same name. A miss in the scalar
  workspace is charged to the caller of `seq.small`. IDs can change
  between compilations. Use `faun emit target` to inspect the helpers.
- Each site's `sizes` maps initial granted size to frequency.
  `lifetimes` counts released blocks by subsequent acquisitions before
  release, in bins 0–3, 4–15, 16–255, 256–4095 and 4096 or more.
  `lifetime_bytes` sums their final sizes in the same bins.
  Blocks still held at exit are excluded from both.

## Snapshots

`peak_live` is the first event with the largest sum of held block sizes.
`peak_extent` maximizes arena bytes plus currently mapped bytes, breaking
ties by live bytes. `end` is the state at program exit. In each snapshot,
`by_site` and `blocks_by_site` give simultaneous live bytes and counts,
indexed like `sites`. `mapping_sizes` counts live mappings by extent.
`requested` reflects the most recent successful request for each block.

The gap between `live` and `requested` measures rounding and unsplit
remainders. Both include spare collection capacity. The gap between
`extent` and `live` includes arena headers, free blocks and untouched
space. Neither gap measures resident pages or proves fragmentation.
An exit snapshot alone cannot establish a leak.
