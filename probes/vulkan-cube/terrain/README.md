# Streamed terrain

Move with the arrow keys. Page Up and Page Down move a full chunk; Escape
quits. The terrain is a strip of eight predecoded heightfields. Faun generates
the heights once and then sends the two visible chunk IDs and the camera
offset. There is no I/O worker or reactor in this probe.

```sh
FAUN=/path/to/faun ./run.sh --window
FAUN=/path/to/faun ./run.sh --test /tmp/terrain.bmp
faun test terrain.fn
```

Requires Faun, SDL 3.2+ development files, a C compiler, `pkg-config`, and
`glslangValidator`. The Metal path uses `spirv-cross` for the render shaders
and an explicit compute shader with SDL's Metal buffer order.
Linux software Vulkan
was tested in a window and offscreen. The Apple Silicon and WASI controllers
build. The combined and direct runs also passed on Apple Silicon with
Metal validation enabled: all 3,072 tile-center samples matched per run,
and all three image signatures agreed with software Vulkan and WebGPU.

## Two lifetimes, one upload budget

The SDL adapter has two 4 KiB GPU slots and one 4 KiB CPU-visible staging
buffer. The adapter reports which slots and staging are safe to reuse.
Faun chooses which mappings to retire, attempts at most one upload per
tick, and declares which slots to draw through the shared GPU plan. If a slot is busy, missing terrain shows the background; moving
the camera does not wait. Each tick uses the latest view, so obsolete missing
chunks do not build up in a queue.

- **Staging** is writable again after the copy finishes. A draw submitted
  after the copy on the same GPU queue can already use the new data without
  a CPU fence wait.
- **Resident storage** is reusable after its last GPU use finishes. Evicting
  a chunk takes it out of lookup immediately, but does not clear or
  overwrite its storage. The adapter records that dependency when it
  submits the draw, so the caller need not collect every draw's fence.

A prospective API can return busy on upload and retain storage on eviction;
it needn't make chunk owners reason about raw fences. This probe makes the
conservative choice to wait for the old draw before queuing an overwrite.
On a single queue, ordered GPU reuse could instead avoid that delay if the
API guarantees the required ordering and has no remaining users of the old
mapping. CPU-visible staging still needs its own completion rule. Multiple
queues, GPU pointers, and device loss are out of scope.

## Regression

First, a second upload defers even though a GPU slot is free. Then the
camera crosses a chunk boundary while the old frame holds a resident slot.
The test collects only the upload fence, observes the freed staging buffer,
and confirms that it still cannot replace the evicted chunk. It submits
the scrolled frame anyway, then reuses the old slot once its last draw is
collected. There is no device-wide wait until teardown.

The test checks 3,072 tile centers over three captures: chunks 0/1, chunks
1/missing, and chunks 1/2. The old frame remains intact and the final image
uses the replacement data. Extra raster work makes actual overlap observable
on software Vulkan. The check also works if the old fence has already
signaled, since collection and the decision to reuse are explicit.

## Terrain picking on the same GPU queue

The combined probe picks a height out of the exact GPU buffer used to
draw the terrain. The Faun app chooses a visible chunk and declares
compute and readback passes using the same plan as the uploads and draws.
The adapter extends the slot's last use through the pick. Faun may retire
the mapping immediately, but it cannot reuse that storage just because
the old draw completed.

```sh
FAUN=/path/to/faun ./check-combined.sh
```

The script moves the camera and submits a partial frame with the old
pick fence still pending on software Vulkan. After the pick completes,
the replacement upload reuses the slot. The test waits for that copy
before mapping the old readback, which still reports the old height.
Faun rejects the old revision and accepts the new chunk's height. It
also skips a second pick while the one download slot is occupied.

The direct reference skips planner round trips and supplies the same
scripted requests directly to the same adapter and shaders. All three
image signatures, the final BMP, and all 3,072 tile-center samples agree.
Both paths record eight submissions and copies, seven input buffer
bindings, six scripted fence checkpoints, and zero device-wide waits
before teardown. The Faun plan exchanges 182 control bytes with the
temporary process adapter. Capture copies and the scripted checkpoints
are test instrumentation. Counts are not performance timings; these
fixtures do not compare hardware performance.

The two workloads share a real resource on one host, but their passes
still go through fixture-specific pipelines and separate submissions.
The [Rust host](../rust-host/README.md#one-host-for-both-workloads) also runs
this scene with the same signatures and work counts as the direct C path.
Neither variant tests a general executor combining arbitrary workloads
into one command buffer, compiler-emitted effects, or raw GPU addresses.

## Apple Silicon Mac check

From the repository root, run:

```sh
./probes/vulkan-cube/terrain/check-metal.sh
```

The script works when launched from fish. It builds Faun locally and
runs both Metal paths. It does not install packages by default. Pass
`--install` to opt into installing the test dependencies with Homebrew.
It still requires Rust via rustup and the Xcode Command Line Tools.
Both runs should report 3,072 matching samples, with no diff.
