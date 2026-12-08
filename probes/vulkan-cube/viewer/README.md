# Texture viewer

Open a BMP, pan with the arrow keys, zoom with the mouse wheel or `+` and
`-`, and reset with Home. Replace the file on disk to reload it, or press
R. A failed reload leaves the last good image in place.

```sh
FAUN=/path/to/faun ./run.sh /path/to/image.bmp
FAUN=/path/to/faun ./run.sh --test
faun test viewer.fn
```

Requires SDL 3.2+ development files, a C compiler, Faun, and a GPU backend.
The test needs no display on Vulkan. Vulkan is the default on Linux; Metal
is selected on macOS, but that path has not been run. This viewer uses SDL's
built-in GPU blit and does not require a separate shader compiler.

Faun computes the crop from input events. SDL handles window events, BMP
loading, texture upload and presentation. The prototype sends one byte per
control event to a local Faun process and gets a crop back. It does not use
this round trip to draw each frame. This process boundary is scaffolding,
not a proposed graphics ABI.

## Replacement and completion

Upload a fresh image, then swap the viewer's single logical
texture slot on the event-loop thread. Replacing the slot increments its
generation, so a command bearing the old generation is rejected before it is
recorded. [SDL defers physical texture destruction](https://wiki.libsdl.org/SDL3/SDL_ReleaseGPUTexture)
for submissions that already refer to the old texture. There is no
device-wide wait during replacement. The adapter still owns validation of
its logical handle; SDL does not know about that handle.

In `--test`, Faun supplies the script. The adapter pre-uploads a
different-sized blue image, submits two red draws into separate capture
targets, swaps the logical slot, and submits a blue draw. Only then does it
wait on the individual capture fences. It checks red/red/blue and rejects a
new draw naming the retired generation. The test logs both old fence
statuses immediately before replacement. On fast hardware both may already
be complete, in which case the color check is still valid but it did not
observe overlap. Linux lavapipe was tested with both old fences outstanding.
Pre-uploading isolates the handle-lifetime test from the driver cost of
creating and uploading the new image.

This covers one device, one logical image and full replacement. It does not
cover partial updates, a general resource registry, arbitrary shader memory
access, or device-loss recovery.
