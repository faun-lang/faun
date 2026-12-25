# pulse

Play sound on Linux, through PulseAudio or PipeWire.

The API and its `expect` examples are in [`src/`](src).

## Decisions

- **The server asks and the program sends.** `Needs` says how many frames there is
  room for, and `play!` takes that many or fewer. This is a window's `Draw` and
  `present!`, so one loop runs both, and no code runs on a thread that must
  not be late.
- **`play!` takes all the frames or none,** so there is no rest to keep. More
  than the stream needs is an error, as a program that never waits would otherwise
  fill the server's memory and be heard later and later.
- **Silence is never hidden.** `Underrun` says that frames came too late. The stream
  goes on with the next frames played.
- **`finish!` and `close!` differ.** The first lets what was played be heard and
  reports when it was. The second drops it.
- **A frame is a pair of `F32`,** so a list cannot end in half a frame. The server
  mixes in floats and converts to what the device takes, as it does the number of
  frames per second.
- **The protocol is a library, not part of the host,** as with
  [wayland](../wayland/README.md). The host's `Sound` only connects to the server.
  Each command's effect on the stream is pure, and tested without a server.

## Limits

- Playing only, though the host's `Sound` would let a program record.
- Frames cross on the socket, 384 kB a second for 48000 frames, and not in shared
  memory.
- PulseAudio lets the user it runs as connect. A server that wants a cookie, such as
  one of another user, is `Denied`.
- Linux only.

## Examples

- [`examples/tone.fn`](examples/tone.fn) plays a tone for as many milliseconds
  as its argument says: `faun run examples/tone.fn -- 250`.
