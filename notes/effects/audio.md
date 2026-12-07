# Audio

**Status: brainstorm.** Nothing is built. Audio is the hardest of these
contracts for Faun, because most platforms want an audio callback, and Faun
has no effectful callbacks and no threads.

## The constraint

Audio hardware consumes samples at a fixed rate. If the program is late, the
listener hears a glitch. Platforms offer two models:

- **Pull.** The platform calls a function on a real-time thread: "give me
  256 frames now". CoreAudio, AAudio, WASAPI in event mode, JACK, PipeWire's
  native API and the browser's `AudioWorklet` work this way. It gives the
  lowest latency, but the callback must not block or allocate.
- **Push.** The program writes blocks of frames, and the write blocks while
  the device's buffer is full. ALSA's `snd_pcm_writei`, SDL's
  `SDL_QueueAudio` and PulseAudio's simple API work this way. It is easier,
  with more latency.

Faun cannot pass the platform an effectful callback, and the host must not
retain even a pure function after the call returns. So neither model maps
directly.

## Proposal: push for batch, a reactor source for interactive

**Batch (a player, a synthesizer that renders a file):** audio output is a
stream of frames, as `Stdout` is a stream of bytes:

```faun
Audio.open_output! : (Audio, Format) => Result(AudioOut, [NoDevice, Unsupported, Other(Nat)])
AudioOut.write! : (AudioOut, Samples) => Result(Nat, [Disconnected, Other(Nat)])  # frames taken
AudioOut.drain! : AudioOut => Result({}, ...)     # wait until everything queued has played
AudioOut.close! : AudioOut => Result({}, ...)

Format : {rate: Nat, channels: Nat}
Samples = List(F32)                               # interleaved, in -1.0 to 1.0
```

- **`write!` is partial and blocks**, and `write_all!` is the usual Faun
  loop. On a pull platform the host keeps a ring buffer: `write!` copies
  into it and blocks when it is full, and the platform's callback drains it.
- **The format is negotiated, not demanded.** `open_output!` requests a rate
  and a channel count, and the returned `AudioOut` reports what the device
  runs (`AudioOut.format`). Resampling is a Faun library.
- **The sample type is `F32`, interleaved.** Every modern mixer is float
  internally, and a portable contract should pick one type.
- **Time is counted in frames.** `AudioOut.played! : AudioOut => U64` is the
  one clock that stays in sync with what is heard. A/V sync uses it, never
  the wall clock.
- **Underruns are counted, not raised.** `AudioOut.underruns! -> Nat`. A
  glitch is a quality problem, not an error that should abort a `?` chain.

**Interactive (a game, a live instrument):** the reactor requests audio:

```faun
Source : [..., AudioWanted(AudioOut, c)]
Event : [..., AudioWanted(AudioOut, Nat, c)]      # this many frames would keep the buffer full
```

The handler renders that many frames from its state and calls `write!`,
which will not block because the host said there is room. Then it arms the
source again. Latency is the host's buffer depth, typically 10 to 20 ms, and
every activation has to finish in less than that. That is plausible for an
activation that renders a few hundred frames. It is the contract a game's
audio thread already has, moved to the one thread.

## Turning the platform's callback into an event

Where the platform insists on a callback, the target converts it into
something a poller can wait on. This is trusted code below Faun, written
once per target, and it never calls into Faun:

1. **The callback copies from a ring buffer.** A single-producer,
   single-consumer ring sits between Faun (the producer) and the platform's
   audio thread (the consumer). If the ring runs dry the callback writes
   silence and counts an underrun. It never blocks, allocates or takes a
   lock.
2. **Below a threshold, the callback wakes the poller.** It writes to an
   `eventfd` on Linux, calls `SetEvent` on Windows, triggers a `kqueue` user
   event on macOS, or calls `Atomics.notify` in the browser. That handle is
   in the poller like any socket.
3. **Faun sees `AudioWanted`** and refills the ring in an ordinary
   activation.

The ring's depth is the latency: 512 frames at 48 kHz is about 10.7 ms. The
host may dispatch audio events ahead of others, since dispatch order is
unspecified.

A simpler variant skips the wake-up: the callback only sets a flag, and the
program checks it once per video frame. That works if the ring stores more
than one frame's worth of audio (about 17 ms at 60 Hz, plus margin). The
wake-up handle removes that frame of added latency.

Several platforms need no callback: ALSA's kernel PCM device can be waited
on with `poll`, WASAPI in event mode provides an event handle, and AAudio
has a blocking write mode. CoreAudio and the browser's `AudioWorklet` force
a callback. The ring-and-wake adapter is one of the shared adapters in
[bindings.md](bindings.md).

## Why not a pure render callback?

`render : (S, Nat) -> (S, Samples)` is pure, so the host could call it on
the real-time thread with no effect-ordering problem. It fails on three
counts:

1. The host would have to retain the function value across returns, which
   second-class functions forbid, and the state `S` would have to live in
   the audio thread's custody.
2. Faun's runtime allocates and counts references, and neither is real-time
   safe unless the target proves the render path free of allocation.
3. Changing the state from the program (a note on, a volume change) needs a
   channel into the audio thread, which is shared-memory concurrency.

It remains a possible later contract: "a render function Barb proves bounded
and free of allocation, on a state of fixed size, receiving messages as
values". That is a real-time profile, which whole-program analysis could
certify. It is not first.

## Input

`open_input!` returns an `AudioIn` with a `read!` of frames, symmetric with
output, and a reactor source `AudioReady(AudioIn, c)`. Microphone access is
a capability a platform prompts for, so opening can return `Denied`.

## Linux without libc

This is the awkward target. The options, most plausible first:

1. **The ALSA kernel interface directly.** Open `/dev/snd/pcmC0D0p`, set
   hardware parameters with `SNDRV_PCM_IOCTL_HW_PARAMS`, and write with
   `SNDRV_PCM_IOCTL_WRITEI_FRAMES`. That is all syscalls, and it works when
   nothing else has the device open. On a desktop running PipeWire,
   something usually does.
2. **The PipeWire or PulseAudio protocol over a Unix socket.** The Pulse
   native protocol is poorly documented but has been reimplemented outside
   PulseAudio, and PipeWire serves it. It is more code, but it is pure bytes
   over a socket, and it is the right choice on desktops.
3. **A dynamically linked Linux variant** that loads `libasound` or
   `libpipewire`. It is the least work, but it gives up the static binary.

## Mapping check

- **Linux (static):** ALSA ioctls, or the Pulse protocol. Push.
- **macOS:** CoreAudio `AudioUnit`. The pull callback drains a ring.
- **Windows:** WASAPI shared mode, event-driven. A host thread fills from a
  ring.
- **Browser:** `AudioWorklet` and a `SharedArrayBuffer` ring. Reactor only,
  since nothing may block.
- **WASI:** none, so the contract is omitted.
- **Board:** I2S with DMA double buffering is the `AudioWanted` event, one
  per half-buffer interrupt. So the reactor form works from a
  microcontroller up to a browser.
