# Particle simulation and asynchronous readback

There are 4,096 particles. Press S to snapshot a step and Esc to quit.

```sh
FAUN=/path/to/faun ./run.sh --window /tmp/particles.bmp
FAUN=/path/to/faun ./run.sh --test /tmp/particles-test.bmp
faun test particles.fn
```

Requires Faun, SDL 3.2+ development files, a C compiler, `pkg-config`, and
`glslangValidator`. Vulkan on Linux is verified, including the headless
test. The Metal path generates MSL with `spirv-cross`; it has not been run
on a Mac.

Faun seeds the state once (64 KiB) and then sends eight bytes per step:
source bank, destination bank, destination epoch, and the optional snapshot.
The planner rejects an aliased read/write step, an old epoch, or a draw or
snapshot naming the wrong version. The adapter checks the wire constraints
again before recording. Particle updates run on the GPU, alternating two
physical buffers. The draw reads the new version on the same queue.
No CPU particle upload occurs after the seed.

## Snapshot without stopping the simulation

A snapshot copies the image and particle records into a separate transfer
buffer in the same submission. The adapter associates that buffer with the
submission fence and source epoch. Polling only maps and reads the buffer
once the fence is signaled. A second request while this single slot is held
reports busy, but its simulation step still runs.

The scripted test requests step 8, attempts a second snapshot at step 9,
and submits through step 16. It verifies the saved state of **all 4,096
particles** against their initial positions and velocities, not against the
state at the time of collection. It also rejects an aliased packet before
encoding. The software-Vulkan test observed a pending snapshot fence when
subsequent steps were submitted. An intentionally heavier snapshot draw
makes overlap easier to observe; this is not a performance benchmark.
No device-wide idle wait is used during the simulation.

The API distinction is between a **logical version** of a resource and a
**readback ticket**. A physical bank is reused two steps later, but the
ticket still names the step that was copied to staging. The planner can
check the first; only the backend can say when the second is ready. In
this probe the adapter handles completion and saves the BMP itself. A
general host API should report `Busy` or return a ticket, then deliver it
through a completion event; it should not give callers a borrowed pointer
into staging. Multi-queue work, cancellation, and recovery after device
loss are outside this test.
