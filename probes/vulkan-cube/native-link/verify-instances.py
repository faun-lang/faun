"""Check every tile center in the actual 10,000-instance X11 window."""

from pathlib import Path
import selectors
import os
import subprocess

HERE = Path(__file__).resolve().parent
EDGE = 800
SIDE = 100


def verify():
    pixels = None
    with (
        subprocess.Popen(
            [HERE / "check-window.sh", "--capture-instances"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            env={**os.environ, "SDL_VIDEO_DRIVER": "x11"},
            bufsize=0,
        ) as child,
        selectors.DefaultSelector() as selector,
    ):
        try:
            selector.register(child.stdout, selectors.EVENT_READ)
            pending = b""
            while True:
                if not selector.select(timeout=120):
                    raise RuntimeError("timed out waiting for instance window")
                data = os.read(child.stdout.fileno(), 16384)
                if not data:
                    break
                pending += data
                while b"\n" in pending:
                    line, pending = pending.split(b"\n", 1)
                    print(line.decode(errors="replace"), flush=True)
                    if line == b"10,000-instance window ready.":
                        pixels = subprocess.check_output(
                            ["import", "-window", "Faun NoGFX", "-depth", "8", "rgb:-"],
                            timeout=10,
                        )
                        child.stdin.write(b"y")
            if child.wait(timeout=10):
                raise RuntimeError("instance viewer failed")
        finally:
            if child.poll() is None:
                child.kill()

    assert pixels is not None and len(pixels) == EDGE * EDGE * 3
    for y in range(SIDE):
        for x in range(SIDE):
            at = 3 * ((8 * y + 4) * EDGE + 8 * x + 4)
            # The image reads top-down; the world grid starts at the bottom.
            rgb = (255, 0, 0) if (x + SIDE - 1 - y) % 2 == 0 else (0, 255, 0)
            assert tuple(pixels[at : at + 3]) == rgb, (x, y, pixels[at : at + 3])
    print(
        "All 10,000 presented instance centers match their expected position and tint."
    )


if __name__ == "__main__":
    verify()
