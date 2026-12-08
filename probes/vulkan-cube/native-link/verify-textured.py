"""Check presented X11 pixels against the original offscreen Vulkan viewer."""

import hashlib
import importlib.util
import os
from pathlib import Path
import selectors
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "gltf_reference", HERE.parent / "gltf/verify.py"
)
REFERENCE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REFERENCE)


def capture(asset):
    env = {**os.environ, "SDL_VIDEO_DRIVER": "x11"}
    front = resized = None
    with (
        subprocess.Popen(
            [HERE / "check-window.sh", "--capture", asset],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            env=env,
            bufsize=0,
        ) as child,
        selectors.DefaultSelector() as selector,
    ):
        try:
            selector.register(child.stdout, selectors.EVENT_READ)
            pending = b""
            while True:
                if not selector.select(timeout=120):
                    raise RuntimeError("native capture timed out")
                data = os.read(child.stdout.fileno(), 16384)
                if not data:
                    break
                pending += data
                while b"\n" in pending:
                    line, pending = pending.split(b"\n", 1)
                    print(line.decode(errors="replace"), flush=True)
                    if line not in (
                        b"Textured front ready.",
                        b"Textured resize ready.",
                    ):
                        continue
                    pixels = subprocess.check_output(
                        ["import", "-window", "Faun NoGFX", "-depth", "8", "rgb:-"],
                        timeout=10,
                    )
                    if line == b"Textured front ready.":
                        front = pixels
                    else:
                        resized = pixels
                    child.stdin.write(b"y")
            if child.wait(timeout=10):
                raise RuntimeError("native capture failed")
        finally:
            if child.poll() is None:
                child.kill()
    assert front is not None and len(front) == 800 * 720 * 3
    assert resized is not None and len(resized) == 480 * 300 * 3
    return front, resized


def counts(pixels):
    panels = []
    for top in (130, 196, 264, 330, 397, 463, 530, 597):
        green = red = 0
        for y in range(top + 4, top + 54):
            for x in range(405, 453):
                i = 3 * (y * 800 + x)
                r, g, b = pixels[i : i + 3]
                green += g > 120 and r * 2 < g and b * 2 < g
                red += r > 120 and g * 2 < r and b * 2 < r
        panels.append((green, red))
    return panels


def verify(path):
    source = path.read_bytes()
    if hashlib.sha256(source).hexdigest() != REFERENCE.DIGEST:
        raise SystemExit("expected the pinned Texture Settings Test GLB")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for mode in ("normal", "wrong", "reverse"):
            asset = directory / (mode + ".glb")
            asset.write_bytes(
                source if mode == "normal" else REFERENCE.variant(source, mode)
            )
            front, resized = capture(asset)
            if mode == "reverse":
                assert front == original, "native depth depends on draw order"
                continue
            baseline = directory / mode
            subprocess.run(
                [HERE.parent / "gltf/run.sh", asset, baseline],
                check=True,
                env={**os.environ, "SDL_VIDEO_DRIVER": "offscreen"},
            )
            direct = subprocess.check_output(
                ["convert", f"{baseline}-front.bmp", "-depth", "8", "rgb:-"],
                timeout=10,
            )
            panel_counts = counts(front)
            assert panel_counts == counts(direct), (mode, panel_counts, counts(direct))
            assert front == direct, (
                f"{mode}: presented image differs from direct reference"
            )
            if mode == "normal":
                original = front
                assert all(g > 300 and r == 0 for g, r in panel_counts), panel_counts
                assert len(set(zip(resized[::3], resized[1::3], resized[2::3]))) > 16
            else:
                assert all(panel_counts[i][1] > 300 for i in (0, 1, 2, 3, 6, 7)), (
                    panel_counts
                )
    print(
        "Native presentation pixel-matched direct: 8 green panels, 6 red in the negative control, reversed order identical."
    )


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
