"""Check the grid example's final image against the expected culled cells."""

import struct
import sys
from pathlib import Path

image = Path(sys.argv[1]).read_bytes()
if image[:2] != b"BM":
    raise SystemExit("expected a BMP")
offset, width, height, bits = [
    struct.unpack_from(fmt, image, index)[0]
    for fmt, index in (("<I", 10), ("<i", 18), ("<i", 22), ("<H", 28))
]
if width != 640 or abs(height) != 480 or bits not in (24, 32):
    raise SystemExit("unexpected dimensions or pixel layout")

stride = (width * (bits // 8) + 3) & ~3


def color(x, y):
    row = height - 1 - y if height > 0 else y
    pixel = offset + row * stride + x * (bits // 8)
    return image[pixel : pixel + 3]


background = color(0, 0)
actual = {
    i for i in range(64) if color(96 + 64 * (i % 8), 408 - 48 * (i // 8)) != background
}
pair = sys.argv[2:] == ["pair"]
expected = {i for i in range(53) if pair or ((i * 5 + 159) & 7) < 4}
if actual != expected:
    raise SystemExit(
        f"missing {sorted(expected - actual)}; extra {sorted(actual - expected)}"
    )
print(f"All 64 cells checked; {len(actual)} visible after GPU culling")
