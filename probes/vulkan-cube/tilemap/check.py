"""Check tile centers against the Faun scene and compare both texture layouts."""

from pathlib import Path
import struct
import sys


def bmp_pixel(image, x, y):
    if image[:2] != b"BM":
        raise SystemExit("expected a BMP")
    offset, width, height, bits = (
        struct.unpack_from(fmt, image, at)[0]
        for fmt, at in (("<I", 10), ("<i", 18), ("<i", 22), ("<H", 28))
    )
    if width != 600 or abs(height) != 400 or bits not in (24, 32):
        raise SystemExit("unexpected capture layout")
    stride = (width * (bits // 8) + 3) & ~3
    row = height - 1 - y if height > 0 else y
    at = offset + row * stride + x * (bits // 8)
    return image[at : at + 3][::-1]


def validate(prefix, other, packet):
    if packet[:4] != b"NGM1" or len(packet) != 7172:
        raise SystemExit("expected the Faun scene packet")
    materials, pages = packet[4:6148], packet[6148:]
    images = []
    pages_checked = set()
    for name, cx, cy, layer in (
        ("initial", 400, 375, 0),
        ("scrolled", 528, 439, 0),
        ("survey", 528, 439, 1),
    ):
        image = Path(f"{prefix}-{name}.bmp").read_bytes()
        assert image == Path(f"{other}-{name}.bmp").read_bytes(), (
            f"{name}: texture layouts differ"
        )
        images.append(image)
        visible = set()
        sampled = 0
        for y in range((cy // 25) * 25 + 14 - cy, 400, 25):
            for x in range((cx // 25) * 25 + 14 - cx, 600, 25):
                if x < 0 or y < 0:
                    continue
                world_x, world_y = (cx + x) // 25, (cy + y) // 25
                page = materials[layer * 3072 + world_y * 64 + world_x]
                visible.add(page)
                at = page * 256 + (4 * 8 + 4) * 4
                assert bmp_pixel(image, x, y) == pages[at : at + 3], (name, x, y, page)
                sampled += 1
        pages_checked.update(visible)
        print(f"{name}: {sampled} matching tile samples across {len(visible)} pages")
    assert pages_checked == {0, 1, 2, 3}, "not all pages tested"
    assert images[0] != images[1], "scrolling did not change the image"
    assert images[1] != images[2], "switching layers did not change the image"


if __name__ == "__main__":
    validate(sys.argv[1], sys.argv[2], Path(sys.argv[3]).read_bytes())
