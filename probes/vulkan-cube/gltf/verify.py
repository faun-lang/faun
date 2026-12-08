"""Verify the pinned Khronos Texture Settings Test scene on software Vulkan."""

import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DIGEST = "44013a0602cbbdcaf703905ed47cc6b6fb49f067d7de0e1a0a568a5bbfa9d769"


def variant(source, mode):
    size = struct.unpack_from("<I", source, 12)[0]
    scene = json.loads(source[20 : 20 + size])
    if mode == "reverse":
        scene["nodes"][0]["children"].reverse()
    elif mode == "overfull":
        for i in range(7):
            original = scene["materials"][0]
            material_id = len(scene["materials"])
            scene["materials"].append(
                {
                    **original,
                    "pbrMetallicRoughness": {
                        **original["pbrMetallicRoughness"],
                        "baseColorFactor": [1, (i + 1) / 8, 1, 1],
                    },
                }
            )
            primitive = {**scene["meshes"][0]["primitives"][0], "material": material_id}
            mesh_id = len(scene["meshes"])
            scene["meshes"].append({"primitives": [primitive]})
            scene["nodes"][0]["children"].append(len(scene["nodes"]))
            scene["nodes"].append(
                {"mesh": mesh_id, "translation": [i * 0.03, -0.02 * (i + 1), 0]}
            )
    else:
        for material in scene["materials"]:
            if "doubleSided" in material:
                material["doubleSided"] = not material["doubleSided"]
        for sampler in scene["samplers"]:
            sampler["wrapS"] = sampler["wrapT"] = 10497
    payload = json.dumps(scene, separators=(",", ":")).encode()
    payload += b" " * (-len(payload) % 4)
    binary = source[20 + size :]
    return (
        struct.pack(
            "<4sIIII",
            b"glTF",
            2,
            20 + len(payload) + len(binary),
            len(payload),
            0x4E4F534A,
        )
        + payload
        + binary
    )


def colors(image):
    offset = struct.unpack_from("<I", image, 10)[0]
    width, height = struct.unpack_from("<ii", image, 18)
    size = struct.unpack_from("<H", image, 28)[0] // 8
    assert (width, abs(height)) == (800, 720)
    assert size in (3, 4)
    stride = (width * size + 3) & ~3
    counts = []
    for top in (130, 196, 264, 330, 397, 463, 530, 597):
        green = red = 0
        for y in range(top + 4, top + 54):
            row = height - 1 - y if height > 0 else y
            for x in range(405, 453):
                at = offset + row * stride + x * size
                b, g, r = image[at : at + 3]
                green += g > 120 and r * 2 < g and b * 2 < g
                red += r > 120 and g * 2 < r and b * 2 < r
        counts.append((green, red))
    return counts


def verify(path):
    source = path.read_bytes()
    if hashlib.sha256(source).hexdigest() != DIGEST:
        raise SystemExit("expected the pinned Texture Settings Test GLB")
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        for name, data in (
            ("normal", source),
            ("wrong", variant(source, "wrong")),
            ("reverse", variant(source, "reverse")),
        ):
            asset = directory / (name + ".glb")
            asset.write_bytes(data)
            subprocess.run([ROOT / "run.sh", asset, directory / name], check=True)
        front = (directory / "normal-front.bmp").read_bytes()
        orbit = (directory / "normal-orbit.bmp").read_bytes()
        wrong = (directory / "wrong-front.bmp").read_bytes()
        reverse = (directory / "reverse-front.bmp").read_bytes()
        assert front != orbit, "camera did not orbit"
        assert front == reverse, "depth depends on draw order"
        normal = colors(front)
        altered = colors(wrong)
        assert all(green > 300 and red == 0 for green, red in normal), normal
        assert all(altered[i][1] > 300 for i in (0, 1, 2, 3, 6, 7)), altered
        print(
            "8 green test panels; 6 turn red under wrong wrap/culling; reversed draw order matches"
        )

        gpu = subprocess.run(
            [ROOT / "run.sh", directory / "normal.glb", directory / "gpu", "gpu"],
            check=True,
            text=True,
            capture_output=True,
        )
        print(gpu.stdout, end="")
        for view in ("front", "orbit", "zoom"):
            assert (directory / f"normal-{view}.bmp").read_bytes() == (
                directory / f"gpu-{view}.bmp"
            ).read_bytes(), view
        assert "zoom.bmp: 9/10 commands visible" in gpu.stdout, gpu.stdout
        assert "zoom: 2 SDL indexed draw calls" in gpu.stdout, gpu.stdout

        overfull = directory / "overfull.glb"
        overfull.write_bytes(variant(source, "overfull"))
        subprocess.run(
            [ROOT / "run.sh", overfull, directory / "overfull-direct"], check=True
        )
        paged = subprocess.run(
            [ROOT / "run.sh", overfull, directory / "overfull-gpu", "gpu"],
            text=True,
            capture_output=True,
            check=True,
        )
        print(paged.stdout, end="")
        assert "front: 3 SDL indexed draw calls" in paged.stdout, paged.stdout
        for view in ("front", "orbit", "zoom"):
            assert (directory / f"overfull-direct-{view}.bmp").read_bytes() == (
                directory / f"overfull-gpu-{view}.bmp"
            ).read_bytes(), view
        print(
            "both material budgets match direct at three views; crossing 16 adds a table/raster group"
        )


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
