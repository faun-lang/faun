"""Tests of how compare.py reads measures; `just compare` tests the measuring."""

import unittest
from pathlib import Path

from compare import MOS, WASM, X86, Program, programs, ratio, report, wrong


def cell(speed=100, image="a", output="o", **more):
    return {"speed": speed, "image": image, "output": output} | more


class Compare(unittest.TestCase):
    def test_reads_every_program(self):
        found = {program.name: program for program in programs()}
        self.assertGreater(len(found), 100)
        self.assertEqual(
            found["count-fold"].sizes, {X86: 100_000, WASM: 30_000, MOS: 200}
        )
        self.assertFalse(found["count-fold"].reads)
        self.assertTrue(found["gzip"].reads)

    def test_ignores_noise_and_only_noise(self):
        self.assertEqual(ratio(X86, "speed", {"speed": 10**7}, {"speed": 10**7 + 9}), 1)
        self.assertEqual(ratio(WASM, "speed", {"speed": 100}, {"speed": 101}), 1.01)
        self.assertEqual(ratio(MOS, "memory", {"memory": 200}, {"memory": 300}), 1)
        self.assertEqual(ratio(MOS, "memory", {"memory": 200}, {"memory": 400}), 2)
        self.assertIsNone(ratio(X86, "speed", {"speed": None}, {"speed": 5}))

    def test_an_identical_image_has_not_changed(self):
        self.assertEqual(ratio(WASM, "speed", cell(100), cell(300)), 1)
        self.assertEqual(ratio(WASM, "speed", cell(100), cell(300, "b")), 3)

    def test_finds_broken_programs(self):
        self.assertIsNone(wrong(cell(), cell(image="b")))
        self.assertIn("prints other", wrong(cell(), cell(output="p")))
        self.assertEqual(wrong(cell(), {"failed": "exit 1"}), "exit 1")
        self.assertEqual(wrong(cell(), {"size": 70_000}), "too large")
        self.assertIsNone(wrong({"size": 70_000}, cell()))

    def test_reports_changes_spreads_and_failures(self):
        def probe(name):
            return Program("probes", Path(f"{name}.fn"), {WASM: 1}, False)

        lines, broken = report(
            {
                (probe("count-fold"), WASM): (cell(100), cell(50, "b")),
                (probe("count-filter"), WASM): (cell(100), cell(200, "b")),
                (probe("digits"), WASM): (cell(), {"failed": "exit 134"}),
            }
        )
        text = "\n".join(lines)
        self.assertEqual(broken, 1)
        for said in (
            "-50.0%  count-fold on wasm32-wasi, speed",
            "+100.0%  count-filter on wasm32-wasi, speed",
            "4.00x  count on wasm32-wasi: filter to fold",
            "digits on wasm32-wasi: exit 134",
            "0 of 2 images identical, 1 programs broken",
        ):
            self.assertIn(said, text)


if __name__ == "__main__":
    unittest.main()
