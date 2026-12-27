import unittest

from compare import quick_rows, report


class Report(unittest.TestCase):
    def test_quick_keeps_census_and_small_images(self):
        rows = [["linux", "workloads/a", "bytes", 100, "hash"],
                ["sim65", "probes/b", "rejected", "size"],
                ["linux", "workloads/a", "operations", 42],
                ["linux", "examples/hello", "bytes", 100, "hash"]]
        self.assertEqual(quick_rows(rows), rows[2:])

    def test_identity_needs_matching_contents(self):
        old = [["linux", case, "bytes", 100, "old"] for case in "abcd"]
        new = [old[0], ["linux", "b", "bytes", 100, "new"],
               ["linux", "c", "bytes", 101, "new"], ["linux", "d", "bytes", 99, "new"]]
        text = "\n".join(report(old, new))
        self.assertIn("1 of 4 images identical", text)
        self.assertIn("1 smaller, 1 larger, 1 changed at the same size", text)
        self.assertIn("different bytes", text)

    def test_changes_from_zero_and_gaps(self):
        old = [["ir", "a", "optimized", 0], ["ir", "b", "optimized", 1],
               ["ir", "c", "copies", 0]]
        new = [["ir", "a", "optimized", 1], ["ir", "b", "optimized", 0],
               ["ir", "c", "copies", 1]]
        text = "\n".join(report(old, new))
        self.assertIn("**Gained** a", text)
        self.assertIn("**Lost** b", text)
        self.assertIn("0 | 1 | +1 |", text)

    def test_rejected_images_and_changed_output(self):
        old = [["sim65", "a", "bytes", 10, "digest"], ["sim65", "b", "rejected", "size"],
               ["linux", "c", "output", "41"]]
        new = [["sim65", "a", "rejected", "size"], old[1], ["linux", "c", "output", "42"]]
        errors = []
        text = "\n".join(report(old, new, errors=errors))
        self.assertEqual(len(errors), 2)
        self.assertIn("1 rejected by both", text)
        self.assertIn("**Newly rejected** sim65 / a", text)
        self.assertIn("**Output changed** linux / c", text)

    def test_missing_and_duplicate_measurements(self):
        rows = [["wasm", "a", "bytes", 10, "digest"]]
        for other in [[], rows * 2]:
            with self.assertRaises(ValueError):
                list(report(rows, other))

    def test_summary_keeps_both_extremes(self):
        old = [["linux", str(n), "bytes", 10, "old"] for n in range(15)]
        new = [["linux", str(n), "bytes", n + 3, "new"] for n in range(15)]
        text = "\n".join(report(old, new))
        self.assertIn("-7 (", text)
        self.assertIn("+7 (", text)
        self.assertIn("5 more changes", text)
        self.assertNotIn("more changes", "\n".join(report(old, new, True)))
