"""Decision boundaries of the ratchet. Run with python3 -B test_ratchet.py."""

import hashlib
import importlib.util
import math
import os
from pathlib import Path
import struct
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

import ratchet
from cycles import Estimate, divide_width, estimate, from_profile
from ratchet import (
    LOG,
    MOS,
    PROBE,
    SERIES,
    WASM,
    X86,
    again_size,
    decide,
    families,
    family_rows,
    idea_of,
    log_row,
    noted,
    parser,
    probes,
    ratio,
    score,
    same_compiler,
    same_work,
    slower,
    standings,
    table,
)


def cell(
    speed=1000,
    memory=100,
    size=5000,
    image="one",
    status="ok",
    compile=None,
):
    return dict(
        status=status,
        speed=speed,
        memory=memory,
        size=size,
        size_sha256=image,
        compile=compile,
    )


def suite(candidates, incumbents=None, target=WASM):
    """Cells of one target, a workload for each candidate."""
    incumbents = incumbents or [cell() for _ in candidates]
    return {
        (target, f"program-{at}"): {"incumbent": old, "candidate": new}
        for at, (old, new) in enumerate(zip(incumbents, candidates, strict=True))
    }


def verdict(cells, **guards):
    return decide(score(cells), **guards)[0]


def flagged(cells, **guards):
    return decide(score(cells), **guards)[1]


def measured(speed, estimate, image="measured"):
    result = cell(speed=speed, image=image)
    if estimate is not None:
        result["estimated_cycles"] = estimate
    return result


class BulkMemory(unittest.TestCase):
    @unittest.skipUnless(
        shutil.which("valgrind") and shutil.which("cc"), "needs Callgrind and cc"
    )
    def test_rep_replaces_iteration_costs_but_keeps_the_short_loop(self):
        assembly = """
.global _start
.text
_start:
    lea source(%rip), %rsi
    lea destination(%rip), %rdi
    mov $4096, %ecx
    rep movsb
    mov $2, %edx
again:
    movzbl (%rsi), %eax
    dec %edx
    jnz again
    mov $3, %ecx
    rep stosw
    xor %ecx, %ecx
    rep stosb
    mov $60, %eax
    xor %edi, %edi
    syscall
.bss
.balign 64
source: .skip 4096
destination: .skip 4160
"""
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory, "copy.s")
            image = Path(directory, "copy")
            source.write_text(assembly)
            subprocess.run(
                [
                    "prlimit",
                    "--as=2147483648",
                    "--",
                    "cc",
                    "-nostdlib",
                    "-static",
                    source,
                    "-o",
                    image,
                ],
                check=True,
                timeout=20,
            )
            actual = estimate(
                shutil.which("valgrind"),
                image,
                [],
                None,
                hashlib.sha256(b"").hexdigest(),
                20,
            )
        # Twelve ordinary instructions, two loads, one taken branch and one misprediction.
        # The 130 cold cache lines still count, as do the three rep starts.
        self.assertEqual(
            actual.estimated_cycles, 12 + 2 + 1 + 15 + 130 * 110 + 3 * 40 + 65
        )
        self.assertEqual(actual.rep_bytes, 4102)
        self.assertEqual(actual.last_level_misses, 130)
        self.assertGreater(actual.branch_mispredicts, 1)

    @unittest.skipUnless(
        importlib.util.find_spec("wasmtime") and shutil.which("wasm-tools"),
        "needs the eval shell",
    )
    def test_bulk_fuel_counts_copy_and_fill_beside_the_short_loop(self):
        from wasmtime import wat2wasm

        wat = """
(module
  (memory (export "memory") 1)
  (data (i32.const 0) "\\2a")
  (func (export "_start") (local i32)
    i32.const 8192
    i32.const 0
    i32.const 4097
    memory.copy
    i32.const 16384
    i32.const 19
    i32.const 17
    memory.fill
    i32.const 2
    local.set 0
    loop
      local.get 0
      i64.const 0
      i64.store
      local.get 0
      i32.const 1
      i32.sub
      local.tee 0
      br_if 0
    end
    i32.const 8192
    i32.load8_u
    i32.const 42
    i32.ne
    if unreachable end
    i32.const 16400
    i32.load8_u
    i32.const 19
    i32.ne
    if unreachable end))
"""
        with tempfile.TemporaryDirectory() as directory:
            image = Path(directory, "copy.wasm")
            image.write_bytes(wat2wasm(wat))
            out = image.with_suffix(".out")
            with mock.patch.dict(os.environ, RATCHET_TOOLS=directory):
                raw = ratchet.run(WASM, image, [], None, out)
                measured = ratchet.run(WASM, image, [], None, out, bulk=True)
        self.assertEqual(measured["status"], "ok")
        self.assertEqual(measured["bulk_bytes"], 4114)
        self.assertEqual(measured["speed"], raw["speed"])
        self.assertEqual(measured["adjusted_fuel"], raw["speed"] + 515)


class Ratchet(unittest.TestCase):
    def test_cycle_estimate_uses_exclusive_instruction_counts(self):
        code = bytes.fromhex("48 f7 f1 66 f7 f9 90")
        image = bytearray(120)
        image[:6] = b"\x7fELF\x02\x01"
        struct.pack_into("<QQ", image, 24, 120, 64)
        struct.pack_into("<HH", image, 54, 56, 1)
        struct.pack_into("<IIQQQQ", image, 64, 1, 5, 0, 0, 0, len(image) + len(code))
        profile = """
positions: instr line
events: Ir Dr Dw I1mr D1mr D1mw ILmr DLmr DLmw Bc Bcm Bi Bim
0x4000078 0 2
calls=1 0x400007b 0
0x4000078 0 4
0x400007b 0 3
jcnd=1/3 0x400007b 0
0x400007b 0
jump=2 0x400007e 0
0x400007d 0
0x400007e 0 1
totals: 6 4 5 1 2 3 1 1 0 3 2
"""
        expected = 6 + 9 + 60 + 200 + 3 + 30 + 2 * 31 + 3 * 11
        self.assertEqual(
            from_profile(image + code, profile.splitlines()),
            Estimate(expected, 0, 2, 2),
        )

    def test_divide_width_uses_the_opcode_and_operand_prefixes(self):
        for encoded, width in {
            "f6 f9": 8,
            "66 f7 f1": 16,
            "41 f7 31": 32,
            "66 49 f7 f9": 64,
            "f7 e1": None,
            "b8 48 f7 f9 00": None,
            "f2 0f 5e c1": None,
        }.items():
            with self.subTest(encoded=encoded):
                self.assertEqual(divide_width(bytes.fromhex(encoded)), width)

    def test_the_same_measures_are_no_change(self):
        self.assertEqual(verdict(suite([cell(), cell()])), "no change")

    def test_cycles_default_to_the_suite(self):
        self.assertEqual(parser().parse_args(["eval"]).cycles, "suite")

    def test_instruction_drop_with_more_rep_work_is_noted(self):
        old = measured(1000, 2000) | {"rep_bytes": 0}
        new = measured(800, 1600, "after") | {"rep_bytes": 800}
        scored = score(suite([new], [old], X86))
        self.assertAlmostEqual(scored["score"], 0.8 ** (1 / 3))
        self.assertIn("most of the drop", noted(scored)[0])
        new["rep_bytes"] = 799
        self.assertEqual(noted(score(suite([new], [old], X86))), [])

    def test_bulk_fuel_changes_the_verdict_beside_the_raw_score(self):
        old = cell() | {"bulk_bytes": 0}
        new = cell(speed=800, image="bulk") | {
            "bulk_bytes": 2560,
            "adjusted_fuel": 1120,
        }
        scored = score(suite([new], [old]))
        self.assertAlmostEqual(scored["score"], 0.8 ** (1 / 3))
        self.assertEqual(
            decide(scored), ("worse", ["wasm32-wasi program-0 speed is 12.0% worse"])
        )
        self.assertIn("adjusted fuel 1000 to 1120", noted(scored)[0])
        self.assertEqual(verdict(suite([old], [new])), "better")

    def test_a_bulk_spelling_moves_its_familys_verdict(self):
        old = cell() | {"bulk_bytes": 0}
        new = cell(speed=800, image="bulk") | {
            "bulk_bytes": 2560,
            "adjusted_fuel": 1120,
        }
        cells = {
            (WASM, "probe-copy-bulk"): {"incumbent": old, "candidate": new},
            (WASM, "probe-copy-loop"): {"incumbent": old, "candidate": old},
        }
        scored = score(cells)
        self.assertEqual(scored["spread"]["speed"], 1.25)
        self.assertGreater(scored["verdict_loss"], math.log(1.12) / 6)
        self.assertEqual(decide(scored)[0], "worse")

    def test_a_newly_running_bulk_cell_has_no_fuel_comparison(self):
        old = {"status": "at 100: wrong output", "size": None}
        new = cell() | {"bulk_bytes": 8, "adjusted_fuel": 1001}
        scored = score(suite([new], [old]))
        self.assertEqual(scored["bulk_notes"], [])
        self.assertEqual(decide(scored)[0], "better")

    def test_opposing_speed_measures_dispute_both_directions(self):
        old = measured(1000, 2000, "before")
        for speed, estimate in [(1120, 800), (900, 2400)]:
            with self.subTest(speed=speed, estimate=estimate):
                cells = suite([measured(speed, estimate)], [old], X86)
                scored = score(cells)
                self.assertEqual(decide(scored), ("no change", []))
                self.assertEqual((scored["better"], scored["worse"]), (0, 0))
                self.assertEqual(scored["changed"], [])
                self.assertAlmostEqual(scored["score"], (speed / 1000) ** (1 / 3))
                (disputed,) = scored["disputed"]
                self.assertEqual((disputed["old"], disputed["new"]), (1000, speed))
                self.assertEqual(
                    disputed["estimated_cycles"],
                    {"old": 2000, "new": estimate, "ratio": estimate / 2000},
                )

    def test_agreement_missing_estimates_and_cycle_noise_keep_instruction_verdict(self):
        old = measured(1000, 2000, "before")
        for estimate in (2200, None, 1998):
            with self.subTest(estimate=estimate):
                scored = score(suite([measured(1120, estimate)], [old], X86))
                result, flags = decide(scored)
                self.assertEqual(result, "worse")
                self.assertEqual(scored["disputed"], [])
                self.assertEqual(scored["worse"], 1)
                self.assertEqual(len(flags), 1)
                if estimate is not None:
                    self.assertIn("estimated cycles", flags[0])

    def test_cycles_alone_are_noted_and_averaged_over_measured_pairs(self):
        old = measured(1_000_000, 2000, "before")
        cells = suite(
            [measured(1_000_005, 1000), measured(1_000_000, 1600), cell()],
            [old, old, cell()],
            X86,
        )
        for sides in cells.values():
            sides["c"] = cell()
        scored = score(cells)
        self.assertEqual(decide(scored), ("no change", []))
        self.assertEqual(scored["disputed"], [])
        self.assertEqual(
            noted(scored),
            [
                f"{X86} program-0 speed instructions +0.00% (estimated cycles -50.00%)",
                f"{X86} program-1 speed instructions +0.00% (estimated cycles -20.00%)",
            ],
        )
        self.assertAlmostEqual(scored["estimated_cycles"], math.sqrt(0.5 * 0.8))
        self.assertIn("-36.75%", table(cells, scored))

    def test_a_disputed_spelling_does_not_move_its_family_in_the_verdict(self):
        old = measured(1000, 2000, "before")
        cells = {
            (X86, "probe-walk-fold"): {
                "incumbent": old,
                "candidate": measured(1500, 800),
            },
            (X86, "probe-walk-loop"): {"incumbent": old, "candidate": old},
        }
        scored = score(cells)
        self.assertEqual(scored["spread"]["speed"], 1.5)
        self.assertGreater(scored["score"], 1)
        self.assertEqual(decide(scored), ("no change", []))
        self.assertEqual(len(scored["disputed"]), 1)

    def test_a_gain_with_no_loss_is_better(self):
        smaller = cell(size=4900, image="two")
        self.assertEqual(verdict(suite([smaller, cell()])), "better")

    def test_a_gain_however_small_is_better(self):
        smaller = cell(size=4999, image="two")
        self.assertEqual(verdict(suite([smaller, cell()])), "better")

    def test_compiling_is_one_group_whatever_the_target(self):
        cells = suite([cell(compile=1000)], [cell(compile=1000)], X86)
        cells |= suite([cell(compile=500)], [cell(compile=1000)], MOS)
        scored = score(cells)
        self.assertIn("all compile", scored["groups"])
        self.assertNotIn("x86_64-linux compile", scored["groups"])
        self.assertAlmostEqual(scored["groups"]["all compile"], 0.5**0.5)

    def test_compile_counts_within_their_jitter_are_the_same(self):
        self.assertEqual(
            ratio(X86, "compile", cell(compile=1000), cell(compile=1019)), 1.0
        )
        self.assertGreater(
            ratio(MOS, "compile", cell(compile=1000), cell(compile=1021)), 1.0
        )

    def test_compiling_may_cost_a_quarter_more_before_it_is_flagged(self):
        quicker = cell(speed=100, memory=10, image="quick", compile=1000)
        heavier = cell(compile=1240)
        same = [cell(compile=1000), cell(compile=1000)]
        self.assertEqual(flagged(suite([quicker, heavier], same)), [])
        heaviest = cell(compile=1260)
        cells = suite([quicker, heaviest], same)
        self.assertEqual(
            flagged(cells), ["wasm32-wasi program-1 compile is 26.0% worse"]
        )
        self.assertEqual(verdict(cells), "better")

    def test_a_gain_and_a_loss_are_weighed_in_the_score(self):
        quicker = cell(speed=850, image="quick")
        larger = cell(size=5200, image="large")
        self.assertEqual(verdict(suite([quicker, larger])), "better")
        much_larger = cell(size=5900, image="large")
        self.assertEqual(verdict(suite([quicker, much_larger])), "worse")

    def test_a_cell_more_than_a_tenth_worse_is_flagged_whatever_the_gain(self):
        quicker = cell(speed=100, memory=10, image="quick")
        slower_ = cell(speed=1101, image="slow")
        cells = suite([quicker, quicker, slower_])
        self.assertEqual(verdict(cells), "better")
        self.assertEqual(flagged(cells), ["wasm32-wasi program-2 speed is 10.1% worse"])
        within = cell(speed=1099, image="slow")
        self.assertEqual(flagged(suite([quicker, quicker, within])), [])

    def test_a_little_more_memory_is_not_past_the_tenth(self):
        quicker = cell(speed=100, image="quick")
        pages = cell(memory=116, image="pages")
        self.assertEqual(flagged(suite([quicker, pages], target=X86)), [])
        more = cell(memory=117, image="pages")
        self.assertTrue(flagged(suite([quicker, more], target=X86)))

    def test_a_memory_past_the_guard_where_the_heaps_arena_falls_is_noted(self):
        # x86-64 collatz under octagons: a fourth 512 KiB arena at 20,000,
        # and less than the incumbent at 15,000.
        quicker = cell(speed=100, image="quick")
        arena = cell(memory=488, image="arena")
        cells = suite([quicker, arena], [cell(), cell(memory=376)], X86)
        self.assertTrue(flagged(cells))
        key = X86, "program-1"
        cells[key]["again"] = {"size": 15000, "incumbent": 336, "candidate": 308}
        scored = score(cells)
        self.assertEqual(decide(scored), ("better", []))
        self.assertEqual(
            noted(scored),
            ["x86_64-linux program-1 memory is 29.8% worse but -8.3% at size 15000"],
        )
        # The memory still counts in the score as measured.
        self.assertGreater(scored["loss"], 0)

    def test_a_memory_past_the_guard_at_both_sizes_is_flagged(self):
        quicker = cell(speed=100, image="quick")
        more = cell(memory=488, image="more")
        cells = suite([quicker, more], [cell(), cell(memory=376)], X86)
        key = X86, "program-1"
        cells[key]["again"] = {"size": 15000, "incumbent": 290, "candidate": 336}
        self.assertTrue(flagged(cells))
        self.assertEqual(noted(score(cells)), [])
        # Within its slack there, it is not past the guard there.
        cells[key]["again"] |= {"incumbent": 40, "candidate": 50}
        self.assertEqual(flagged(cells), [])
        # Not running at the second size, it is past it.
        cells[key]["again"] |= {"candidate": None}
        self.assertTrue(flagged(cells))
        # And a 6502 memory past the guard at every size, as the sort's first
        # arena is, is flagged.
        sort = suite(
            [quicker, cell(memory=1502, image="arena")],
            [cell(), cell(memory=804)],
            MOS,
        )
        sort[MOS, "program-1"]["again"] = {
            "size": 18,
            "incumbent": 750,
            "candidate": 1450,
        }
        self.assertTrue(flagged(sort))

    def test_only_a_memory_is_measured_again(self):
        quicker = cell(speed=100, image="quick")
        slow = cell(speed=1200, image="slow")
        cells = suite([quicker, slow], target=X86)
        cells[X86, "program-1"]["again"] = {
            "size": 1,
            "incumbent": 100,
            "candidate": 100,
        }
        self.assertTrue(flagged(cells))

    def test_memory_is_measured_again_at_three_quarters_of_its_size(self):
        workload = ratchet.Workload("p", Path(), "argument", {X86: 20000, MOS: 1})
        self.assertEqual(again_size(workload, X86), 15000)
        self.assertEqual(again_size(workload, MOS), 1)

    def test_a_program_that_stops_running_is_broken(self):
        broken = cell(speed=None, memory=None, status="wrong output")
        quicker = cell(speed=10, image="quick")
        scored = score(suite([quicker, broken]))
        self.assertEqual(len(scored["broken"]), 2)
        self.assertEqual(decide(scored)[0], "broken")

    def test_a_program_that_starts_running_is_a_gain(self):
        absent = cell(speed=None, memory=None, size=70000, status="too large")
        fits = cell(size=60000, image="fits")
        cells = suite([fits], [absent], MOS)
        self.assertEqual(ratio(MOS, "speed", absent, fits), 0.5)
        self.assertEqual(ratio(MOS, "size", absent, fits), 60000 / 70000)
        self.assertEqual(verdict(cells), "better")

    def test_a_program_too_large_on_both_sides_counts_by_its_size(self):
        before = cell(speed=None, memory=None, size=70000, status="too large")
        after = cell(speed=None, memory=None, size=69000, status="too large")
        self.assertEqual(verdict(suite([after], [before], MOS)), "better")

    def test_an_unchanged_image_earns_nothing_from_a_noisy_count(self):
        self.assertEqual(ratio(X86, "memory", cell(), cell(memory=50)), 1.0)
        self.assertEqual(ratio(X86, "speed", cell(), cell(speed=900)), 1.0)

    def test_x86_instructions_within_their_jitter_are_the_same(self):
        old = cell(speed=100_000_000)
        new = cell(speed=100_000_900, image="two")
        self.assertEqual(ratio(X86, "speed", old, new), 1.0)
        self.assertEqual(ratio(WASM, "speed", old, new), 1.000009)
        beyond = cell(speed=100_001_100, memory=104, image="two")
        self.assertGreater(ratio(X86, "speed", old, beyond), 1.0)
        self.assertEqual(ratio(X86, "memory", old, beyond), 1.04)

    def test_each_targets_metric_weighs_the_same_however_many_programs(self):
        one = score(suite([cell(speed=500, image="b")]))
        four = score(suite([cell(speed=500, image="b") for _ in range(4)]))
        self.assertAlmostEqual(one["score"], four["score"])
        self.assertAlmostEqual(one["score"], 0.5 ** (1 / 3))

    def test_a_loss_alone_is_worse(self):
        larger = suite([cell(size=5001, image="large")])
        self.assertEqual(verdict(larger), "worse")

    def test_a_longer_time_needs_a_changed_image_and_the_band_twice(self):
        def timed(quickest, median=None, image="new"):
            median = median or quickest
            return dict(
                time=quickest * 1e6, time_median=median * 1e6, size_sha256=image
            )

        old = timed(100, image="old")
        self.assertTrue(slower(old, timed(111)))
        self.assertFalse(slower(old, timed(109)))
        self.assertFalse(slower(old, timed(111, image="old")))
        self.assertFalse(slower(timed(1, image="old"), timed(1.2)))
        self.assertTrue(slower(timed(1, image="old"), timed(1.3)))
        # One lucky run of the incumbent's, or one burst in the candidate's.
        self.assertFalse(slower(timed(100, 150, image="old"), timed(150)))
        self.assertFalse(slower(old, timed(100, 150)))

    def test_a_longer_time_doing_the_same_work_is_noted_not_flagged(self):
        # x86-64 checksum under octagons: as many instructions, its loop's
        # head across a cache line.
        def ran(instructions, branches=50_000_000, memory=9512, image="new"):
            return dict(
                speed=instructions,
                branches=branches,
                memory=memory,
                size_sha256=image,
                time=4.8e6,
                time_median=4.9e6,
            )

        old = ran(94_065_692, image="old") | {"time": 3.9e6, "time_median": 4e6}
        self.assertTrue(slower(old, ran(94_064_748)))
        self.assertTrue(same_work(old, ran(94_064_748, 50_040_000)))
        self.assertFalse(same_work(old, ran(93_900_000)))
        self.assertFalse(same_work(old, ran(94_064_748, 49_900_000)))
        self.assertFalse(same_work(old, ran(94_064_748, memory=9516)))
        self.assertFalse(same_work(old, ran(94_064_748, branches=None)))
        steady = [
            {
                "target": X86,
                "workload": "checksum",
                "metric": "time",
                "ratio": 1.197,
            }
        ]
        scored = score(suite([cell()]))
        self.assertEqual(
            decide(scored, slowed=steady),
            ("no change", ["x86_64-linux checksum time runs 19.7% longer"]),
        )
        self.assertEqual(decide(scored), ("no change", []))
        self.assertEqual(
            noted(scored, steady),
            [
                "x86_64-linux checksum time runs 19.7% longer with as many"
                " instructions and branches and the same memory"
            ],
        )

    def test_both_compilers_build_x86_64_at_one_named_level(self):
        self.assertEqual(
            ratchet.faun_command("faun", X86),
            ["faun", "build", "--target=x86_64-linux", "--level=x86-64-v3"],
        )
        self.assertEqual(
            ratchet.faun_command("faun", WASM),
            ["faun", "build", "--target=wasm32-wasi"],
        )

    def test_x86_64_twins_build_at_faun_level_without_contraction(self):
        workload = SimpleNamespace(libraries=[])
        command, _ = ratchet.c_command(X86, workload, Path("main.c"), Path("main"))
        self.assertIn("-march=x86-64-v3", command)
        self.assertIn("-ffp-contract=off", command)

    def test_the_incumbent_is_the_trunk_unless_named(self):
        self.assertFalse(hasattr(ratchet, "incumbent_of"))
        self.assertIsNone(parser().parse_args(["eval"]).incumbent)

    def test_a_log_row_names_no_commit(self):
        summary = dict(
            verdict="better",
            flagged=["x86_64-linux md5 compile is 33.5% worse"],
            score=0.99994,
            worst=1.335,
            report="/r/20261118T020022Z-eval-dafe2bad-vs-be5235d3.json",
            speed=1.0,
            memory=1.0,
            size=0.99988,
            compile=1.0,
        )
        summary["caveats"] = ["uncommitted changes in the candidate"]
        row = log_row(summary, "an idea").split("\t")
        header = (ratchet.REPO / "eval/ratchet/log.tsv").read_text().splitlines()[0]
        self.assertEqual(tuple(header.split("\t")), LOG)
        self.assertNotIn("commit", LOG)
        self.assertEqual(len(row), len(LOG))
        fields = dict(zip(LOG, row))
        self.assertEqual(fields["idea"], "an idea")
        self.assertEqual(fields["size"], "0.99988")
        self.assertEqual(
            fields["verdict"],
            "better: flagged: x86_64-linux md5 compile is 33.5% worse; "
            "caveats: uncommitted changes in the candidate",
        )
        self.assertEqual(fields["report"], Path(summary["report"]).name)
        summary |= {"flagged": [], "caveats": []}
        plain = dict(zip(LOG, log_row(summary, "x").split("\t")))
        self.assertEqual(plain["verdict"], "better")
        summary |= {"noted": ["one", "two"], "verdict": "worse"}
        noting = dict(zip(LOG, log_row(summary, "x").split("\t")))
        self.assertEqual(noting["verdict"], "worse: noted: one; two")
        summary["disputed"] = ["probe speed instructions +12% (estimated cycles -50%)"]
        disputed = dict(zip(LOG, log_row(summary, "x").split("\t")))
        self.assertEqual(
            disputed["verdict"],
            "worse: disputed: probe speed instructions +12% (estimated cycles -50%); "
            "noted: one; two",
        )

    def test_a_row_records_the_measured_commits_subject(self):
        args = parser().parse_args(["eval", "--log"])
        self.assertTrue(args.log)
        self.assertIsNone(args.idea)
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            (repo / "main.fn").write_text("one\n")
            commit_all(repo, "Loops count down to zero\n\nThe body says why.")
            with mock.patch.object(ratchet, "REPO", repo):
                side = ratchet.Side(str(repo))
                self.assertEqual(idea_of(side, args.idea), "Loops count down to zero")
                (repo / "main.fn").write_text("two\n")
                side = ratchet.Side(str(repo))
                self.assertEqual(
                    idea_of(side),
                    "Loops count down to zero (with uncommitted changes)",
                )
                timed = parser().parse_args(
                    ["eval", "--log", "--idea", "the same, timed"]
                )
                self.assertEqual(idea_of(side, timed.idea), "the same, timed")

    def test_a_row_keeps_an_idea_on_one_line(self):
        summary = dict(
            verdict="better",
            score=0.9,
            worst=1.0,
            report="/r/x.json",
            speed=1.0,
            memory=1.0,
            size=0.9,
            compile=1.0,
        )
        fields = dict(zip(LOG, log_row(summary, "one\ttwo\nthree").split("\t")))
        self.assertEqual(fields["idea"], "one two three")


def probing(candidates, incumbents=None, target=X86):
    """Cells of probes on one target, a probe for each candidate."""
    incumbents = incumbents or [cell() for _ in candidates]
    return {
        (target, f"{PROBE}{at}"): {"incumbent": old, "candidate": new}
        for at, (old, new) in enumerate(zip(incumbents, candidates, strict=True))
    }


def commit_all(repo, message):
    for command in (["add", "-A"], ["commit", "-qm", message]):
        subprocess.run(
            ["git", "-c", "user.name=t", "-c", "user.email=t@t"]
            + ["-c", "commit.gpgsign=false", *command],
            cwd=repo,
            check=True,
        )
    said = ["git", "rev-parse", "HEAD"]
    return subprocess.check_output(said, cwd=repo, text=True).strip()


class Probes(unittest.TestCase):
    """Natural programs beside their workarounds, read from the trunk."""

    def test_a_probe_is_a_folder_with_its_twin_and_sizes(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            for name in ("power", "range"):
                (folder / name).mkdir()
                (folder / name / "main.fn").touch()
                (folder / name / "twin.fn").touch()
            (folder / "power/sizes").write_text(
                "# too large for the 6502\nx86_64-linux 1000\nwasm32-wasi 300\n"
            )
            (folder / "range/sizes").write_text("mos6502-sim65 8\n")
            # A folder without sizes is not a probe yet.
            (folder / "draft").mkdir()
            found = probes(folder)
        self.assertEqual([w.name for w in found], ["probe-power", "probe-range"])
        power, range_ = found
        self.assertTrue(power.probe)
        self.assertEqual(power.home, folder / "power")
        self.assertEqual(power.sizes, {X86: 1000, WASM: 300})
        self.assertEqual(range_.sizes, {MOS: 8})
        self.assertEqual(power.input, "argument")
        self.assertFalse(ratchet.WORKLOADS[0].probe)

    def test_the_trunks_probes_each_run_somewhere(self):
        for probe in probes():
            self.assertTrue(probe.sizes, probe.name)
            self.assertTrue((probe.home / "main.fn").exists(), probe.name)
            self.assertTrue((probe.home / "twin.fn").exists(), probe.name)

    def test_the_probes_count_as_one_more_target(self):
        quicker = cell(speed=500, image="quick")
        cells = suite([cell()]) | probing([quicker, cell(), cell(), cell()])
        scored = score(cells)
        self.assertIn("probes speed", scored["groups"])
        self.assertNotIn("x86_64-linux speed", scored["groups"])
        self.assertAlmostEqual(scored["groups"]["probes speed"], 0.5**0.25)
        # Six groups: the suite's target's three, and the probes' three.
        self.assertAlmostEqual(scored["score"], 0.5 ** (1 / 4 / 6))

    def test_many_probes_weigh_no_more_than_one(self):
        quicker = cell(speed=500, image="quick")
        one = score(suite([cell()]) | probing([quicker]))
        many = score(suite([cell()]) | probing([quicker] * 10))
        self.assertAlmostEqual(one["score"], many["score"])

    def test_probes_compile_with_the_suite(self):
        cells = suite([cell(compile=1000)], [cell(compile=1000)])
        cells |= probing([cell(compile=500)], [cell(compile=1000)])
        self.assertAlmostEqual(score(cells)["groups"]["all compile"], 0.5**0.5)

    def test_a_probe_cell_more_than_a_tenth_worse_is_flagged(self):
        quicker = cell(speed=100, memory=10, image="quick")
        worse = cell(speed=1101, image="slow")
        cells = suite([quicker, quicker]) | probing([worse])
        self.assertEqual(flagged(cells), [f"{X86} {PROBE}0 speed is 10.1% worse"])
        broken = cell(speed=None, memory=None, status="wrong output")
        self.assertEqual(verdict(suite([quicker]) | probing([broken])), "broken")


def family(spellings, name="count", target=X86):
    """Cells of one family's spellings on one target, each spelling's name to
    its incumbent and candidate."""
    return {
        (target, f"{PROBE}{name}-{spelling}"): {
            "incumbent": old,
            "candidate": new,
        }
        for spelling, (old, new) in spellings.items()
    }


def spelled(speeds, olds=(1000, 2000)):
    """A family of two spellings, `fast` and `slow`, at these speeds."""
    cells = {}
    for name, old, new in zip(("fast", "slow"), olds, speeds, strict=True):
        image = "same" if old == new else "new"
        cells[name] = (cell(speed=old, image="same"), cell(speed=new, image=image))
    return family(cells)


class Families(unittest.TestCase):
    """One computation spelled several ways, scored by its spread."""

    def test_a_family_is_probes_sharing_what_comes_before_a_hyphen(self):
        names = [
            "fasta",
            f"{PROBE}adler",
            f"{PROBE}count-u64",
            f"{PROBE}count-fold",
            # Alone with its prefix, a probe is a probe like another.
            f"{PROBE}bit-writer",
        ]
        self.assertEqual(
            families(names), {"count": [f"{PROBE}count-fold", f"{PROBE}count-u64"]}
        )

    def test_a_familys_spellings_share_their_sizes_and_twin(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            for name in ("count-fold", "count-u64"):
                (folder / name).mkdir()
                (folder / name / "main.fn").write_text(name)
                (folder / name / "twin.fn").write_text("twin")
                (folder / name / "sizes").write_text("x86_64-linux 1000\n")
            self.assertEqual(len(probes(folder)), 2)
            (folder / "count-u64/sizes").write_text("x86_64-linux 999\n")
            with self.assertRaises(SystemExit):
                probes(folder)
            (folder / "count-u64/sizes").write_text("x86_64-linux 1000\n")
            (folder / "count-u64/twin.fn").write_text("another")
            with self.assertRaises(SystemExit):
                probes(folder)

    def test_closing_a_spread_earns_half_again_what_its_spelling_does(self):
        cells = suite([cell()]) | spelled((1000, 1000))
        scored = score(cells)
        [speed] = [c for c in scored["spreads"] if c["metric"] == "speed"]
        self.assertEqual((speed["old"], speed["new"], speed["ratio"]), (2, 1, 0.5))
        self.assertAlmostEqual(scored["spread"]["speed"], 0.5)
        # Two spellings and a spread at half a spelling: the group is 2.5.
        self.assertAlmostEqual(scored["gain"], 1.5 / 2.5 * math.log(2) / 6)
        self.assertEqual(verdict(cells), "better")
        # The same cell outside a family earns its own part alone.
        quicker = cell(speed=1000, image="quick")
        alone = probing([cell(), quicker], [cell(), cell(speed=2000)])
        alone |= suite([cell()])
        self.assertAlmostEqual(score(alone)["gain"], 1 / 2 * math.log(2) / 6)

    def test_opening_a_spread_costs_half_what_its_spelling_earns(self):
        scored = score(suite([cell()]) | spelled((500, 2000)))
        [speed] = [c for c in scored["spreads"] if c["metric"] == "speed"]
        self.assertEqual((speed["old"], speed["new"]), (2, 4))
        self.assertAlmostEqual(scored["loss"], scored["gain"] / 2)

    def test_slowing_the_best_spelling_to_close_a_spread_never_pays(self):
        cells = suite([cell()]) | spelled((1090, 2000))
        scored = score(cells)
        self.assertLess(scored["gain"], scored["loss"])
        self.assertEqual(verdict(cells), "worse")

    def test_a_spread_moved_within_a_counts_jitter_is_no_change(self):
        cells = suite([cell()]) | spelled((1000.001, 2000), (1000, 2000))
        scored = score(cells)
        self.assertTrue(all(c["ratio"] == 1.0 for c in scored["spreads"]))
        self.assertEqual(decide(scored)[0], "no change")

    def test_many_families_weigh_no_more_than_one(self):
        one = score(suite([cell()]) | spelled((1000, 1000)))
        many = suite([cell()])
        for at in range(10):
            many |= {
                (t, name.replace("count", f"count{at}")): sides
                for (t, name), sides in spelled((1000, 1000)).items()
            }
        self.assertEqual(len(score(many)["spreads"]), 30)
        self.assertAlmostEqual(one["score"], score(many)["score"])

    def test_a_family_with_a_spelling_not_running_has_no_spread(self):
        broken = cell(speed=None, memory=None, status="wrong output")
        cells = family({"fast": (cell(), cell()), "slow": (cell(), broken)})
        self.assertEqual(score(cells)["spreads"], [])
        self.assertEqual(verdict(suite([cell()]) | cells), "broken")

    def test_the_summary_and_the_standings_give_each_familys_spread(self):
        cells = spelled((1000, 1000))
        rows = "\n".join(family_rows(score(cells)["spreads"]))
        self.assertIn("count x86_64-linux", rows)
        self.assertIn("-50.00%    1.00", rows)
        report = {
            "candidate": {"commit": "abcdef0"},
            "started": "2026-11-19T00:00:00",
            "cells": [
                {"target": t, "workload": w, "c": {}} | sides
                for (t, w), sides in spelled((1000, 3000), (1000, 3000)).items()
            ],
        }
        written = standings(report)
        self.assertIn("## Families, x86_64-linux\n", written)
        self.assertIn("| count  | 3.00  | slow    | 1.00   | fast", written)


class Backend(unittest.TestCase):
    """Every target has one backend, and a cell is a program on a target."""

    def test_no_build_names_a_backend(self):
        command = ratchet.faun_command(Path("faun"), WASM)
        self.assertNotIn("--backend", command)

    def test_a_probes_twin_is_built_the_same_way(self):
        built = []

        def build(side, target, workload, directory, file="main.fn"):
            built.append(ratchet.faun_command(side.binary, target) + [file])
            return None, "build: no", None, {}

        probe = ratchet.Workload(f"{PROBE}power", Path(), "argument", {X86: 1})
        side = SimpleNamespace(binary=Path("faun"))
        with mock.patch.object(ratchet, "faun_build", build):
            ratchet.c_build(X86, probe, Path(), side)
        [command] = built
        self.assertEqual(command[-1], "twin.fn")
        self.assertEqual(command[:-1], ratchet.faun_command(Path("faun"), X86))

    def test_the_summary_has_a_row_a_target(self):
        cells = suite([cell(size=4900, image="two")], target=X86)
        cells |= suite([cell()], target=MOS)
        for sides in cells.values():
            sides["c"] = {}
        lines = table(cells, score(cells)).splitlines()
        rows = [line.split()[0] for line in lines[2:5]]
        self.assertEqual(rows, [X86, WASM, MOS])
        self.assertNotIn("stock", "\n".join(lines))
        self.assertIn("x86_64-linux program-0 size", "\n".join(lines))

    def test_the_standings_give_a_table_a_target(self):
        cells = suite([cell()], target=X86)
        report = {
            "candidate": {"commit": "abcdef0"},
            "started": "2026-11-19T00:00:00",
            "cells": [
                {"target": t, "workload": w, "c": {"speed": 500}} | sides
                for (t, w), sides in cells.items()
            ],
        }
        written = standings(report)
        self.assertIn("\n## x86_64-linux\n", written)
        self.assertNotIn("stock", written)
        self.assertIn("| program-0", written)

    def test_a_probes_table_row_fits_eighty_characters(self):
        measured = cell(speed=12_345_678, memory=1_234_567, size=55_372)
        cells = probing([measured], [measured])
        cells = {(t, f"{PROBE}count-recursion"): s for (t, _), s in cells.items()}
        report = {
            "candidate": {"commit": "abcdef0"},
            "started": "2026-11-19T00:00:00",
            "cells": [
                {
                    "target": t,
                    "workload": w,
                    "c": {"speed": 9_000_000, "memory": 999_999},
                }
                | sides
                for (t, w), sides in cells.items()
            ],
        }
        written = standings(report)
        self.assertIn("| count-recursion |", written)
        rows = [line for line in written.splitlines() if line.startswith("|")]
        self.assertTrue(rows)
        for row in rows:
            self.assertLessEqual(len(row), 80, row)


def wrong(status="at 100: wrong output", **measures):
    """A cell whose image ran and printed other than the reference."""
    return cell(speed=None, memory=None, status=status, **measures)


class WrongCode(unittest.TestCase):
    """Wrong output fixed is accepted where nothing else is worse beyond
    what it pays for; and a probe's twin, built by each side, is held to
    the reference as its natural spelling is."""

    def many_probes(self, old, new, others=100, target=MOS):
        """One probe going from `old` to `new` among many unchanged, beside
        a suite on every target, so that its repair alone moves the score
        by little, as one probe's does among the trunk's."""
        cells = probing([cell()] * others)
        for where in (X86, WASM, MOS):
            cells |= suite([cell()], target=where)
        cells[target, f"{PROBE}writer"] = {"incumbent": old, "candidate": new}
        return cells

    def test_wrong_output_fixed_with_nothing_else_moving_is_better(self):
        cells = self.many_probes(wrong(), cell())
        scored = score(cells)
        self.assertEqual(decide(scored), ("better", []))
        [fixed] = scored["corrected"]
        self.assertEqual(fixed["workload"], f"{PROBE}writer")
        self.assertIn(f"corrects {MOS} {PROBE}writer", noted(scored)[0])

    def test_a_suite_programs_wrong_output_fixed_is_better(self):
        cells = suite([cell(), cell()], [wrong(), cell()], X86)
        self.assertEqual(verdict(cells), "better")

    def test_a_program_that_only_starts_to_fit_corrects_nothing(self):
        absent = wrong(status="too large")
        scored = score(self.many_probes(absent, cell()))
        self.assertEqual(scored["corrected"], [])
        self.assertEqual(decide(scored)[0], "better")

    def test_a_fix_with_a_cell_past_the_guard_is_flagged(self):
        cells = self.many_probes(wrong(), cell())
        cells[X86, "program-0"]["candidate"] = cell(size=5600, image="large")
        self.assertEqual(flagged(cells), [f"{X86} program-0 size is 12.0% worse"])

    def test_a_fix_beside_a_break_is_broken(self):
        cells = self.many_probes(wrong(), cell())
        cells[X86, "program-0"]["candidate"] = wrong()
        self.assertEqual(verdict(cells), "broken")

    def test_the_same_wrong_output_on_both_sides_is_no_change(self):
        cells = self.many_probes(wrong(), wrong())
        scored = score(cells)
        self.assertEqual(scored["corrected"], [])
        self.assertEqual(decide(scored)[0], "no change")

    def test_a_twin_that_runs_wrong_breaks_its_probes_cell(self):
        natural = cell() | {
            "image": "/i",
            "ns": 5,
            "branches": 9,
            "minor_faults": 8,
            "major_faults": 0,
        }
        held = ratchet.held_to_twin(natural, {"status": "at 8: wrong output"})
        self.assertEqual(held["status"], "twin at 8: wrong output")
        self.assertTrue(held["status"].endswith(ratchet.WRONG))
        for gone in ("speed", "memory", "ns", "branches", "image", *ratchet.FAULTS):
            self.assertNotIn(gone, held)
        self.assertEqual(held["size"], 5000)
        crashed = ratchet.held_to_twin(natural, {"status": "at 8: exit 3: stack"})
        self.assertEqual(crashed["status"], "twin at 8: exit 3: stack")

    def test_a_twin_that_does_not_build_or_fit_says_nothing(self):
        for status in ("ok", "too large", "build: error: no"):
            self.assertEqual(ratchet.held_to_twin(cell(), {"status": status}), cell())
        # A natural spelling already not running keeps its own status.
        own = wrong()
        self.assertEqual(
            ratchet.held_to_twin(own, {"status": "at 8: wrong output"}), own
        )

    def test_a_twin_fixed_on_the_candidate_is_better(self):
        # The incumbent's compiler wrote the twin's wrong total on the 6502,
        # the natural spelling right on both sides: PR #64.
        twin_wrong = {"status": "at 8: wrong output"}
        old = ratchet.held_to_twin(cell(), twin_wrong)
        new = ratchet.held_to_twin(cell(), {"status": "ok"})
        self.assertEqual(verdict(self.many_probes(old, new)), "better")

    def test_a_twin_broken_on_the_candidate_is_broken(self):
        new = ratchet.held_to_twin(cell(), {"status": "size image at 3: wrong output"})
        scored = score(self.many_probes(cell(), new))
        self.assertEqual(len(scored["broken"]), 2)
        self.assertEqual(decide(scored)[0], "broken")

    def test_each_side_builds_and_holds_each_probes_twin(self):
        built = []

        def cell_of(side, label, target, workload, check, oracle, work, file="main.fn"):
            built.append((label, target, workload.name, file))
            if file == "twin.fn" and label == "incumbent":
                return {"status": "at 8: wrong output"}
            return cell()

        probe = ratchet.Workload(f"{PROBE}writer", Path(), "argument", {MOS: 8})
        kernel = ratchet.Workload("sieve", Path(), "argument", {MOS: 8})
        oracle = SimpleNamespace(case=lambda workload, size: None)
        sides = {"candidate": object(), "incumbent": object()}
        with (
            mock.patch.object(ratchet, "WORKLOADS", [kernel]),
            mock.patch.object(ratchet, "probes", lambda: [probe]),
            mock.patch.object(ratchet, "Oracle", lambda *_: oracle),
            mock.patch.object(ratchet, "faun_cell", cell_of),
            mock.patch.object(ratchet, "c_cell", lambda *_: {"status": "ok"}),
        ):
            cells, *_ = ratchet.measure(sides, 1, 2, "", Path())
        twins = sorted(b for b in built if b[3] == "twin.fn")
        self.assertEqual(
            twins,
            [
                ("candidate", MOS, f"{PROBE}writer", "twin.fn"),
                ("incumbent", MOS, f"{PROBE}writer", "twin.fn"),
            ],
        )
        writer = cells[MOS, f"{PROBE}writer"]
        self.assertEqual(set(writer), {"c", "incumbent", "candidate"})
        self.assertEqual(writer["incumbent"]["status"], "twin at 8: wrong output")
        self.assertEqual(writer["candidate"]["status"], "ok")
        self.assertEqual(writer["candidate"]["twin"], "ok")
        self.assertNotIn("twin", cells[MOS, "sieve"]["candidate"])
        self.assertEqual(verdict(cells), "better")


class Unbuilt(unittest.TestCase):
    """A program either side's compiler cannot build fails the run, rather
    than counting as repaired or being left out."""

    def test_a_program_the_incumbent_cannot_build_is_broken(self):
        cells = suite([cell(), cell()], [cell(status="build: error"), cell()], X86)
        self.assertEqual(verdict(cells), "broken")

    def test_a_program_the_candidate_cannot_build_is_broken(self):
        cells = suite([cell(status="build: error"), cell()], target=X86)
        self.assertEqual(verdict(cells), "broken")


class Series(unittest.TestCase):
    def test_a_log_row_is_in_the_evaluators_series_not_the_last_rows(self):
        summary = dict(
            verdict="better",
            score=0.99,
            worst=1.0,
            report="/r/x.json",
            speed=1.0,
            memory=1.0,
            size=0.99,
            compile=1.0,
        )
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory, "eval/ratchet/log.tsv")
            log.parent.mkdir(parents=True)
            log.write_text("\t".join(LOG) + "\n" + "2\tolder\n")
            with mock.patch.object(ratchet, "REPO", Path(directory)):
                row = log_row(summary, "idea").split("\t")
        self.assertEqual(row[0], str(SERIES))

    def test_the_series_is_at_least_the_logs(self):
        rows = (ratchet.REPO / "eval/ratchet/log.tsv").read_text().splitlines()[1:]
        logged = max(int(row.split("\t")[0]) for row in rows)
        self.assertGreaterEqual(SERIES, logged)


class Compilers(unittest.TestCase):
    """Each revision's compiler is built from that revision's sources."""

    def test_an_older_revision_is_not_given_a_newer_ones_build(self):
        with tempfile.TemporaryDirectory() as directory:
            repo, cache = Path(directory, "repo"), Path(directory, "cache")
            (repo / "src").mkdir(parents=True)
            (repo / "Cargo.toml").write_text(
                '[package]\nname = "faun"\nversion = "0.1.0"\nedition = "2024"\n'
                "[workspace]\n"
            )
            (repo / "src/main.rs").touch()
            subprocess.run(
                ["cargo", "generate-lockfile", "--offline", "--quiet"],
                cwd=repo,
                check=True,
            )

            def commit(says, when):
                main = 'fn main() { println!("' + says + '"); }\n'
                (repo / "src/main.rs").write_text(main)
                dated = os.environ | {
                    "GIT_AUTHOR_DATE": when,
                    "GIT_COMMITTER_DATE": when,
                }
                for command in (["init", "-q"], ["add", "."], ["commit", "-qm", says]):
                    subprocess.run(
                        ["git", "-c", "user.name=t", "-c", "user.email=t@t"]
                        + ["-c", "commit.gpgsign=false", *command],
                        cwd=repo,
                        env=dated,
                        check=True,
                    )
                said = ["git", "rev-parse", "HEAD"]
                return subprocess.check_output(said, cwd=repo, text=True).strip()

            # The older commit's files are older than the newer's build.
            older = commit("older", "2001-01-01T00:00:00Z")
            newer = commit("newer", "2002-01-01T00:00:00Z")
            with mock.patch.multiple(ratchet, REPO=repo, CACHE=cache):
                sides = [ratchet.Side(newer), ratchet.Side(older)]
                for side in sides:
                    side.build()
                said = [
                    subprocess.check_output([side.binary], text=True).strip()
                    for side in sides
                ]
                described = [side.describe() for side in sides]
            self.assertEqual(said, ["newer", "older"])
            self.assertFalse(same_compiler(*described))
            # A build's target directory goes once its compiler is kept.
            self.assertEqual(list((cache / "builds").iterdir()), [])

    def test_one_compiler_from_two_sources_is_a_caveat(self):
        def side(source, compiler):
            return {"source": source, "compiler_sha256": compiler}

        self.assertTrue(same_compiler(side("a", "x"), side("b", "x")))
        self.assertFalse(same_compiler(side("a", "x"), side("b", "y")))
        self.assertFalse(same_compiler(side("a", "x"), side("a", "x")))
        # An uncommitted checkout's source is not known.
        self.assertFalse(same_compiler(side("a", "x"), side(None, "x")))


if __name__ == "__main__":
    unittest.main()
