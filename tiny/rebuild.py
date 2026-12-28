"""Rebuild tiny-core in a private workspace, changing only Faun source."""
import re
import sys
from pathlib import Path
from shutil import copy, copytree
from subprocess import run
from tempfile import TemporaryDirectory

from benchmarks import PROGRAMS
from lists import output, source

methods = "range get map sum select from_utf8 try_map ok_or times size wrap".split()
types = "List Nil Cons Nat Zero Succ Bool True False Int Pos NegSucc U8 U16 U32 U64 F64 Result Ok Error Host Stdout Stdin Str".split()
program = source('''xs = List.range(n).map(|x| x + 1)
  head = xs.first().ok_or(0)
  selected = (n > 3).select(9, 8)
  "${xs.sum()} ${head} ${n.min(3)} ${n.max(11)} ${selected}"''')
indices = source('''xs = List.range(n).with_index().map(|(i, _)| i)
  "${xs.sum()}"''')


def rename(text, calls_only=False):
    names = "(" + "|".join(renamed + ["range_from"]) + r")(?![a-zA-Z_0-9!])"
    if calls_only:
        # Rename declarations too if a user method shares a library name.
        for name in re.findall(r"^  " + names + r" +:", text, re.M):
            text = re.sub(r"^  " + name + r"\b", "  new_" + name, text, flags=re.M)
        # Keep user record fields, bindings and literal text intact.
        text = re.sub(r"(\b[A-Z]\w*\.)" + names, r"\1new_\2", text)
        text = re.sub(r"(?<=\.)" + names + r"(?=\()", r"new_\1", text)
    else:
        text = re.sub(r"(?<!import )\b" + names, r"new_\1", text)
    return re.sub(r"\b(" + "|".join(types) + r")\b", r"New\1", text)


def change_library(repo, work, change_bodies):
    for path in (repo / "library").rglob("*.fn"):
        target = work / path.relative_to(repo)
        text = path.read_text()
        if not change_bodies:
            target.write_text(rename(text))
            continue
        if path.name == "nat.fn":
            text = text.replace("min(a, b) -> (a <= b).select(a, b)", """min(a, b) -> a + b

  mix : (Nat, Nat) -> Nat
  mix(a, b) -> a * 3 + b""")
        if path.name == "bool.fn":
            text = text.replace("to_nat(False) -> 0", "to_nat(False) -> 1")
            text = text.replace("to_nat(True) -> 1", "to_nat(True) -> 0")
        if path.name == "list.fn":
            text = text.replace("1 + size(tail)", "2 + size(tail)")
            text = text.replace("first([head, *]) -> Ok(head)", "first([*, only]) -> Ok(only)")
            text = text.replace("with_index_from(tail, at + 1)", "with_index_from(tail, at + 2)")
        target.write_text(rename(text))


def build(work):
    run(["cargo", "build", "--release", "--locked", "-p", "faun-tiny",
         "--bin", "tiny-core", "--target-dir", work / "target"], cwd=work, check=True)


def check(work, text, expected, allow_rejection=False):
    tiny = work / "target/release/tiny-core"
    root = work / "main.fn"
    root.write_text(text)
    image = work / "demand"
    p = run([tiny, "demand", root, "-o", image], capture_output=True, timeout=10)
    if expected is None or (allow_rejection and p.returncode):
        assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, (text, p)
    else:
        assert p.returncode == 0, (text, p.stderr)
        got = output(image, 4)
        assert got == expected, (text, got, expected)
        image.unlink()


def catalogue(work):
    result = run([work / "target/release/tiny-core", "library"], capture_output=True,
                 text=True, check=True)
    return sorted(result.stdout.splitlines()[1:])


def images(work, transform):
    if len(sys.argv) == 1:
        return []
    result = []
    for program in PROGRAMS:
        original = Path(sys.argv[1]) / "programs" / program / "main.fn"
        root = work / "main.fn"
        root.write_text(transform(original.read_text()))
        image = work / "demand"
        run([work / "target/release/tiny-core", "demand", root, "-o", image], check=True)
        result.append(image.read_bytes())
        image.unlink()
    return result


with TemporaryDirectory() as folder:
    repo, work = Path(__file__).resolve().parents[1], Path(folder)
    for name in ("Cargo.toml", "Cargo.lock"):
        copy(repo / name, work)
    for name in ("src", "tiny", "library"):
        copytree(repo / name, work / name)
    build(work)
    check(work, program, b"10 1 3 11 9\n")
    check(work, indices, b"6\n")
    old = catalogue(work)
    # The arithmetic operators have language-defined method names.
    renamed = sorted({row.split()[0].split(".")[-1] for row in old} - {"add", "sub", "mul"})
    before = images(work, lambda text: text)
    change_library(repo, work, False)
    build(work)
    expected = sorted(rename(row.split()[0]) + " " + row.split(" ", 1)[1] for row in old)
    actual = catalogue(work)
    assert expected == actual, (set(expected) - set(actual), set(actual) - set(expected))
    after = images(work, lambda text: rename(text, calls_only=True))
    assert before == after, [i for i, (a, b) in enumerate(zip(before, after)) if a != b]
    print(len(renamed), "method names changed,", len(before), "identical images", flush=True)
    change_library(repo, work, True)
    build(work)
    check(work, rename(program), b"10 4 7 11 9\n")
    check(work, rename(indices), b"12\n", allow_rejection=True)
    new = source('"${n.mix(5)} ${True.to_nat()} ${False.to_nat()}"')
    check(work, rename(new), b"17 0 1\n")
    for name in ("List", "Nat"):
        check(work, rename(program).replace("New" + name, name), None)
    for name in ("True", "False"):
        check(work, rename(new).replace("New" + name, name), None)
    extra = source('"${n.times(1, |x| x + 2)} ${List.range(n).size()} ${U64.wrap(n).to_nat()}"')
    check(work, rename(extra), b"9 8 4\n")
    check(work, "main!(h) -> h.exit!(U8.wrap(List.range(4).map(|x| x + 1).sum()))", None)
    for name in methods:
        text = rename(extra if name in ("times", "size", "wrap") else program)
        assert "new_" + name in text
        check(work, text.replace("new_" + name, name), None)
print("library renames, changed bodies and helper dependencies checked")
