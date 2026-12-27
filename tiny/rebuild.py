"""Build tiny-core twice in a private workspace, changing only Faun source."""
import re
from pathlib import Path
from shutil import copy, copytree
from subprocess import run
from tempfile import TemporaryDirectory

from lists import output, source

methods = "range get map sum select from_utf8 try_map ok_or times size wrap".split()
types = "List Nil Cons Nat Zero Succ Bool True False Int Pos NegSucc U8 U64 F64 Result Ok Error Host Stdout".split()
program = source('''xs = List.range(n).map(|x| x + 1)
  head = xs.first().ok_or(0)
  selected = (n > 3).select(9, 8)
  "${xs.sum()} ${head} ${n.min(3)} ${n.max(11)} ${selected}"''')
indices = source('''xs = List.range(n).with_index().map(|(i, _)| i)
  "${xs.sum()}"''')


def rename(text):
    pattern = r"(?<!import )\b(" + "|".join(methods + ["range_from"]) + r")\b"
    text = re.sub(pattern, r"new_\1", text)
    return re.sub(r"\b(" + "|".join(types) + r")\b", r"New\1", text)


def change_library(library):
    for path in library.rglob("*.fn"):
        text = path.read_text()
        if path.name == "nat.fn":
            text = text.replace("min(a, b) -> (a <= b).select(a, b)", """min(a, b) -> a + b

  mix : (Nat, Nat) -> Nat
  mix(a, b) -> a * 3 + b""")
        if path.name == "bool.fn":
            text = text.replace("to_nat(False) -> 0", "to_nat(False) -> 1")
            text = text.replace("to_nat(True) -> 1", "to_nat(True) -> 0")
        if path.name == "list.fn":
            text = text.replace("first([head, *]) -> Ok(head)", "first([*, only]) -> Ok(only)")
            text = text.replace("with_index_from(tail, at + 1)", "with_index_from(tail, at + 2)")
        path.write_text(rename(text))


def build(work):
    run(["cargo", "build", "--release", "--locked", "-p", "faun-tiny",
         "--bin", "tiny-core", "--target-dir", work / "target"], cwd=work, check=True)


def check(work, text, expected, allow_rejection=False):
    tiny = work / "target/release/tiny-core"
    root = work / "main.fn"
    root.write_text(text)
    for mode in ("ssa", "demand"):
        image = work / mode
        p = run([tiny, mode, root, "-o", image], capture_output=True, timeout=10)
        if expected is None or (allow_rejection and p.returncode):
            assert p.returncode == 1 and not image.exists() and b"panicked" not in p.stderr, (text, p)
        else:
            assert p.returncode == 0, (text, p.stderr)
            got = output(image, 4)
            assert got == expected, (mode, text, got, expected)
            image.unlink()


with TemporaryDirectory() as folder:
    repo, work = Path(__file__).resolve().parents[1], Path(folder)
    for name in ("Cargo.toml", "Cargo.lock"):
        copy(repo / name, work)
    for name in ("src", "tiny", "library"):
        copytree(repo / name, work / name)
    build(work)
    check(work, program, b"10 1 3 11 9\n")
    check(work, indices, b"6\n")
    change_library(work / "library")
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
    check(work, rename(extra), b"9 4 4\n")
    check(work, "main!(h) -> h.exit!(U8.wrap(List.range(4).map(|x| x + 1).sum()))", None)
    for name in methods:
        text = rename(extra if name in ("times", "size", "wrap") else program)
        assert "new_" + name in text
        check(work, text.replace("new_" + name, name), None)
print("library renames, changed bodies and helper dependencies checked")
