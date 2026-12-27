"""Compare native stdin and text processing with stock Faun."""
import os
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def check(callback, inputs, definitions=""):
    compare(definitions + """main!(host) -> (
  done = host.stdin.map_lines!(host.stdout, """ + callback + """)
  host.exit!(if done.is_ok() then 0 else 1)
)
""", inputs)


def compare(program, inputs):
    with TemporaryDirectory() as work:
        source = Path(work) / "main.fn"
        source.write_text(program)
        images = []
        for compiler, mode in zip(sys.argv[1:], ("build", "demand")):
            image = Path(work) / mode
            run([compiler, mode, source, "-o", image], check=True,
                env=dict(os.environ, FAUN_CACHE=work + "/cache"))
            images.append(image)
        for data in inputs:
            a, b = [run([image], input=data, capture_output=True, timeout=10) for image in images]
            assert a.returncode >= 0 and (a.returncode, a.stdout, a.stderr) == (
                b.returncode, b.stdout, b.stderr), (data[:80], a, b)


lines = [b"", b"\n", b"\n\n", b"one\ntwo\r\n\nend\r", b"a\0b\nc", "🦌🐾\ncafé".encode(),
         b"a" * 8191 + b"\r\n" + b"x" * 17000, b"a\n" * 20000]
bad = [b"ok\n" + x + b"\nlater" for x in
       (b"\x80", b"\xc0\x80", b"\xc2", b"\xe0\x80\x80", b"\xed\xa0\x80",
        b"\xf0\x80\x80\x80", b"\xf4\x90\x80\x80", b"\xff")]
check("|line| line", lines + bad)
check('|s| "[${s}] ${s.size()} ${-12}"', lines[:7])
check('|s| Str.from_ascii(s.to_utf8()).ok_or("other")', lines[:7])
check("parts", [b"\n::\na::b\nc::\n::d\n::::\nno\n:123::x:"], """parts : Str -> Str
parts(s) -> s.split("::") is (
  [a, b] then "${b}/${a}"
  _ then "other"
)
""")
compare('main!(h) -> h.run_stdin!(|{stdin, *}| "${stdin.size()}")', lines + bad)
compare("""main!(h) -> h.run!(|{args}| (
  xs = List.repeat('a', 3)
  text = Str.from_ascii(xs).ok_or("")
  ys = xs.set(0, 'b')
  zs = text.to_utf8().set(1, 'c')
  "${text} ${Str.from_ascii(ys).ok_or(text)} ${Str.from_ascii(zs).ok_or(text)}"
))""", [b""])
print("Raw input, UTF-8, malformed input, line boundaries, interpolation and split checked")
