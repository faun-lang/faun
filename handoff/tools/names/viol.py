import sys; from pathlib import Path; import inner
root=Path(sys.argv[1]); fs=[f for f in sorted(root.rglob("*.fn"))]
print(inner.check(fs, lambda n: str(Path(n).relative_to(root))),file=sys.stderr)
