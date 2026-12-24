"""stale.py [--delete] DEPS...: superseded copies of build outputs over 1 MB in cargo deps folders.
Keeps the newest three of each name and kind (a crate is built as a library, for tests and for checks)."""
import collections, fcntl, os, re, sys
delete = "--delete" in sys.argv
for deps in [a for a in sys.argv[1:] if a != "--delete"]:
    assert deps.startswith("/tmp/claude-0/s/021592350813/scratchpad/wt/") and deps.endswith("/target/debug/deps"), deps
    with open(os.path.dirname(deps) + "/.cargo-lock") as lock:
        try: fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError: print(deps, "in use, left alone"); continue
        groups = collections.defaultdict(list)
        for e in os.scandir(deps):
            m = re.fullmatch(r"(.+)-[0-9a-f]{16}((?:\.\w+)?)", e.name)
            if m and e.is_file(follow_symlinks=False): groups[m.groups()].append((e.stat().st_mtime, e.stat().st_blocks * 512, e.stat().st_nlink, e.path))
        old = [f for g in groups.values() for f in sorted(g, reverse=True)[3:] if f[1] > 1 << 20]
        top = collections.Counter()
        for (name, ext), g in groups.items(): top[name + ext] += sum(f[1] for f in sorted(g, reverse=True)[3:])
        print(deps.split("/wt/")[1], len(old), "files", sum(f[1] for f in old if f[2] == 1) >> 20, "MB", [(n, s >> 20) for n, s in top.most_common(4)])
        if delete:
            for f in old: os.unlink(f[3])
