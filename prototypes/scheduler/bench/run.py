"""Measures echo servers on one core, in turns: run.py ROUNDS CONNECTIONS LOAD SERVER..."""

import collections, os, statistics, subprocess, sys, time

rounds, connections, load, *servers = sys.argv[1:]


def ticks(pid):
    fields = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
    return [int(fields[11]), int(fields[12])]


found = collections.defaultdict(list)
for turn in range(int(rounds)):
    for server in servers[:: 1 if turn % 2 == 0 else -1]:
        env = dict(os.environ, GOMAXPROCS="1")
        process = subprocess.Popen(["taskset", "-c", "0", server], env=env)
        time.sleep(0.3)
        before = ticks(process.pid)
        out = subprocess.run([load, connections, "1"], capture_output=True, text=True, check=True)
        user, system = (b - a for a, b in zip(before, ticks(process.pid)))
        process.kill()
        process.wait()
        found[server].append([*map(float, out.stdout.split()), 100 * user / (user + system)])
for server, rows in found.items():
    rate, half, most, user = (statistics.median(column) for column in zip(*rows))
    low, high = min(row[0] for row in rows), max(row[0] for row in rows)
    print(f"{server}: {rate:.0f}/s ({low:.0f} to {high:.0f}), {half:.0f} µs, {most:.0f} µs at p99, {user:.0f}% user")
