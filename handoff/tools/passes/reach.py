"""reach.py: machine text on stdin -> functions reachable from the start one, by count and lines"""
import sys,re
t=sys.stdin.read()
sig={m[1]:(m[3],m[4]) for m in re.finditer(r'^fn (f\d+) (start )?([^(]+)\(.*= (r\d+|external)$',t,re.M)}
start=re.search(r'^fn (f\d+) start',t,re.M)[1]
body={}
for part in re.split(r'^(?=# f\d+ )',t,flags=re.M)[1:]:
    f=re.match(r'# (f\d+) ',part)[1]; body[f]=part
calls={f:set(re.findall(r'# (f\d+)$',b,re.M))|set(re.findall(r'TailCall\((f\d+)',b)) for f,b in body.items()}
for f in calls: calls[f].discard(f)
seen=set(); w=[start]
while w:
    f=w.pop()
    if f in seen: continue
    seen.add(f); w+=calls.get(f,())
dead=[f for f in body if f not in seen]
print(len(body),"bodies,",len(dead),"unreached;",sum(b.count("\n") for b in body.values()),"lines,",sum(body[f].count("\n") for f in dead),"unreached:"," ".join(sig[f][0] for f in dead))
