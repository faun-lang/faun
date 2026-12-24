#!/usr/bin/env python3
"""ends.py TAG: how often a +1 and a -1 run side by side, from what `cg.py FAUN TAG` wrote, with the address of each.
Read the listing (hot.py) before believing a pair is a list's start and length: many are not."""
import re,subprocess,sys,glob,os
os.chdir(os.environ.get("WORK","/tmp/faun-work"));TAG=sys.argv[1]
rows=[];pw=0
for g in sorted(glob.glob(TAG+'-*.cg')):
    p=g[len(TAG)+1:-3];e=f'{TAG}-{p}.sym'
    cnt={};pc=0;skip=False;tot=0
    for l in open(g):
        if l.startswith('calls='):skip=True;continue
        if l.startswith('summary'):tot=int(l.split()[1])
        m=re.match(r'(0x[0-9a-f]+|\+\d+|-\d+|\*) \S+ (\d+)$',l)
        if m:
            a=m[1];pc=pc if a=='*' else int(a,16) if a.startswith('0x') else pc+int(a)
            if skip:skip=False;continue
            cnt[pc]=cnt.get(pc,0)+int(m[2])
    ins=[]
    for l in subprocess.run(['objdump','-d','--no-show-raw-insn','-M','intel',e],capture_output=True,text=True).stdout.splitlines():
        m=re.match(r' *([0-9a-f]+):\s+(.*)',l)
        if m:ins.append((int(m[1],16),m[2].split('#')[0].strip()))
    up=lambda t:bool(re.match(r'add +r\w+,0x1$|lea +r\w+,\[r\w+\+0x1\]$',t));dn=lambda t:bool(re.match(r'sub +r\w+,0x1$|lea +r\w+,\[r\w+-0x1\]$',t))
    n=0;last=-9
    for i,(a,t) in enumerate(ins):
        if i<=last:continue
        if up(t) or dn(t):
            for j in range(i+1,min(i+5,len(ins))):
                u=ins[j][1]
                if re.match(r'j|call|ret',u):break
                if (up(t) and dn(u)) or (dn(t) and up(u)):c=min(cnt.get(a,0),cnt.get(ins[j][0],0));n+=c;last=j;c>.0008*tot and print(p,hex(a),t,"|",u,f"{c/tot:.2%}");break
    rows.append((n/tot,p))
rows.sort(reverse=True)
print(len(rows),'mean %.2f%%'%(100*sum(r for r,_ in rows)/len(rows)),'over 1%:',sum(r>.01 for r,_ in rows))
print(', '.join(f'{p} {r:.1%}' for r,p in rows[:26]))
