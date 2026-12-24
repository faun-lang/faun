#!/usr/bin/env python3
"""views.py FAUN TAG: each list parameter and result of the benchmarks by the form it could take (start already 0, only read,
written, stored), weighed by the calls in TAG-PROGRAM.cg, which `cg.py FAUN TAG` writes first. It follows values through the
text of `faun emit machine`, so its classes are estimates and not the compiler's own facts, and it breaks if that text changes."""
import sys,os
from pathlib import Path
sys.dont_write_bytecode=True
WORK=Path(os.environ.get("WORK","/tmp/faun-work"));WORK.mkdir(parents=True,exist_ok=True)
BENCH=Path(os.environ.get("BENCH","/home/user/benchmarks"))
os.environ.setdefault("BENCH_BUILD",str(WORK/"bench-build"))
Path(os.environ["BENCH_BUILD"]).mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(BENCH));import bench
import re,subprocess
f=str(Path(sys.argv[1]).resolve())
TAG=sys.argv[2]
SHARED=re.compile(r'^(nat_|nat\.|seq\.|cell\.|List\.all|write_rest|start main|main!)')
def split(s):
    out=[];d=0;c=''
    for ch in s:
        if ch=='(':d+=1
        if ch==')':d-=1
        if ch==',' and d==0: out.append(c.strip());c=''
        else:c+=ch
    return [x for x in out+[c.strip()] if x]
def sigs(p,args):
    o=subprocess.run([f,'emit',*args,'main.fn'],cwd=bench.folder_of(p),capture_output=True,text=True).stdout
    d={}
    for l in o.splitlines():
        m=re.match(r'fn (f\d+) (.*?)\((.*)\) -> (.*) = r\d+$',l)
        if m:
            r=m[4]; d[m[1]]=(m[2],split(m[3]),split(r[1:-1]) if r.startswith('(') else [])
    return d,o
def calls(p):
    g=WORK/f'{TAG}-{p}.cg'
    if not g.exists(): return {},0
    names={};c={};tot=0;cur=None
    for l in g.open():
        m=re.match(r'(c?fn)=\((\d+)\)(?: (.*))?$',l.strip())
        if m:
            if m[3]:names[m[2]]=re.sub(r"'\d+$",'',m[3])
            if m[1]=='cfn':cur=names[m[2]]
        elif l.startswith('calls='):c[cur]=c.get(cur,0)+int(l[6:].split()[0])
        elif l.startswith('summary:'):tot=int(l.split()[1])
    return c,tot
import collections
def machine(p):return subprocess.run([f,'emit','machine','main.fn'],cwd=bench.folder_of(p),capture_output=True,text=True).stdout
READ={'buffer_field','buffer_at','equal','find','find_above','leading','trailing','buffer_difference','natural','address','keep','select'}
V=re.compile(r'\bv\d+\b')
class Prog:
    def __init__(s,text):
        s.fns={};s.sig={};s.flow=collections.defaultdict(set);s.uses=collections.defaultdict(set);s.calls=[];s.unknown=collections.Counter()
        s.region_params={};s.owner={};root={}
        for l in text.splitlines():
            m=re.match(r'fn (f\d+) (.*?)\((.*)\) -> (.*) = r(\d+)$',l)
            if m:
                rs=split(m[4][1:-1]) if m[4].startswith('(') else []
                s.sig[m[1]]=(m[2],split(m[3]),rs);root['r'+m[5]]=m[1]
        stack=[]  # (indent, region)
        for l in text.splitlines():
            if not re.match(r'^( *)(r\d+\(|v\d|[a-zA-Z])',l) or l.startswith(('fn ','data','d','t','s0')) and not l.startswith(' '): continue
            ind=len(l)-len(l.lstrip());t=l.strip()
            while stack and stack[-1][0]>=ind: stack.pop()
            m=re.match(r'(r\d+)\((.*)\):$',t)
            if m:
                s.region_params[m[1]]=V.findall(m[2]) if ':' in m[2] else []
                stack.append((ind,m[1]));continue
            cur=[r for _,r in stack]
            res,_,rhs=t.partition(' = ') if re.match(r'v\d+: ',t) else ('','',t)
            res=re.findall(r'\b(v\d+): ',res+' ' if res else '')
            term=re.match(r'(Yield|Continue|Break|Return)\((.*)\)$',rhs)
            if term:
                a=[x.strip() for x in split(term[2])];k=term[1]
                if k=='Return':
                    s.pend(a,('ret',root[cur[0]]))
                elif k=='Yield':
                    s.link.append((a,'if',cur[-1])) if hasattr(s,'link') else setattr(s,'link',[(a,'if',cur[-1])])
                else:
                    if not hasattr(s,'link'):s.link=[]
                    lr=next(r for r in reversed(cur) if s.owner.get(r,('',))[0]=='loop')
                    s.link.append((a,'cont' if k=='Continue' else 'brk',lr))
                continue
            op=rhs.split(' ')[0].split('(')[0]
            if op=='if':
                for r in re.findall(r'\br\d+\b',rhs): s.owner[r]=('if',res)
                continue
            if op=='loop':
                m=re.match(r'loop (r\d+)\((.*)\)',rhs);s.owner[m[1]]=('loop',res)
                if not hasattr(s,'link'):s.link=[]
                s.link.append((split(m[2]),'cont',m[1]));continue
            if op=='call' or re.match(r'call ',rhs):
                m=re.match(r'call (.*?)\((.*)\)  # (f\d+)',rhs)
                if m: s.calls.append((m[3],split(m[2]),res,root[cur[0]] if cur else None))
                else: s.unknown[rhs[:40]]+=1
                continue
            args=V.findall(rhs)
            for i,a in enumerate(args):
                if op in READ: s.uses[a].add('read')
                elif op in('buffer_extend','buffer_concat') and i>2: s.uses[a].add('read')
                elif op in('buffer_append','buffer_push','cell','buffer_repeat') and (i>2 or op in('cell','buffer_repeat')): s.uses[a].add('stored')
                elif op.startswith('buffer_'): s.uses[a].add('written')
                else: s.uses[a].add('other:'+op)
        for a,k,r in getattr(s,'link',[]):
            to=s.region_params[r] if k=='cont' else s.owner[r][1] if r in s.owner else []
            for x,y in zip(a,to): s.flow[x].add(y)
        s.rootparams={f:s.region_params[r] for r,f in root.items()}
    def pend(s,a,tag):
        for i,x in enumerate(a): s.uses[x].add((*tag,i))
    def solve(s):
        # what becomes of each value, calls followed
        U={v:set(u) for v,u in s.uses.items()}
        g=lambda v:U.setdefault(v,set())
        ch=True
        while ch:
            ch=False
            for f,args,res,_ in s.calls:
                ps=s.rootparams.get(f)
                for i,a in enumerate(args):
                    if ps is None: add={'read'}
                    elif i<len(ps):
                        add=set()
                        for u in g(ps[i]):
                            if isinstance(u,tuple):
                                if u[2]<len(res): add|=g(res[u[2]])
                            else: add.add(u)
                    else: add=set()
                    if not add<=g(a): U[a]|=add;ch=True
            for x,ys in s.flow.items():
                for y in ys:
                    if not g(y)<=g(x):U[x]|=g(y);ch=True
        return U
if __name__=='__main__':
    K=collections.Counter();KR=collections.Counter();rows=[];unk=collections.Counter();per={}
    for p in (p for p in bench.PROGRAMS if "full" in bench.PROGRAMS[p]):
        P=Prog(machine(p));U=P.solve();unk+=P.unknown
        g,_=sigs(p,['--after=agreed','target']);l,_=sigs(p,['--after=legalize','target']);fr,_=sigs(p,['--after=frame-calls','target'])
        c,tot=calls(p);dyn=collections.Counter();det=[]
        for k,(n,ps,rs) in P.sig.items():
            if SHARED.match(n) or k not in g: continue
            left={q.split(':')[0] for q in g[k][1]};frame='frame' in ' '.join(fr.get(k,('',[],[]))[1])
            peel=[]
            for i in range(len(ps)-2):
                x=[q.split(': ',1) for q in ps[i:i+3]]
                if not(x[0][1].startswith('buffer') and x[1][1]==x[2][1]=='word'):continue
                u=U.get(P.rootparams[k][i],set());tags={y for y in u if isinstance(y,str)};ret=any(isinstance(y,tuple) for y in u)
                if x[1][0] not in left: kind='start gone already'
                elif tags<={'read'} and not ret: kind='view: only read'
                elif tags<={'read'}: kind='view: read and a piece returned'
                else: kind='slice: '+('written' if 'written' in tags else 'stored' if 'stored' in tags else 'other')
                K[kind]+=1;peel.append(kind)
                w=c.get(n,0)/tot if tot else 0
                dyn[kind.split(':')[0]]+=w
                K['  of them in a frame' if frame and kind!='start gone already' else '']+=1
            R=sum(q.startswith('buffer') for q in rs);gone=min(R,len(l[k][2])-len(g[k][2]))
            KR['results']+=R;KR['start gone']+=gone
            if R-gone:
                KR['three words']+=R-gone;KR['of them in a frame']+=(R-gone) if frame else 0
                for j,q in enumerate(rs):
                    if q.startswith('buffer'):
                        src=[i for i,v in enumerate(P.rootparams[k]) if ('ret',k,j) in U.get(v,())]
                        KR['three words, a piece of a parameter' if gone==0 else 'start gone, a piece']+=bool(src)
            dyn['result']+=(R-gone)*(c.get(n,0)/tot if tot else 0)
            if peel or R: det.append((n,c.get(n,0),collections.Counter(peel),R,gone,frame,f'{c.get(n,0)/max(tot,1):.2%}'))
        per[p]=(dyn,det)
    print('PARAMS');[print(f'  {v:5} {k}') for k,v in K.most_common() if k]
    print('RESULTS');[print(f'  {v:5} {k}') for k,v in KR.items()]
    if unk:print(unk.most_common(5))
    for form in('view','slice','result','start gone already'):
        r=sorted(((d[form],p) for p,(d,_) in per.items()),reverse=True)
        print(form,'list-args per 100 instr, top:',[f'{p} {v:.2%}' for v,p in r[:9]],'mean %.3f%%'%(100*sum(v for v,_ in r)/len(r)),'over 0.5%:',sum(v>.005 for v,_ in r))
    for p in('towers','richards','merge-sort','quicksort'):
        print(p);[print('   ',*(dict(x) if isinstance(x,collections.Counter) else x for x in d)) for d in per[p][1]]
    print('SLICES');[print('  ',p,d[0],d[1],dict(d[2])) for p in per for d in per[p][1] if any(k.startswith('slice') for k in d[2]) and d[1]>5000]
    L=collections.Counter()
    for p in per:
        t=machine(p);P=Prog(t);U=P.solve()
        cls=dict(re.findall(r'\b(v\d+): (buffer|word)',t))
        for r,(k,res) in P.owner.items():
            if k!='loop':continue
            ps=P.region_params[r];L['loops']+=1;n=0;w=0
            for i in range(len(ps)-2):
                if [cls.get(x) for x in ps[i:i+3]]==['buffer','word','word']:
                    u=U.get(ps[i],set());t2={y for y in u if isinstance(y,str)}
                    if t2<={'read'} and not any(isinstance(y,tuple) for y in u):n+=1
                    else:w+=1
            L['loops carrying a list']+=n+w>0;L['  lists only read']+=n;L['  lists written, stored or returned']+=w;L['  loops with two or more read']+=n>1
    print(dict(L))
