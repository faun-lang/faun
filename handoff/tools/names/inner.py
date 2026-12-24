"""Of the places binding again with `=` that read the earlier value: which are in an inner block (rule 2)."""
import sys, subprocess
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent)); import names
from names import kids, field, text, pos
S=Path(__file__).resolve().parents[1]
class R(names.Resolver):
    def __init__(s): super().__init__(); s.cur=0; s.n=0; s.own=[]; s.ends={}
    def body(s,e,scope,own):
        s.n+=1; old=s.cur; s.cur=s.n; s.ends[s.n]=(int(e.get('erow')),int(e.get('ecol')))
        for b in own: b.blocks=getattr(b,"blocks",set())|{s.cur}
        (s.block if e.tag=="block" else super().expr)(e,scope) if e.tag!="block" else s.block(e,scope)
        s.cur=old
    def new(s,after,before): return [b for n,b in after.items() if before.get(n) is not b]
    def bind(s,e,scope,kind,pun=False,alt=None):
        out=super().bind(e,scope,kind,pun,alt); b=out[text(e)]
        if not hasattr(b,"at_block"): b.at_block=s.cur
        return out
    def mine(s,b): return s.cur in getattr(b,"blocks",{b.at_block}) 
    def choice(s,e,scope,own=()):
        for c in kids(e):
            if c.tag=="guard":
                after=s.condition(field(c,"condition"),scope); s.body(field(c,"value"),after,[*own,*s.new(after,scope)])
            elif c.tag=="otherwise": s.body(field(c,"value"),scope,own)
    def arms(s,e,scope):
        for arm in kids(e):
            a=s.pattern(field(arm,"pattern"),scope,"arm"); own=s.new(a,scope)
            for n in ("value","leave"):
                if field(arm,n) is not None: s.body(field(arm,n),a,own)
            s.choice(arm,a,own)
    def expr(s,e,scope):
        if e.tag=="lambda":
            a=scope
            for p in kids(field(e,"parameters")): a=s.pattern(p,a,"lambda")
            s.body(field(e,"body"),a,s.new(a,scope))
        elif e.tag=="block": s.body(e,scope,[])
        else: super().expr(e,scope)
    def block(s,e,scope):
        for line in kids(e):
            if line.tag=="binding":
                s.expr(field(line,"value"),scope); before=scope
                scope=s.pattern(field(line,"pattern"),scope,"=")
                for b in s.new(scope,before):
                    if b.again is not None: b.inner=not s.mine(b.again); b.end=s.ends.get(s.cur)
            elif line.tag=="else_line":
                a=s.condition(field(line,"condition"),scope); s.body(field(line,"otherwise"),scope,[]); scope=a
            elif line.tag=="if_line":
                a=s.condition(field(line,"condition"),scope); s.body(field(line,"leave"),a,s.new(a,scope))
            else: s.expr(line,scope)
    def lines(s,e):
        for line in kids(e):
            if line.tag=="clause":
                scope={}; head=field(line,"head")
                if head.tag=="call_expression":
                    for p in kids(field(head,"arguments")): scope=s.pattern(p,scope,"head")
                own=list(scope.values())
                if field(line,"body") is not None: s.body(field(line,"body"),scope,own)
                s.choice(line,scope,own)
            elif line.tag=="value": s.body(field(line,"value"),{},[])
            elif line.tag=="expect": s.body(kids(line)[0],{},[])
            elif line.tag=="signature":
                for c in line:
                    if c.tag=="methods": s.lines(c)
def reads(e): return {pos(x) for x in e.iter()}
def check(paths, show=lambda n:n):
    count={}
    for name,tree in names.parse(paths):
        r=R()
        try: r.lines(tree)
        except AttributeError: print('cannot resolve',name); continue
        by={b.defs[0][0]:b for b in r.bindings if b.again is not None}
        for e in tree.iter():
            if e.tag!="binding": continue
            v=reads(field(e,"value"))
            for x in field(e,"pattern").iter():
                b=by.pop(pos(x),None) if text(x) else None
                if b is None: continue
                ok=any(at in v for at,_ in b.again.refs); inner=b.inner
                k=("reads" if ok else "blind")+(", inner" if inner else ", same block"); count[k]=count.get(k,0)+1
                later=[p for p,_ in b.again.refs if inner and p>=b.end]
                if inner: count['read after' if later else 'not read after']=count.get('read after' if later else 'not read after',0)+1
                if not ok or inner: print(('AFTER ' if later else ''),f"{show(name)}:{pos(x)[0]+1}: {k}: {b.name}")
        for b in by.values(): count[b.kind]=count.get(b.kind,0)+1; print(f"{show(name)}:{b.defs[0][0][0]+1}: {b.kind}: {b.name}")
    return count
if __name__=="__main__":
    if sys.argv[1:]: print(check(sys.argv[1:]),file=sys.stderr); sys.exit()
    for label in ("bench","faun"):
        root=S/"names/before"/label; ps=sorted(root.rglob("*.fn"))
        print(label,len(ps),check(ps,lambda n:label+"/"+str(Path(n).relative_to(root))),file=sys.stderr)
