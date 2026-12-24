import subprocess,sys,re
a,b,f=sys.argv[1:4]
names=subprocess.run([b,"emit","--list-passes"],capture_output=True,text=True).stdout.split("machine:")[1].replace("claims:"," ").replace("target:"," ").split()
def out(c,p):
    r=subprocess.run([c,"emit","--after="+p,"machine",f],capture_output=True,text=True)
    if r.returncode: return None
    t="\n".join(l for l in r.stdout.split("\n") if "may_not_end" not in l)
    return re.sub(r"\b([vrft])\d+\b",r"\1",t)
seen=0
for n in names[2:]:
    x,y=out(a,n),out(b,n)
    if x is None or y is None: continue
    if x!=y:
        import difflib
        d=list(difflib.unified_diff(x.split("\n"),y.split("\n"),lineterm="",n=2))
        print("##",f,"after",n,len(d)); print("\n".join(d[:int(sys.argv[4]) if len(sys.argv)>4 else 40])); break
