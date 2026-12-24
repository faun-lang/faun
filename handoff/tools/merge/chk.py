import sys; sys.argv=["x","none","/tmp/claude-0/s/021592350813/scratchpad/merge/faun-merged"]
src=open("/tmp/claude-0/s/021592350813/scratchpad/merge/fbm.py").read().rsplit("\nmain()",1)[0]
exec(src)
bad=0; n=0
with tempfile.TemporaryDirectory(dir=S) as d:
    for p in bench.PROGRAMS:
        e,_=faun_binary(sys.argv[2],p,Path(d)); n+=1
        try: ok=bool(e) and checked(p,e)
        except Exception as x: ok=False; print(p,x.filename if hasattr(x,"filename") else x)
        bad+=not ok
print(n,"programs",bad,"bad")
