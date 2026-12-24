"""cnt.py PROGRAM EXE...: instructions at quick size, over the first"""
import sys; sys.path.insert(0,"/tmp/claude-0/s/021592350813/scratchpad/pp"); import fbm as fb
p,*xs=sys.argv[1:]; c=[]
for x in xs:
    cmd,i=fb.command(p,x,"quick"); ok=fb.checked(p,x); c.append(fb.counted(cmd,i,fb.OUT)); print(p,x.split("/")[-1],ok,c[-1],round(c[-1]/c[0],4),flush=True)
