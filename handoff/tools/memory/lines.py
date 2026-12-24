import sys,re
L=open(sys.argv[1]).read().split("\n")
for i,l in enumerate(L):
    m=re.match(r"^(\s*)(pub(\([^)]*\))? )?fn (\w+)",l)
    if m:
        j=i
        while not L[j].rstrip().endswith("{"): j+=1
        k=j+1; n=0
        while L[k]!=m[1]+"}":
            t=L[k].strip(); n+= bool(t) and not t.startswith("//"); k+=1
        if n>34: print(m[4],n)
