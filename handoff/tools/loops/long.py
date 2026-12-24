"""long.py ROOT BASE: functions over 40 lines in files changed since BASE."""
import re,subprocess,sys
root,base=sys.argv[1:3]
for f in subprocess.run(['git','-C',root,'diff','--name-only',base],capture_output=True,text=True).stdout.split():
    if not f.endswith('.rs'): continue
    try: L=open(f'{root}/{f}').read().split('\n')
    except FileNotFoundError: continue
    for i,l in enumerate(L):
        m=re.match(r'( *)(pub(\([^)]*\))? )?(const )?(unsafe )?fn (\w+)',l)
        if not m: continue
        ind=m[1]; j=i
        while not L[j].rstrip().endswith('{') and j<len(L)-1: j+=1
        k=j+1
        while k<len(L) and L[k]!=ind+'}': k+=1
        n=sum(1 for x in L[j+1:k] if x.strip() and not x.strip().startswith('//'))
        if n>40: print(f'{f}:{i+1} {m[6]} {n}', '(allowed)' if 'too_many_lines' in ''.join(L[max(0,i-4):i]) else '')
