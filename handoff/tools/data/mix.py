# mix.py BIN CG FN: what kinds of instruction a function executes, claims told apart by their sequences
import subprocess,sys,re,collections
out=subprocess.run([sys.executable,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'asm.py'),*sys.argv[1:4]],capture_output=True,text=True).stdout
rows=[]
for l in out.splitlines():
    m=re.match(r'\s*(\d+)\s+([0-9a-f]+):\s+(\S+)\s*(.*)',l)
    if m: rows.append([int(m[1]),m[3],m[4]])
kind=[None]*len(rows)
i=0
for i,(n,op,a) in enumerate(rows):
    m=re.search(r'(\w+),QWORD PTR \[(\w+)\+0x8\]$',a)
    if m and op in('mov','movq') and m[2]!='rsp' and any(x[1]=='cmp' and re.search(r',0x[12]$|fffffe',x[2]) for x in rows[i+1:i+5]):
        kind[i]='claims'
        for j in range(i+1,min(i+12,len(rows))):
            op2,a2=rows[j][1],rows[j][2]
            if op2 in('sub','add') and a2.endswith(',0x1') or op2=='cmp' and re.search(r',0x[12]$|fffffe',a2) or op2 in('jae','jne','je') or re.match(r'QWORD PTR \[\w+\+0x8\],',a2) or op2=='movq' and 'PTR' not in a2:
                kind[j]='claims'
            if op2=='mov' and re.match(r'QWORD PTR \[\w+\+0x8\],',a2) and 'rsp' not in a2: break
c=collections.Counter()
for (n,op,a),k in zip(rows,kind):
    if not k:
        if '[rsp' in a or 'rsp' in a: k='stack'
        elif 'PTR' in a: k='list memory'
        elif op in('shl','shr','and','or','rorx','movabs') : k='bit fields'
        elif op.startswith('j') or op in('cmp','test') or op.startswith('cmov') or op.startswith('set'): k='branches'
        elif op.startswith('mov') or op=='xchg' or op=='xor' and len(set(a.split(',')))==1: k='register moves'
        elif op in('imul','lea','add','sub'): k='address and sums'
        elif op in('call','ret','push','pop'): k='calls'
        else: k='other'
    c[k]+=n
t=sum(c.values())
for k,v in c.most_common(): print(f'{v/1e6:8.2f}M {k}')
print(f'{t/1e6:8.2f}M all')
