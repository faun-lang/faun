import sys,os,tempfile
B=os.environ.get('BENCHMARKS','../benchmarks'); OUT=tempfile.mkdtemp()+'/m'
# mem.py BIN[,BIN..] PROG... : peak memory of the compiler, MB. BENCHMARKS names the benchmarks checkout.
for p in sys.argv[2:]:
    out=[]
    for b in sys.argv[1].split(','):
        pid=os.spawnvp(os.P_NOWAIT,b,[b,'build','-o',OUT,f'{B}/programs/{p}/main.fn'])
        _,_,u=os.wait4(pid,0); out.append(u.ru_maxrss/1024)
    print(p,*(f"{x:.1f}" for x in out))
