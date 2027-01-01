"""16 x 14 rectangles for the smaller side of a fork, up to swapping colours 2,3.
A row of weight at least four exists, since the total weight is >=51."""
import argparse,subprocess,tempfile,threading
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from nearTypes import twins

def read(line):
    v=line.split()
    assert len(v)==26
    i,h,status,n,s,m,*rest=v
    steps=list(map(int,rest[3:]))
    assert h in ('U','T') and status in ('NO','LIMIT','LIVE')
    assert int(n)>0 and all(float(q)>=0 for q in rest[:3])
    assert int(s)==sum(steps) and steps[0]==1 and min(steps)>=0 and int(m)>=int(s)-1
    assert status=='LIMIT' or bool(steps[16])==(status=='LIVE')
    return (int(i),h),status
def inputs(files,profile):
    universe={(i,h) for i,j in enumerate(twins())if i<=j for h in 'UT'}
    assert len(universe)==664
    known={}
    if profile:
        for row in profile.read_text().splitlines():
            a=list(map(int,row.split()))
            assert len(a)==41 and a[3]==sum(a[5:]) and (a[0],'U')in universe and a[0]not in known
            known[a[0]]=a[3]
    done={};hist=Counter()
    for file in files:
        for s in file.read_text().splitlines():
            key,st=read(s)
            assert key in universe
            hist[st]+=1
            if key[0]in known:assert int(s.split()[3])==known[key[0]]
            if st=='NO':done[key]=s
    print('covered',len(done),'missing',len(universe)-len(done),hist,flush=True)
    return universe,done,known
def main():
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--cap',type=int,default=100000000)
    p.add_argument('--profile',type=Path)
    p.add_argument('--from-files',type=Path,nargs='+',default=[])
    p.add_argument('--max-rows',type=int)
    p.add_argument('--min-rows',type=int)
    p.add_argument('--only',nargs='+',type=int)
    p.add_argument('--extra',nargs='+',default=[])
    p.add_argument('--shard',nargs=2,type=int)
    p.add_argument('--partial',action='store_true')
    p.add_argument('--merge',action='store_true')
    a=p.parse_args()
    universe,done,N=inputs(a.from_files,a.profile)
    if a.partial:return
    if a.merge:
        assert universe==done.keys()
        with a.out.open('x')as t:
            for k in sorted(done):print(done[k],file=t)
        return
    want=universe-done.keys()
    order=sorted({i for i,h in want if (not a.only or i in a.only)
                  and(not a.max_rows or N[i]<=a.max_rows)
                  and(not a.min_rows or N[i]>=a.min_rows)},key=lambda i:(N.get(i,0),i))
    if a.shard:
        j,b=a.shard;assert 0<=j<b
        order=order[j::b]
    todo=[(i,2 if (i,'U')in want and(i,'T')in want else int((i,'T')in want)) for i in order]
    assert todo
    print('running',len(todo),todo[:8],flush=True)
    lock=threading.Lock()
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as out:
        exe=Path(d)/'dense'
        flags=['SORT_FOUR','ROOT_MAP','LAZY_DOMAINS','ARC_PAIR']+a.extra
        subprocess.run(['clang++','-std=c++17','-Wall','-O3',*['-D'+s for s in flags],'denseRectangle.cpp','-o',exe],check=True)
        def work(job):
            i,mode=job
            with subprocess.Popen([exe,str(a.cap),str(mode),str(i)],stdout=subprocess.PIPE,text=True)as g:
                for h in ('UT' if mode==2 else 'UT'[mode]):
                    line=g.stdout.readline();key,st=read(line)
                    assert key==(i,h) and (i not in N or int(line.split()[3])==N[i])
                    if st=='LIMIT':assert int(line.split()[4])==a.cap+1
                    with lock:
                        out.write(line);out.flush()
                        if st!='NO':print(key,st,flush=True)
                assert not g.stdout.read() and not g.wait()
        with ThreadPoolExecutor(a.jobs)as pool:list(pool.map(work,todo))
if __name__=='__main__':
    assert __debug__
    main()
