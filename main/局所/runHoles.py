"""Run and audit the local condition after dropping one or two rows.
Each Y orbit under exchanging the last two colours is represented by
its least index. Files with partial results can be used on a restart."""
import argparse,random,subprocess,tempfile,threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from collections import Counter
from nearTypes import twins
def blocks(it,r,k):
    while (s:=next(it,None)) is not None:
        t=s.split()
        assert len(t)==13+r,(len(t),s)
        i,h,code,n,b,test,nw,nodes,cpu,nend,passed,tries=t[:12]
        assert h in ('U','T') and (int(n),test)==(r,'1') and k<=int(b)<=r
        assert code in ('LIVE','LIMIT','NO')and int(nw)>0
        depth=list(map(int,t[12:]));assert depth[0]==1
        assert sum(depth)+(code=='LIMIT')==int(nodes)
        assert int(tries)>=int(passed)and int(nend)>=int(passed)
        assert depth[-1]<=int(nend)<=depth[-1]*(16-r)
        if code=='LIVE':
            row=next(it);v=row.split()
            assert len(v)==16 and v.count('-')==16-r
            assert all(len(w)==14 and w.count('0')==5 and set(w)<=set('0123')for w in v if w!='-')
            s+=row
        yield (int(i),h),code,s
def main():
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('r',type=int,choices=[14,15]);p.add_argument('k',type=int)
    p.add_argument('--from-files',nargs='+',type=Path,default=[])
    p.add_argument('--partial',action='store_true');p.add_argument('--merge',action='store_true')
    p.add_argument('--jobs',type=int,default=2);p.add_argument('--cap',type=int,default=240000000)
    p.add_argument('--only',nargs='+',type=int,default=[])
    p.add_argument('--joint',action='store_true')
    p.add_argument('--final-one',action='store_true')
    p.add_argument('--open-columns',action='store_true')
    p.add_argument('--side',choices=['U','T','UT'],default='UT')
    p.add_argument('--shard',nargs=2,type=int,metavar=('INDEX','TOTAL'))
    a=p.parse_args();z=twins()
    if a.joint:assert a.r==14 and a.k<14
    if a.open_columns:assert a.final_one
    if a.final_one:assert a.r==15 and a.k<15
    U={(i,h)for i,j in enumerate(z)if i<=j for h in 'UT'}
    assert len(U)==664
    done={};hist=Counter()
    for f in a.from_files:
        with f.open()as it:
            for key,code,s in blocks(it,a.r,a.k):
                assert key in U
                hist[code]+=1
                if code=='NO':done[key]=s
    need=sorted(U-done.keys())
    print(a.r,a.k,hist,'covered',len(done),'missing',len(need),need[:10],flush=True)
    if a.partial:return
    if a.merge:
        assert not need
        with a.out.open('x')as f:
            for key in sorted(done):f.write(done[key])
        return
    pick=sorted({i for i,h in need if h in a.side and (not a.only or i in a.only)})
    random.Random(1277).shuffle(pick)
    if a.shard:
        start,total=a.shard
        assert 0<=start<total
        pick=pick[start::total]
    lock=threading.Lock()
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as log:
        exe=Path(d)/'run'
        subprocess.run(['clang++','-O3','-Wall','-std=c++17',*(['-DJOINT_END']if a.joint else[]),*(['-DFREE_COLUMNS']if a.open_columns else[]),*(['-DFINAL_ONE']if a.final_one else[]),*(['-DONLY_SHAPE='+str('UT'.index(a.side))] if len(a.side)==1 else []),'twoHoles.cpp','-o',exe],check=True)
        def work(S):
            with subprocess.Popen([exe,str(a.r),str(a.k),'1',str(a.cap),*map(str,S)],stdout=subprocess.PIPE,text=True)as t:
                it=blocks(iter(t.stdout),a.r,a.k)
                for i in S:
                    for h in a.side:
                        key,state,row=next(it)
                        assert key==(i,h)
                        with lock:
                            log.write(row);log.flush()
                            if state!='NO':print(key,state,flush=True)
                assert next(it,None)is None and not t.wait()
        with ThreadPoolExecutor(a.jobs)as pool:
            list(pool.map(work,[pick[j::a.jobs]for j in range(a.jobs)if j<len(pick)]))
if __name__=='__main__':
    assert __debug__
    main()
