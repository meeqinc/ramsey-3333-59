"""Combined P16 choices at a single root. Every group of labelled 14
tables is an explicit disjunction inside the SAT input."""
from contactAtlas import load,frames,entrypoints,beyond
from single59 import base
from fixedStars import starsWithAnchor,z0
from choices import pack
from direct59 import solver
from batch import checked,solve_batch
from pathlib import Path
from functools import lru_cache
import argparse,tempfile,random
edges=tuple([(17+y,22+x)for x in range(9)for y in range(5)]+[(22+x,22+y)for x,y in beyond])
@lru_cache(None)
def skeleton(F,w):
    x,t,p,q,S=F
    M=base(x,t,0,p,q)
    def color(a,b):
        m=M[min(a,b),max(a,b)]
        assert m.bit_count()==1
        return m.bit_length()-1
    old=list(range(45,50))
    B=starsWithAnchor((0,1,2),45+w,old,list(range(50,59)),color)
    for i in range(5):
        for j in range(i):
            assert color(17+i,17+j)==(0 if i-j in (1,4)else 3)
    assert set(M).isdisjoint(edges)
    return M,B
def body(j,F,H,rows,w=0,mode='list'):
    D,B=skeleton(F,w);M=D.copy()
    var=[]
    for i,(x,y)in enumerate(edges):
        bits=sum(1<<c for c in set(rows[h][i]for h in H))
        M[x,y]=bits
        if bits.bit_count()>1:var.append(i)
    S=[z0(),B]
    if mode=='list' and len(H)>1:
        assert var
        S.append([[(*edges[i],rows[h][i])for i in var]for h in H])
    else:assert mode in ('union','list')
    return (f'{j} 59 {len(M)}\n'+''.join(f'{x} {y} {v}\n'for(x,y),v in sorted(M.items()))).encode()+pack(S)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('atlas',type=Path);p.add_argument('out',type=Path)
    p.add_argument('k',type=int,choices=[2,3,4,5,6])
    p.add_argument('--cap',type=int,default=250000);p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--seed',type=int,default=38);p.add_argument('--limit',type=int,default=20)
    p.add_argument('--flags',type=int,default=9)
    p.add_argument('--anchor',type=int,default=0);p.add_argument('--mode',default='list')
    p.add_argument('--only',nargs='+',type=int)
    p.add_argument('--file',type=Path)
    p.add_argument('--skip',nargs='*',type=Path,default=[])
    p.add_argument('--shard',type=int,nargs=2)
    a=p.parse_args()
    assert 0<=a.anchor<5
    from contactRecord import Atlas
    A=Atlas(a.atlas);F=A.F;rows=A.rows;T=A.ids(a.k)
    seen=set()
    for f in a.skip:seen.update(checked(f))
    J=[j for j in range(len(T))if j not in seen]
    random.Random(a.seed).shuffle(J)
    if a.shard:J=J[a.shard[0]::a.shard[1]]
    if a.file:
        assert not a.only
        J=list(map(int,a.file.read_text().split()))
    elif a.only:J=a.only
    elif a.limit:J=J[:a.limit]
    assert len(set(J))==len(J) and all(0<=j<len(T)for j in J)
    print('testing',a.k,len(J),'of',len(T),'solved',len(seen),flush=True)
    def source(j):
        f,H=T[j]
        return j,body(j,F[f],H,rows,a.anchor,a.mode)
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as log:
        exe=Path(d)/'unit';solver(exe)
        for b in range(0,len(J),500):
            solve_batch(map(source,J[b:b+500]),[str(exe),str(a.cap),str(a.flags)],a.jobs,log)
    print('covered',len(checked(a.out)),len(J))
if __name__=='__main__':
    assert __debug__
    main()
