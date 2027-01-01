"""Study a 59-vertex cut ending at a (16,14,14,14)-vertex. X has
16 members. A fourteen-point Y is marked by four or five members of S.
Pilot generator; no coverage conclusion is drawn from samples."""
from shapes import *
from onefull import data,independent
from cut60 import stars
from choices import pack,network
from batch import solve_batch,checked
from pathlib import Path
import subprocess,tempfile,argparse,random

def base(X,T,r,p,q,y=None):
    m=make(T,2)
    xg,yg,zg,wg=[list(range(t,t+(16 if t==1 else 14)))for t in (1,17,31,45)]
    E={}
    def put(a,b,c):
        t=(min(a,b),max(a,b))
        assert a!=b and 0<=min(t) and max(t)<59
        assert E.setdefault(t,1<<c)==1<<c
    for c,V in enumerate((xg,yg,zg,wg)):
        for v in V:put(0,v,c)
    for a,b,c in network(xg,make(X,0),range(16)):put(a,b,c)
    if y is not None:
        for a,b,c in network(yg,data()[y],range(14)):put(a,b,c)
    rows=[(0,r)]
    for c,V in ((0,[1+u for u in p]),(1,[17+u for u in q]),(3,wg[:len(support(T,2,r,3))])):
        rows+=list(zip(V,support(T,2,r,c),strict=True))
    assert len(rows)==order(T)
    for x,a in rows:put(31,x,2)
    for (x,a),(j,b)in combinations(rows,2):put(x,j,m[a][b])
    for x in range(59):
        if x!=31:E.setdefault((min(x,31),max(x,31)),11)
    return E

def test(i,t,mode):
    M=base(*t)
    V=[]
    if 'sort'in mode:
        V.append([[(31+x,31+y,c)for x,y,c in F]for F in stars(14)])
    X,T,r,p,q,lab=t
    # if A has first been ruled out, each 0-neighbour of the root with
    # low 0 can only be P. There is no assumption of high 0 at this stage.
    if 'w'in mode:
        W=support(T,2,r,3);L=[]
        v=45
        Z=[45+i for i in range(1,len(W))]
        H=make(T,2)
        for F in stars(14):
            cols=[c for x,y,c in F if x==0]
            # adapt colour 3 to 2 to sort W by its first element
            cols=[2 if c==3 else c for c in cols]
            need=[H[W[0]][w]for w in W[1:]]
            for c in need:
                if c not in cols:break
                cols.remove(c)
            else:L.append([(v,45+len(W)+u,c) for u,c in enumerate(cols)])
        V.append(L)
    return (f'{i} 59 {len(M)}\n'+''.join(f'{a} {b} {v}\n'for(a,b),v in sorted(M.items()))).encode()+pack(V)

def matches(D,A):
    L=len(A)
    for S in independent(D,14,2,L):
        for Q in permutations(S):
            if section(D,Q)==A:yield Q

def pilot(size,seed,n):
    rng=random.Random(seed)
    for _ in range(n):
        X=rng.choice('UT');T=rng.choice('UT')+('-' if size==15 else'')
        r=rng.choice(list(marks(T,2)))
        Q=support(T,2,r,1)
        if len(Q)==4 and len(support(T,2,r,3))==5:
            # keep the sample on a specific side; not a symmetry argument.
            pass
        M=make(T,2)
        p=rng.choice(maps(X,0,section(M,support(T,2,r,0))))
        lab=rng.randrange(651)
        B=list(matches(data()[lab],section(M,Q)))
        assert B
        yield X,T,r,p,rng.choice(B),lab
if __name__=='__main__':
    assert __debug__
    P=argparse.ArgumentParser()
    P.add_argument('size',type=int)
    P.add_argument('mode')
    P.add_argument('out',type=Path)
    P.add_argument('--jobs',type=int,default=1)
    P.add_argument('--cap',type=int,default=220000)
    P.add_argument('--n',type=int,default=16)
    a=P.parse_args()
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as out:
        exe=Path(d)/'run'
        subprocess.run(['clang++','-std=c++17','-O3','-I/opt/homebrew/include','choice.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        solve_batch(((i,test(i,t,a.mode))for i,t in enumerate(pilot(a.size,383,a.n))),[str(exe),str(a.cap)],a.jobs,out)
    print('sample',len(checked(a.out)),'of',a.n)
