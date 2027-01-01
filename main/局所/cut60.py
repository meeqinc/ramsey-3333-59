"""Sort the remaining neighbours of the sender. Optionally require a real cut,
a third 15-point template, or the consequence of no cuts with full sender.
Outputs disjunctions of explicit partial colourings for choice.cpp."""
from families60 import familyA,familyD,encoded
from shapes import make,support,order,maps,section,marks
from choices import network,pack
from batch import solve_batch,checked
from itertools import combinations,product
from pathlib import Path
from functools import lru_cache
import subprocess,tempfile,argparse,random
from lower import payload

def lengths(n,t,mode):
    X,Y,T,(r,p,q)=t
    a,b=order(X),order(Y)
    zmin=n-17-a-b
    for z in range(zmin,17):
        w=n-1-a-b-z
        if 'cut'in mode and z>14:continue
        if 'high'in mode and z<15:continue
        if 'flat'in mode and (z!=14 or b!=15 or a!=15 or w!=15):continue
        if 'rank'in mode and w>b:continue
        yield z,w

def groups(n,t,z,w):
    a,b=map(order,t[:2]);s=1+a+b
    l=n-17-a-b
    tail=s+2*l
    Z=list(range(s,s+l))+list(range(tail,tail+z-l))
    W=list(range(s+l,tail))+list(range(tail+z-l,n))
    assert len(Z)==z and len(W)==w and sorted(Z+W)==list(range(s,n))
    return Z,W,[(0,u,2 if u in Z else 3)for u in range(tail,n)]

@lru_cache(None)
def stars(n):
    # Induced colours 0,1,3 at sender inside Z. C5 is unique up to relabelling.
    R=[]
    for seq in product(range(6),repeat=3):
        if sum(seq)!=n-1:continue
        l=1;E=[]
        for c,k in zip((0,1,3),seq):
            V=list(range(l,l+k));l+=k
            E.extend((0,v,c)for v in V)
            if k==5:
                a,b=[d for d in (0,1,3)if d!=c]
                E.extend((x,y,a if y-x in (1,4)else b)for x,y in combinations(V,2))
        R.append(E)
    return R

def Wforms(t,W):
    T=t[2];r=t[3][0]
    assert len(W) in (15,16)
    F=section(make(T,2),support(T,2,r,3))
    for kind in ('U','T'):
        L=kind+('-' if len(W)==15 else '')
        for seq in maps(L,3,F):
            pos=list(seq)+[i for i in range(len(W))if i not in seq]
            yield network(W,make(L,3),pos)

def lists(n,t,mode):
    Zchoices=[];Wchoices=[]
    for z,w in lengths(n,t,mode):
        Z,W,tail=groups(n,t,z,w)
        if 'two'in mode and z>=15:
            for base in 'UT':
                K=base+('-'if z==15 else'')
                for u in marks(K,2):
                    seq=[u]+[v for v in range(z)if v!=u]
                    Zchoices.append(tail+network(Z,make(K,2),seq))
        elif 'sort'in mode:
            for F in stars(z):Zchoices.append(tail+[(Z[x],Z[y],c)for x,y,c in F])
        else:Zchoices.append(tail)
        if 'third'in mode:
            if w>=15:Wchoices.extend(tail+F for F in Wforms(t,W))
            else:Wchoices.append(tail)
    assert len(Zchoices)>0
    V=[Zchoices]
    if Wchoices:V.append(Wchoices)
    if 'guard'in mode:
        from anchors60 import needed
        X,Y=t[:2]
        assert order(X)==16 and n==60 and 'cut'in mode and order(t[2])==15
        V.extend(needed(X,Y,0))
        if order(Y)==16:V.extend(needed(Y,X,1))
    return V

def source(n,i,t,mode):
    P=encoded(i,t,'A') if n==60 else payload(i,t,n)
    return P+pack(lists(n,t,mode))

def main():
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,choices=[59,60])
    p.add_argument('kind',choices=['A','five','four'])
    p.add_argument('mode')
    p.add_argument('out',type=Path)
    p.add_argument('--only',type=int,nargs='+',required=True)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--cap',type=int,default=800000)
    p.add_argument('--seed',type=int)
    a=p.parse_args()
    from more59 import missing
    L=list({'A':familyA,'five':familyD,'four':missing}[a.kind]())
    assert len(a.only)==len(set(a.only))
    print('running',a.n,a.kind,a.mode,len(a.only),flush=True)
    with tempfile.TemporaryDirectory()as d,a.out.open('x')as out:
        exe=Path(d)/'solver'
        subprocess.run(['clang++','-O3','-Wall','-std=c++17','-I/opt/homebrew/include','choice.cpp','/opt/homebrew/lib/libcadical.a','-o',exe],check=True)
        cmd=[str(exe),str(a.cap)]
        if a.seed!=None:cmd.append(str(a.seed))
        solve_batch(((i,source(a.n,i,L[i],a.mode))for i in a.only),cmd,a.jobs,out)
    print('verified',len(checked(a.out)),'of',len(a.only))
if __name__=='__main__':main()
