"""A 16-sender incident with a 14-receiver whose other degrees are 15.
Use the three simultaneous projections.  Each unresolved triple supplies
a choice of three formula indices, any one of which suffices to remove it."""
from coverage import col,N,list5,ways
from families60 import familyA
from finish61 import all_iso
from batch import checked
from itertools import product
from collections import defaultdict,Counter
from functools import lru_cache
from pathlib import Path
from swap import allswaps

@lru_cache(None)
def iso(name,j,k,pi,root=False):
    return all_iso(col(name,j),col(name,k),pi,root)

@lru_cache(None)
def L():
    A=list(familyA())
    assert len(A)==7006
    return A
@lru_cache(None)
def swap():return allswaps(L())
def rep(i):return min(i,swap()[i])

def complete(files):
    return {rep(i)for path in files for i in checked(Path(path))}
def nb(T,k):return [i for i,c in enumerate(col(T,2)[0])if c==k]

@lru_cache(None)
def project(X,Y,T,a,b):
    # All ordered labelled placements. If a,b are in the opposite order
    # to the stored orientation, perform this swap explicitly.
    if X<Y:return {(q,p):v for (p,q),v in project(Y,X,T,b,a).items()}
    pi=(a,b,2,4-a-b)
    assert sorted(pi)==list(range(4))
    S=col(T,2)
    A=ways(X,a,5)[list5(S,nb(T,a))]
    B=ways(Y,b,5)[list5(S,nb(T,b))]
    F={}
    for i,t in enumerate(L()):
        if t[:3]!=(X,Y,T):continue
        r,p,q=t[3]
        assert r==0
        for w in iso(T,2,2,pi,True):
            P={w[x]:y for x,y in zip(nb(T,0),p,strict=True)}
            Q={w[x]:y for x,y in zip(nb(T,1),q,strict=True)}
            V=[tuple(g[P[x]]for x in nb(T,a))for g in iso(X,0,a,pi)]
            U=[tuple(g[Q[x]]for x in nb(T,b))for g in iso(Y,1,b,pi)]
            for t0 in product(V,U):
                assert F.setdefault(t0,rep(i))==rep(i)
    assert set(F)==set(product(A,B))
    return F

def cycles(done,detail=False):
    edges=Counter()
    # The three 15-sets can be sorted by their template types.
    for X,Y,Z,T in product(('U-','T-'),('U-','T-'),('U-','T-'),'UT'):
        if X<Y or Y<Z:continue
        A=project(X,Y,T,0,1)
        B=project(Y,Z,T,1,3)
        C=project(Z,X,T,3,0)
        nexts=defaultdict(list)
        for (q,w),j in B.items():
            if j not in done:nexts[q].append((w,j))
        count=0
        for (p,q),i in A.items():
            if i in done:continue
            for w,j in nexts[q]:
                k=C[w,p]
                if k not in done:
                    count+=1
                    edges[tuple(sorted({i,j,k}))]+=1
        if detail:print('case',X,Y,Z,T,len(A),len(B),len(C),'surviving triples',count,flush=True)
    return edges
def greedy(edges):
    W=set(edges)
    while W:
        cnt=Counter(i for e in W for i in e)
        units={e[0]for e in W if len(e)==1}
        chosen=max(units or cnt,key=lambda i:(cnt[i],-i))
        yield chosen
        W={e for e in W if chosen not in e}
def main():
    import sys
    assert __debug__
    D=complete(sys.argv[1:])
    U={rep(i)for i,t in enumerate(L())if N(t[0])==15}
    assert len(U)==1331
    edges=cycles(D,True)
    print('needed locally',len(U),'already gone',len(U&D),'remaining',len(U-D))
    print('distinct obligations',len(edges),Counter(map(len,edges)),'multiplicity',sum(edges.values()))
    S=list(greedy(edges))
    print('sufficient subset',len(S),S[:40])
    if not edges:print('PASS flat receiver of a full sender')
if __name__=='__main__':main()
