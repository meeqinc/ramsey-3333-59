"""Direct coverage by all placements of the two ordered pentagons.
No SAT solver, and no reuse of the orbit selection in joins for the coverage test.
"""
from proofs import cases, facts
from generate import extend
from collections import Counter,defaultdict
from itertools import permutations, combinations,product
from functools import lru_cache
from pathlib import Path
def N(t):return 15 if t.endswith('-')else 16
@lru_cache(None)
def col(t,a):
    colors=[i for i in range(4)if i!=a]+[-1]
    lines=Path(t[0]+'.txt').read_text().splitlines()
    return tuple(tuple(colors[int(c)] for c in line[:N(t)])for line in lines[:N(t)])
@lru_cache(None)
def sym(t):
    X=col(t,2)
    return tuple(extend(X,X))
def list5(A,s):return tuple(tuple(A[x][y] for y in s)for x in s)
@lru_cache(None)
def ways(t,k,u):
    # independent generation by the set of vertices avoiding color 2.
    A=col(t,k)
    D={}
    for I in combinations(range(N(t)),u):
        if any(A[x][y]==2 for x,y in combinations(I,2)):continue
        for J in permutations(I):
            D.setdefault(list5(A,J),set()).add(J)
    return D
@lru_cache(None)
def transforms(t,j):
    return {tuple(g[x]for x in j)for g in sym(t)}
def auditone(X,Y,T,caseset):
    assert (0,)==tuple(sorted(set(j[0]for j in caseset)))
    M=col(T,2)
    assert {g[0]for g in sym(T)}==set(range(16))
    P,Q,W=[tuple(i for i in range(16)if M[0][i]==k)for k in (0,1,3)]
    assert len(P)==len(Q)==len(W)==5
    D=ways(X,0,5)[list5(M,P)];F=ways(Y,1,5)[list5(M,Q)]
    allways=set(product(D,F))
    assert allways
    got=set()
    for u,a,b in caseset:
        assert u==0 and a in D and b in F
        for h in sym(T):
            if h[0]!=0:continue
            Xp=tuple(a[P.index(h[i])]for i in P)
            Yq=tuple(b[Q.index(h[i])]for i in Q)
            got.update(product(transforms(X,Xp),transforms(Y,Yq)))
    assert got==allways
    return len(got)
def restrictions(t):
    # Independently derive a mask for each constrained edge without using instance.
    X,Y,T,(r,p,q)=t
    a,b=N(X),N(Y)
    U=col(T,2)
    s=1+a+b
    lo=60-a-b-16
    z=s+lo
    assert s+lo+lo<=61
    R={0:0}
    for v,J in [(0,[i+1 for i in p]),(1,[a+1+i for i in q]),(3,list(range(z,z+5)))]:
        L=[i for i in range(16)if U[0][i]==v]
        assert len(L)==len(J)==5
        for y,w in zip(L,J):R[w]=y
    assert len(R)==16 and s not in R
    D={}
    for x,y in combinations(range(61),2):
        colors=set(range(4))
        if x==0:
            colors&=({0}if y<=a else {1}if y<s else{2}if y<z else {3}if y<z+lo else{2,3})
        if 1<=x<y<=a:colors&={col(X,0)[x-1][y-1]}
        if a<x<y<s:colors&={col(Y,1)[x-1-a][y-1-a]}
        if x in R and y in R:colors&={U[R[x]][R[y]]}
        if s in (x,y):colors&={2}if x+y-s in R else{0,1,3}
        assert colors
        if len(colors)<4:D[x,y]=sum(1<<i for i in colors)
    assert D==facts(t)
def main():
    if not __debug__:raise RuntimeError('assertions required')
    groups=defaultdict(list)
    for t in cases():
        groups[t[:3]].append(t[3])
        restrictions(t)
    expected={(X,Y,T) for X,Y,T in product(('U','T','U-','T-'),('U','T','U-','T-'),'UT')
              if N(X)>N(Y)or (N(X)==N(Y) and X[0]>=Y[0])}
    assert set(groups)==expected
    M=0
    for (X,Y,T),L in groups.items():
        k=auditone(X,Y,T,L)
        print(X,Y,T,len(L),k)
        M+=k
    print('PASS',len(groups),'groups',sum(map(len,groups.values())),'cases',M,'placements')
if __name__=='__main__':main()
