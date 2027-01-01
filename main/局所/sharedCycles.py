"""Pentagon pairs in a three-colour K14. Two 5-cycles omit different
colours and meet at an edge. Fix the images of the first two vertices
and canonicalise the order of the six leftover vertices by their
signatures towards the eight exposed points."""
from nearTypes import catalogue
from itertools import combinations,product,permutations
from collections import Counter,defaultdict
from functools import lru_cache

def hole(M,c):
    def rec(p,vs):
        if len(p)==5:
            yield p;return
        while len(p)+len(vs)>=5:
            x=vs[0];vs=vs[1:]
            yield from rec(p+(x,),[a for a in vs if M[a][x]!=c])
    yield from rec((),list(range(len(M))))
def orderPair(M,H,b,a,c):
    # a,b adjacent in the common colour c, a first.
    p=[a,b]
    while len(p)<5:
        nxt,=(x for x in H if x not in p and M[p[-1]][x]==c)
        p.append(nxt)
    assert M[p[-1]][p[0]]==c
    return tuple(p)
def cycles(M):
    A=list(hole(M,0));B=list(hole(M,1))
    for X,Y in product(A,B):
        I=set(X)&set(Y)
        if len(I)!=2:continue
        for a,b in permutations(sorted(I)):
            yield orderPair(M,X,b,a,2)+orderPair(M,Y,b,a,2)[2:]
def put(M,L):
    sig=lambda a:tuple(M[a][b]for b in L)
    f=sorted(set(range(14))-set(L),key=sig)
    w=tuple(M[a][b]for a in L[2:5]for b in L[5:])
    t=tuple(sig(a)for a in f)
    r=tuple(M[a][b]for a,b in combinations(f,2))
    return w,t,r
@lru_cache(None)
def combos():
    Y,_=catalogue()
    return [(i,L,*put(M,L))for i,M in enumerate(Y)for L in cycles(M)]
if __name__=='__main__':
    B=combos()
    print(len(B),len({i for i,l,w,t,r in B}),len({w for i,l,w,t,r in B}),len({(w,t)for i,l,w,t,r in B}),len({(w,t,r)for i,l,w,t,r in B}))
    print('relative duplicates',sum(len(set(t))<6 for i,l,w,t,r in B))
    print('counts on nine edges',Counter(Counter(w for i,l,w,t,r in B).values()))
    print('number of outside signatures',len({s for _,_,_,t,_ in B for s in t}))
