"""Reduce K14 rows by the last two colours. The involution leaves
the meanings of 0 and 1 fixed. Check the two labelled K16 explicitly."""
from audit14 import signature,extend,matrix,moved,defaultdict,Counter,Path
from shapes import make
from functools import lru_cache
@lru_cache(None)
def catalogue():
    Y=[matrix(v.split()[-1])for v in Path('検査記録/14色名固定.txt').read_text().splitlines()]
    groups=defaultdict(list)
    assert len(Y)==651
    for i,M in enumerate(Y):groups[signature(M)].append(i)
    return Y,groups
@lru_cache(None)
def twins():
    Y,groups=catalogue()
    out=[]
    for M in Y:
        K=moved(M,(0,2,1,3))
        p,=(j for j in groups[signature(K)]if next(extend(K,Y[j]),None)!=None)
        out.append(p)
    assert all(out[out[i]]==i for i in range(651))
    return out
def auts(i):
    Y,_=catalogue()
    yield from extend(Y[i],Y[i])
if __name__=='__main__':
    assert __debug__
    Y,g=catalogue()
    from swap import recolor
    for name in 'UT':
        P=recolor(name,0,0,(0,1,3,2));M=make(name,0)
        assert sorted(P)==list(range(16))
        assert all(M[P[i]][P[j]]==[0,1,3,2][M[i][j]]for i in range(16)for j in range(i))
        print(name,*P)
    z=twins()
    print('pairs',sum(i<j for i,j in enumerate(z)),'fixed',sum(i==j for i,j in enumerate(z)))
    print('automorphisms',Counter(len(list(auts(i))) for i,j in enumerate(z)if i<=j))
