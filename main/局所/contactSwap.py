"""Exchange colours 1 and 3 BEFORE labelling the other two K14s.
The bijection below is checked on all 1711 edges, including free ones.
It does not claim to take an anchored K14 in Y to another in Y."""
from itertools import combinations
from auditContacts import base
from contactAtlas import frames
from coverage import col
P=(0,3,2,1)
X=(11,9,3,4,6,0,2,8,13,14,7,15,1,10,12,5)
T=(0,3,5,2,4,1,12,14,11,13,15,6,8,10,7,9)
def names(f):
    x,t,p,q,_=f
    m=col(t,2)
    A={0:0}
    for c,L in [(0,[1+i for i in p]),(1,[17+i for i in q]),(3,range(45,50))]:
        A.update(zip([i for i in range(16) if m[0][i]==c],L,strict=True))
    assert sorted(A)==list(range(16))
    return A
def swap13(F):
    old,new=4,3
    assert tuple(F)==tuple(frames())
    v={0:0}
    for p,L in [(1,[u+1 for u in X]),(22,range(50,59)),(31,range(31,45)),(50,range(22,31))]:
        for i,w in enumerate(L):v[p+i]=w
    a,b=names(F[old]),names(F[new])
    for h in range(16):assert v.setdefault(a[h],b[T[h]])==b[T[h]]
    assert sorted(v)==sorted(v.values())==list(range(59))
    assert v[0]==0 and v[31]==31
    assert {v[x]for x in range(17,31)}==set(range(45,59))
    assert {v[x]for x in range(45,59)}==set(range(17,31))
    A,B=base(F[old]),base(F[new])
    for x,y in combinations(range(59),2):
        m=A.get((x,y),15)
        assert sum(1<<P[c]for c in range(4)if m>>c&1)==B.get(tuple(sorted((v[x],v[y]))),15)
    return tuple(v[i]for i in range(59))
if __name__=='__main__':
    assert __debug__
    F=list(frames())
    print('frame 4 to frame 3, colours',*P)
    print('bijection',*swap13(F))
    print('PASS all 1711 masks')
